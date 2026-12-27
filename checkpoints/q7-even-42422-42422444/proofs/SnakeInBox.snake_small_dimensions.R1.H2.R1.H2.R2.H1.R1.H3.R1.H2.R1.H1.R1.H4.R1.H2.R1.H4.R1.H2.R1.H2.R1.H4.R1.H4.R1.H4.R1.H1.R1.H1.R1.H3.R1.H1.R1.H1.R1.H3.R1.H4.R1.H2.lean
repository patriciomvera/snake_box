import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s18595 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17047126068) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 693629116385280008) (lf 11476967587) (lf 11476967587)) (node (lf 14027448519) (lf 7674737355146901635140) (lf 14027448519) (lf 14027448519)) (lf 3326247)) (node (node (lf 1663115) (lf 116561655005256) (lf 1663115) (lf 1663115)) (node (lf 16040452263) (lf 891813890684928012) (lf 16040452263) (lf 16040452263)) (lf 15101272277) (lf 3473785)) (node (node (lf 1220629) (lf 1117002666804543560) (lf 1220629) (lf 1220629)) (node (lf 1432179319744348190) (lf 8781541974282720559126) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 1612345848116068390) (lf 109960223293512)) (node (node (lf 15944730714125) (lf 139654620708964) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768159698950) (lf 999900283486847014) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16712122552) (lf 1008892084881031196))) (node (node (node (lf 1597579) (lf 954862082821095476) (lf 1597579) (lf 1597579)) (node (lf 10846928735012479320070) (lf 936849886690279432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192781) (lf 7969930299621600002122) (lf 62128917192781) (lf 62128917192781)) (lf 3522869)) (node (node (lf 647199) (lf 14227783764) (lf 647199) (lf 647199)) (node (lf 1482805) (lf 7453178241490100633620) (lf 1482805) (lf 1482805)) (lf 1826911) (lf 1105964)) (node (node (lf 99516339626117) (lf 1117015860944044108) (lf 99516339626117) (lf 99516339626117)) (node (lf 175926222913568) (lf 891797395594592282) (lf 175926222913568) (lf 175926222913568)) (lf 66527500755017) (lf 1117009265149542484)) (node (node (lf 4228128799) (lf 114359276273686) (lf 4228128799) (lf 4228128799)) (node (lf 57729796874311) (lf 7969903260431649685546) (lf 57729796874311) (lf 57729796874311)) (lf 3293443) (lf 1116992771199516716))) (node (node (node (lf 10000343173) (lf 1035926877858742324) (lf 10000343173) (lf 10000343173)) (node (lf 828759099600830600) (lf 7969885227341442498568) (lf 828759099600830600) (lf 828759099600830600)) (lf 1744981) (lf 3162443)) (node (node (lf 7600842271574581133446) (lf 2080986) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 8191246162823429537812) (lf 135802505339063) (lf 135802505339063)) (lf 53332690018337) (lf 139650057429044)) (node (node (lf 12416376969) (lf 1008922872280514644) (lf 12416376969) (lf 12416376969)) (node (lf 13624729795) (lf 7969876233336327274528) (lf 13624729795) (lf 13624729795)) (lf 17114718415) (lf 126452897726564)) (node (node (lf 12819095703) (lf 13557497930) (lf 12819095703) (lf 12819095703)) (node (lf 114912455614661) (lf 7969903263730184568880) (lf 114912455614661) (lf 114912455614661)) (lf 3162383) (lf 116554004594732))) (node (node (node (lf 1630343) (lf 1008906378532274230) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 7453160222693544607756) (lf 3288719403) (lf 3288719403)) (lf 52232641372183) (lf 3424613)) (node (node (lf 11879456905) (lf 1035933474257403968) (lf 11879456905) (lf 11879456905)) (node (lf 16711622839) (lf 7453232285785140805654) (lf 16711622839) (lf 16711622839)) (lf 123709555343520) (lf 15033491552)) (node (node (lf 972878685320413320) (lf 136347495825494) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 116561655931074) (lf 936849888569327652) (lf 116561655931074) (lf 116561655931074)) (lf 1859795) (lf 6715425576528734748700)) (node (node (lf 15100813471) (lf 7453115184498247565320) (lf 15100813471) (lf 15100813471)) (node (lf 44535388921869) (lf 999907981276201030) (lf 44535388921869) (lf 44535388921869)) (lf 3244315) (lf 7084369478396991160372)))) (node (node (node (node (lf 548899) (lf 864790092018352180) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 720650714149552136) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 936856481612562500) (lf 14966972619) (lf 14966972619)) (lf 3260715)) (node (node (lf 80999653353768227677749252) (lf 13422592072) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 882782499758440460) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136904298930377) (lf 3219847)) (node (node (lf 10182836931262867980292) (lf 139651399417928) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117039) (lf 7305631313796454940698) (lf 140200686117039) (lf 140200686117039)) (lf 131407143297191) (lf 139651399606344)) (node (node (lf 1279039888305586188) (lf 12349145096) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127007486173379) (lf 8191210143922015158310) (lf 127007486173379) (lf 127007486173379)) (lf 140204310388927) (lf 1116978477548617756))) (node (node (node (lf 7158066364012550996100) (lf 1144030865664933940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1071957875511640072) (lf 15503515811) (lf 15503515811)) (node (lf 123709085524113) (lf 1071975465952804952) (lf 123709085524113) (lf 123709085524113)) (lf 3309887)) (node (node (lf 1302673) (lf 14227996756) (lf 1302673) (lf 1302673)) (node (lf 101167217918116) (lf 7453250299084138692628) (lf 101167217918116) (lf 101167217918116)) (lf 123710025195679) (lf 819754097288069172)) (node (node (lf 47832447049751) (lf 17046470732) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115624272048) (lf 7453223284083444187168) (lf 106115624272048) (lf 106115624272048)) (lf 66528037642313) (lf 123154631229526)) (node (node (lf 6375596059) (lf 108862389141536) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 7969930282029413957674) (lf 57729259986953) (lf 57729259986953)) (lf 3482023) (lf 704556))) (node (node (node (lf 13221601413) (lf 109963377180726) (lf 13221601413) (lf 13221601413)) (node (lf 101166882275464) (lf 8191264170624869285896) (lf 101166882275464) (lf 101166882275464)) (lf 186922681532436) (lf 3473749)) (node (node (lf 3288473613) (lf 17047486560) (lf 3288473613) (lf 3288473613)) (node (lf 7010591510958326464662) (lf 8191264177221939052564) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1585320401457315872) (lf 1116992772206690358)) (node (node (lf 12416360585) (lf 1035944470044786772) (lf 12416360585) (lf 12416360585)) (node (lf 8338874188302428700867) (lf 7674737335355692335136) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1144045712428351662) (lf 136348502524004)) (node (node (lf 53330676293663) (lf 1507432) (lf 53330676293663) (lf 53330676293663)) (node (lf 972891882211819716) (lf 8781623053369664536624) (lf 972891882211819716) (lf 972891882211819716)) (lf 3293455) (lf 139652204494892))) (node (node (node (lf 9740205138888510980100) (lf 8486511180285328752694) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 828747003226963980) (lf 3154468903) (lf 3154468903)) (lf 1777753) (lf 3359079)) (node (node (lf 14027202705) (lf 1008916274136842312) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184565) (lf 909828289865531414) (lf 136902151184565) (lf 136902151184565)) (lf 1859779) (lf 1138800)) (node (node (lf 1270031589472165898) (lf 14630649956) (lf 1270031589472165898) (lf 1270031589472165898)) (node (lf 116561454579844) (lf 7453376408669798318116) (lf 116561454579844) (lf 116561454579844)) (lf 17114800375) (lf 8486313007608072929308)) (node (node (lf 123705863938193) (lf 7231790284410349322248) (lf 123705863938193) (lf 123705863938193)) (node (lf 1495239061920104460) (lf 1071967774337515594) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3490077) (lf 9150404814656219037748)))) (node (node (node (node (lf 1204357) (lf 9150485879449511854132) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 7453232278088559411208) (lf 55528894275619) (lf 55528894275619)) (node (lf 16040845519) (lf 7674755370644922777670) (lf 16040845519) (lf 16040845519)) (lf 3211569)) (node (node (lf 702640716170477700) (lf 17047289928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460881) (lf 891789699013197836) (lf 12953460881) (lf 12953460881)) (lf 1117015867454554312) (lf 109960223064075)) (node (node (lf 99516339626131) (lf 1117009263874179148) (lf 99516339626131) (lf 99516339626131)) (node (lf 864796144030826654) (lf 7453232287984164061210) (lf 864796144030826654) (lf 864796144030826654)) (lf 1108012517094375590) (lf 116557292945492)) (node (node (lf 88521223348365) (lf 9127657480) (lf 88521223348365) (lf 88521223348365)) (node (lf 1035941177416278150) (lf 8191327237512327004198) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 140204243271870) (lf 139648446529564))) (node (node (node (lf 2483101701) (lf 119858847940660) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 855758702970912776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123159329751184) (lf 3522881)) (node (node (lf 1433739) (lf 819286) (lf 1433739) (lf 1433739)) (node (lf 101167217803412) (lf 101165002719252) (lf 101167217803412) (lf 101167217803412)) (lf 140202699612319) (lf 954862086109429812)) (node (node (lf 12282224791) (lf 17046569036) (lf 12282224791) (lf 12282224791)) (node (lf 106115221553312) (lf 891813892027105312) (lf 106115221553312) (lf 106115221553312)) (lf 16040681643) (lf 136348502523990)) (node (node (lf 86441664369572614550798358) (lf 114360215797796) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 57730333745221) (lf 101166881767472) (lf 57730333745221) (lf 57730333745221)) (lf 3211529) (lf 15435874348))) (node (node (node (lf 1105927) (lf 12214632502) (lf 1105927) (lf 1105927)) (node (lf 1342097980676988938) (lf 936823496263729160) (lf 1342097980676988938) (lf 1342097980676988938)) (lf 118761551708356) (lf 3490135)) (node (node (lf 5435957257) (lf 2080868) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 999880488116797460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 123710025179345) (lf 13422362635)) (node (node (lf 14563942537) (lf 14630649942) (lf 14563942537) (lf 14563942537)) (node (lf 55531042021443) (lf 8191264183819008819232) (lf 55531042021443) (lf 55531042021443)) (lf 62129454063665) (lf 126452897808486)) (node (node (lf 10625756950164884652048) (lf 13288407110) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 972891882211819656) (lf 104465953521726) (lf 972891882211819656) (lf 972891882211819656)) (lf 3227925) (lf 14630649900))) (node (node (node (lf 1646729) (lf 109964048269376) (lf 1646729) (lf 1646729)) (node (lf 7449600047) (lf 7305631306099873546252) (lf 7449600047) (lf 7449600047)) (lf 53332287348809) (lf 3441009)) (node (node (lf 10134659219) (lf 954873079682203720) (lf 10134659219) (lf 10134659219)) (node (lf 1581241) (lf 101165136936982) (lf 1581241) (lf 1581241)) (lf 195719848296484) (lf 2080907)) (node (node (lf 711654513434574986) (lf 123152819322976) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 56629748359235) (lf 909817291662245924) (lf 56629748359235) (lf 56629748359235)) (lf 17114783927) (lf 109961632350236)) (node (node (lf 15101075617) (lf 7969660047360073564168) (lf 15101075617) (lf 15101075617)) (node (lf 6376005711) (lf 999917876880851032) (lf 6376005711) (lf 6376005711)) (lf 3244321) (lf 116560312827956)))) (node (node (node (node (lf 1335431) (lf 1008905279020564532) (lf 1335431) (lf 1335431)) (node (lf 12148056227) (lf 855785093397463048) (lf 12148056227) (lf 12148056227)) (node (lf 62127843434569) (lf 936857581124190278) (lf 62127843434569) (lf 62127843434569)) (lf 3391797)) (node (node (lf 139275) (lf 819276) (lf 139275) (lf 139275)) (node (lf 12148170899) (lf 8781559983183671934988) (lf 12148170899) (lf 12148170899)) (lf 122060489244826) (lf 954848891969896476)) (node (node (lf 14295474325) (lf 123159932829772) (lf 14295474325) (lf 14295474325)) (node (lf 1581121) (lf 909828290133966874) (lf 1581121) (lf 1581121)) (lf 66527500755045) (lf 116557293060180)) (node (node (lf 86321998758028) (lf 114358605185036) (lf 86321998758028) (lf 86321998758028)) (node (lf 48933166964805) (lf 101166479114282) (lf 48933166964805) (lf 48933166964805)) (lf 3187075) (lf 954862082686615596))) (node (node (node (lf 4630618117) (lf 1144037462734798900) (lf 4630618117) (lf 4630618117)) (node (lf 12416589989) (lf 7969876220142187741192) (lf 12416589989) (lf 12416589989)) (lf 14295916739) (lf 3260743)) (node (node (lf 1695879) (lf 15034171488) (lf 1695879) (lf 1695879)) (node (lf 170428463505430) (lf 882786897804951572) (lf 170428463505430) (lf 170428463505430)) (lf 1144037465621381278) (lf 1035926879402246196)) (node (node (lf 12416376981) (lf 1117009263874195540) (lf 12416376981) (lf 12416376981)) (node (lf 13356277955) (lf 101165808025632) (lf 13356277955) (lf 13356277955)) (lf 13503521126143398363182) (lf 136354072682616)) (node (node (lf 14966595743) (lf 111062083518506) (lf 14966595743) (lf 14966595743)) (node (lf 48933703852041) (lf 7969885249331675054128) (lf 48933703852041) (lf 48933703852041)) (lf 3178765) (lf 6711509036))) (node (node (node (lf 581639) (lf 954863182332723254) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 7453151215494289850380) (lf 26941055131661) (lf 26941055131661)) (lf 118761551593620) (lf 3490145)) (node (node (lf 9731940489) (lf 16643981424) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 7453205264187376533526) (lf 12953526455) (lf 12953526455)) (lf 123709958062288) (lf 14227767307)) (node (node (lf 972865490509791368) (lf 7517012054) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 55531042086981) (lf 8781587015776552484896) (lf 55531042086981) (lf 55531042086981)) (lf 1657386792259289136) (lf 136348502524016)) (node (node (lf 10805829789) (lf 122059750096976) (lf 10805829789) (lf 10805829789)) (node (lf 13893198019) (lf 107764488405060) (lf 13893198019) (lf 13893198019)) (lf 3277079) (lf 17046470700))) (node (node (node (lf 614411) (lf 14631305280) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 8781370831999322030092) (lf 16040468655) (lf 16040468655)) (lf 66526963769429) (lf 3375481)) (node (node (lf 10403111059) (lf 1117002666804428872) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 7674737329858134196246) (lf 1564735) (lf 1564735)) (lf 61029942616103) (lf 1116998269764829248)) (node (node (lf 981871590588432522) (lf 1117019159478976612) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 56630687883331) (lf 891813892429758502) (lf 56630687883331) (lf 56630687883331)) (lf 25233924200) (lf 10469802012)) (node (node (lf 2617548835) (lf 7305586267904576503816) (lf 2617548835) (lf 2617548835)) (node (lf 6375989319) (lf 7453367415764194721854) (lf 6375989319) (lf 6375989319)) (lf 3211559) (lf 12080414772))))) (node (node (node (node (node (lf 286725) (lf 7822284277342989189172) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 828750301493461000) (lf 12013838499) (lf 12013838499)) (node (lf 14966989007) (lf 7969885260326791331908) (lf 14966989007) (lf 14966989007)) (lf 3162411)) (node (node (lf 1155085) (lf 13422477384) (lf 1155085) (lf 1155085)) (node (lf 16040583343) (lf 909828289194442764) (lf 16040583343) (lf 16040583343)) (lf 136903762026697) (lf 3506553)) (node (node (lf 29139004465171) (lf 1035937872975020104) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115691372719) (lf 7674755344256643710998) (lf 106115691372719) (lf 106115691372719)) (lf 131407143526599) (lf 1035937874518523976)) (node (node (lf 18143888187405) (lf 1117019159479058534) (lf 18143888187405) (lf 18143888187405)) (node (lf 113812943986883) (lf 101166210678822) (lf 113812943986883) (lf 113812943986883)) (lf 136905708208312) (lf 85769423781916))) (node (node (node (lf 1335443) (lf 981901279079596084) (lf 1335443) (lf 1335443)) (node (lf 10847144907794593103878) (lf 972878683709308936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62128917192777) (lf 972888577166475338) (lf 62128917192777) (lf 62128917192777)) (lf 3359031)) (node (node (lf 81605370723245044590002182) (lf 123159530176596) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 20669964324) (lf 7453205263087864905748) (lf 20669964324) (lf 20669964324)) (lf 53332690001999) (lf 9060401196)) (node (node (lf 117110136348821) (lf 126450683117644) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691389089) (lf 7674755346455666966554) (lf 106115691389089) (lf 106115691389089)) (lf 66528037642341) (lf 139652204912724)) (node (node (lf 6375612447) (lf 10067181590) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453641) (lf 8191264189316566958122) (lf 44535120453641) (lf 44535120453641)) (lf 3318163) (lf 13422362668))) (node (node (node (lf 11074084997) (lf 9150620987438333214772) (lf 11074084997) (lf 11074084997)) (node (lf 101166882275492) (lf 8191246156226359771144) (lf 101166882275492) (lf 101166882275492)) (lf 186922882998340) (lf 3391821)) (node (node (lf 1187857) (lf 15033204832) (lf 1187857) (lf 1187857)) (node (lf 105015642841239) (lf 891794097059708948) (lf 105015642841239) (lf 105015642841239)) (lf 53332689952801) (lf 12214919222)) (node (node (lf 10805747849) (lf 9150593983432754987092) (lf 10805747849) (lf 10805747849)) (node (lf 14161600707) (lf 8191237162221244547104) (lf 14161600707) (lf 14161600707)) (lf 17114718383) (lf 126453166162020)) (node (node (lf 14966579351) (lf 13960151120) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013063) (lf 909823888732012592) (lf 119311039013063) (lf 119311039013063)) (lf 3211535) (lf 1008922871206674476))) (node (node (node (lf 1122313) (lf 1035927976699150390) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 675616916899020812) (lf 3288719399) (lf 3288719399)) (lf 1540282755513507910) (lf 3457381)) (node (node (lf 14026940553) (lf 105560633278528) (lf 14026940553) (lf 14026940553)) (node (lf 16711622839) (lf 7453250300183650320406) (lf 16711622839) (lf 16711622839)) (lf 1892579) (lf 1106020)) (node (node (lf 1269787) (lf 17046569046) (lf 1269787) (lf 1269787)) (node (lf 954873085387358340) (lf 101166076461092) (lf 954873085387358340) (lf 954873085387358340)) (lf 1859763) (lf 98966515908636)) (node (node (lf 10805813393) (lf 5534689829625983565832) (lf 10805813393) (lf 10805813393)) (node (lf 42336231399437) (lf 108864000032838) (lf 42336231399437) (lf 42336231399437)) (lf 3277083) (lf 819754093999734836)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900818887292551220) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 828753600028393480) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 8191327254005001420868) (lf 16040714443) (lf 16040714443)) (lf 3309867)) (node (node (lf 81000833945388945089052676) (lf 126457259802696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124826914795126800) (lf 7453376395475658784780) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 15101272265) (lf 3416479)) (node (node (lf 10182981046450943836164) (lf 116554004594764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200686117023) (lf 7453205266386399789082) (lf 140200686117023) (lf 140200686117023)) (lf 1108016365720846534) (lf 9060401228)) (node (node (lf 88521223397525) (lf 108860778528776) (lf 88521223397525) (lf 88521223397525)) (node (lf 927851487757353094) (lf 7969885243834116915238) (lf 927851487757353094) (lf 927851487757353094)) (lf 140204310257855) (lf 119857237229596))) (node (node (node (lf 1089541) (lf 1008905279020646452) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 7305766411889671651336) (lf 12282355879) (lf 12282355879)) (lf 123159329751240) (lf 3350935)) (node (node (lf 1433745) (lf 136353669906516) (lf 1433745) (lf 1433745)) (node (lf 101167217918100) (lf 7453277320681902964756) (lf 101167217918100) (lf 101167217918100)) (lf 140202833862863) (lf 12080701492)) (node (node (lf 10256632915856606773254) (lf 126451354222668) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115624272032) (lf 7453232291282698944544) (lf 106115624272032) (lf 106115624272032)) (lf 1958091) (lf 9060515926)) (node (node (lf 4228112407) (lf 111061412429856) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 891813893100847152) (lf 48933703852101) (lf 48933703852101)) (lf 3514795) (lf 1785900))) (node (node (node (lf 11074183301) (lf 12214435894) (lf 11074183301) (lf 11074183301)) (node (lf 101166882259080) (lf 909801898499457032) (lf 101166882259080) (lf 101166882259080)) (lf 1531272257522401300) (lf 3490133)) (node (node (lf 5435957261) (lf 15435874404) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925158) (lf 8781559987581718446100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1585320401457250336) (lf 12886007872)) (node (node (lf 14563844233) (lf 1144040763417215060) (lf 14563844233) (lf 14563844233)) (node (lf 1613893) (lf 8191246169420499304480) (lf 1613893) (lf 1613893)) (lf 62129856913489) (lf 136348770959460)) (node (node (lf 53330676293661) (lf 111063425695806) (lf 53330676293661) (lf 53330676293661)) (node (lf 7969930299079227113608) (lf 891817192172601406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3326223) (lf 123151745466412))) (node (node (node (lf 1188989884648439812) (lf 1116992771199893558) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4228243499) (lf 7305604284502109274124) (lf 4228243499) (lf 4228243499)) (lf 53332287348821) (lf 3457383)) (node (node (lf 1543675923) (lf 109958679593032) (lf 1543675923) (lf 1543675923)) (node (lf 1515701) (lf 936849887629803542) (lf 1515701) (lf 1515701)) (lf 1859747) (lf 16644104312)) (node (node (lf 1270031589404983306) (lf 126458467844198) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 116561655931012) (lf 8191246171619522560036) (lf 116561655931012) (lf 116561655931012)) (lf 16712130791) (lf 810733702350274588)) (node (node (lf 123708011454621) (lf 7305577260705321746440) (lf 123708011454621) (lf 123708011454621)) (node (lf 1495239061920055308) (lf 972891881070067792) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3490079) (lf 105565196386356)))) (node (node (node (node (lf 1335429) (lf 954862082686812212) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 747672311913824264) (lf 55528894341157) (lf 55528894341157)) (node (lf 1712209) (lf 7969903275824812474438) (lf 1712209) (lf 1712209)) (lf 3244337)) (node (node (lf 79174300680324) (lf 14227767372) (lf 79174300680324) (lf 79174300680324)) (node (lf 105564995960976) (lf 7674755338759085572108) (lf 105564995960976) (lf 105564995960976)) (lf 122610245066955) (lf 9060614155)) (node (node (lf 117110136283283) (lf 123151745466444) (lf 117110136283283) (lf 117110136283283)) (node (lf 1144019871287591070) (lf 7453250302382673575962) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 1108016365720617126) (lf 116557561380948)) (node (node (lf 720662262378037388) (lf 90169349013516) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1035941177349128326) (lf 7453277332776530870314) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 140204243140798) (lf 1035913683719208988))) (node (node (node (lf 4630585349) (lf 139652607934516) (lf 4630585349) (lf 4630585349)) (node (lf 11879637157) (lf 7305793433487435923464) (lf 11879637157) (lf 11879637157)) (lf 1008921229322158224) (lf 3547567)) (node (node (lf 1695883) (lf 917590) (lf 1695883) (lf 1695883)) (node (lf 1499191) (lf 7453340371076686266388) (lf 1499191) (lf 1499191)) (lf 1144037465621479630) (lf 98965106901044)) (node (node (lf 819742003734659206) (lf 1008922871206690900) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1597507) (lf 909828290536620064) (lf 1597507) (lf 1597507)) (lf 130857051963562) (lf 136348770959446)) (node (node (lf 10805829787) (lf 12349390886) (lf 10805829787) (lf 10805829787)) (node (lf 48933166948361) (lf 7453340386469849055280) (lf 48933166948361) (lf 48933166948361)) (lf 3227913) (lf 16643981356))) (node (node (node (lf 73735) (lf 7822284278442500816950) (lf 73735) (lf 73735)) (node (lf 1342097980609806346) (lf 972852293282758664) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 118761551708308) (lf 3318163)) (node (node (lf 3288604689) (lf 15435956326) (lf 3288604689) (lf 3288604689)) (node (lf 106115288719541) (lf 828747003898052630) (lf 106115288719541) (lf 106115288719541)) (lf 123710025179297) (lf 622603)) (node (node (lf 14564139169) (lf 123152013983830) (lf 14564139169) (lf 14564139169)) (node (lf 46734412161093) (lf 909815092638990368) (lf 46734412161093) (lf 46734412161093)) (lf 1657386792662138960) (lf 126453166243942)) (node (node (lf 10625756967207516225564) (lf 114362765934666) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 972891882211803272) (lf 891820490707484740) (lf 972891882211803272) (lf 972891882211803272)) (lf 3277077) (lf 139653009899564))) (node (node (node (lf 106507) (lf 12885524544) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 7453205258689818394636) (lf 11879702699) (lf 11879702699)) (lf 66526963769431) (lf 3457393)) (node (node (lf 10403094675) (lf 9150539933640156676168) (lf 10403094675) (lf 10403094675)) (node (lf 16711688377) (lf 7453340372176197894166) (lf 16711688377) (lf 16711688377)) (lf 1603338648727093284) (lf 900825487650652224)) (node (node (lf 8043492070650799079562) (lf 1035951067114553440) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 47834058006599) (lf 7969930278730879074340) (lf 47834058006599) (lf 47834058006599)) (lf 16577781943) (lf 10469605404)) (node (node (lf 123708011454609) (lf 8191020976244990836744) (lf 123708011454609) (lf 123708011454609)) (node (lf 7449747535) (lf 118759604682840) (lf 7449747535) (lf 7449747535)) (lf 3277089) (lf 12080300084)))) (node (node (node (node (lf 1597575) (lf 98962758008884) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 882806691161735176) (lf 12148056197) (lf 12148056197)) (node (lf 62128917192783) (lf 8191327255104513048646) (lf 62128917192783) (lf 62128917192783)) (lf 3424565)) (node (node (lf 253969) (lf 917580) (lf 253969) (lf 253969)) (node (lf 12282388643) (lf 7969930265536739541004) (lf 12282388643) (lf 12282388643)) (lf 122060489179290) (lf 85770967367708)) (node (node (lf 12147925125) (lf 14630649932) (lf 12147925125) (lf 12147925125)) (node (lf 35738356162593) (lf 7453340374375221149722) (lf 35738356162593) (lf 35738356162593)) (lf 57731273498697) (lf 1035944471588290644)) (node (node (lf 87971467526284) (lf 108861583835156) (lf 87971467526284) (lf 87971467526284)) (node (lf 57729259987013) (lf 7453340383171314171946) (lf 57729259987013) (lf 57729259987013)) (lf 3195139) (lf 119858847449132))) (node (node (node (lf 2483200005) (lf 1035926877187637300) (lf 2483200005) (lf 2483200005)) (node (lf 11879620745) (lf 882780300735184904) (lf 11879620745) (lf 11879620745)) (lf 14295916691) (lf 3293511)) (node (node (lf 1433759) (lf 1785956) (lf 1433759) (lf 1433759)) (node (lf 170427993604118) (lf 7453376399873705295892) (lf 170427993604118) (lf 170427993604118)) (lf 1144036915530023070) (lf 98965107114036)) (node (node (lf 14563860629) (lf 139652204511316) (lf 14563860629) (lf 14563860629)) (node (lf 13624713411) (lf 1071957877122252832) (lf 13624713411) (lf 13624713411)) (lf 17114718439) (lf 17047437447)) (node (node (lf 10671579287) (lf 111062486171696) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874249) (lf 8191246178216592326704) (lf 57729796874249) (lf 57729796874249)) (lf 3195149) (lf 7516815404))) (node (node (node (lf 1122439) (lf 8265096208204882935862) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 5903633720499123699724) (lf 24741897609229) (lf 24741897609229)) (lf 52232775721031) (lf 3514795)) (node (node (lf 10805715085) (lf 2080880) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 7674566193072293806102) (lf 12953526455) (lf 12953526455)) (lf 123709958062240) (lf 1106006)) (node (node (lf 972878685320429716) (lf 136347495727190) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 55530505150469) (lf 7453232293481722200100) (lf 55530505150469) (lf 55530505150469)) (lf 2023651) (lf 17046757488)) (node (node (lf 106113677910173) (lf 14496366680) (lf 106113677910173) (lf 106113677910173)) (node (lf 14698537163) (lf 909835988728627270) (lf 14698537163) (lf 14698537163)) (lf 3293463) (lf 126451354222636))) (node (node (node (lf 1155211) (lf 12885721152) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 7453223273088327909388) (lf 11745452199) (lf 11745452199)) (lf 66526426865737) (lf 3408249)) (node (node (lf 12013723795) (lf 9150593976835685220424) (lf 12013723795) (lf 12013723795)) (node (lf 35738356211759) (lf 7969885235038023893014) (lf 35738356211759) (lf 35738356211759)) (lf 57731273252903) (lf 139650862735424)) (node (node (lf 1286173) (lf 139653412601956) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 909828290939273254) (lf 56630687948871) (lf 56630687948871)) (lf 25233924184) (lf 10469900316)) (node (node (lf 2885984291) (lf 7453160220494521352200) (lf 2885984291) (lf 2885984291)) (node (lf 7449731143) (lf 7453376422963449479230) (lf 7449731143) (lf 7449731143)) (lf 3227943) (lf 126455917625396))))) (node (node (node (node (node (lf 548869) (lf 981890283963154484) (lf 548869) (lf 548869)) (node (lf 15235063971) (lf 7305631303900850290696) (lf 15235063971) (lf 15235063971)) (node (lf 16040730831) (lf 891820485338775620) (lf 16040730831) (lf 16040730831)) (lf 3195179)) (node (node (lf 42333143965709) (lf 14631370824) (lf 42333143965709) (lf 42333143965709)) (node (lf 1450033) (lf 101164465848332) (lf 1450033) (lf 1450033)) (lf 14564368585) (lf 3539321)) (node (node (lf 46732801122323) (lf 9150620998433449492552) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691372703) (lf 8191264178321450680342) (lf 106115691372703) (lf 106115691372703)) (lf 135805726941383) (lf 109960223391816)) (node (node (lf 1279039888305635348) (lf 139653412683878) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127007083520195) (lf 1071957877524906022) (lf 127007083520195) (lf 127007083520195)) (lf 16711876792) (lf 954848890426392604))) (node (node (node (lf 1597587) (lf 8265096207105371308084) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 999900281473581064) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 53331750363153) (lf 972891875701358672) (lf 53331750363153) (lf 53331750363153)) (lf 3522871)) (node (node (lf 1187979) (lf 14227898452) (lf 1187979) (lf 1187979)) (node (lf 20669964308) (lf 7453223277486374420500) (lf 20669964308) (lf 20669964308)) (lf 123710025195727) (lf 136348502523948)) (node (node (lf 117110136283269) (lf 7517012044) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691323553) (lf 7969903251635556663322) (lf 106115691323553) (lf 106115691323553)) (lf 62129454227529) (lf 139652204945492)) (node (node (lf 2080595991) (lf 12349292570) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 909820590197129258) (lf 57730333745223) (lf 57730333745223)) (lf 3326211) (lf 622636))) (node (node (node (lf 10000375941) (lf 1116991671688364084) (lf 10000375941) (lf 10000375941)) (node (lf 96768164659336) (lf 891787499989942280) (lf 96768164659336) (lf 96768164659336)) (lf 186922882998292) (lf 3490125)) (node (node (lf 1140957193) (lf 15033303136) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 7674755343157132083220) (lf 105015642742935) (lf 105015642742935)) (lf 53332287299617) (lf 12214951990)) (node (node (lf 12416458901) (lf 116555749556308) (lf 12416458901) (lf 12416458901)) (node (lf 15235342531) (lf 882793494874718240) (lf 15235342531) (lf 15235342531)) (lf 140203773452495) (lf 9060614244)) (node (node (lf 14966841503) (lf 14497022040) (lf 14966841503) (lf 14966841503)) (node (lf 114912455614601) (lf 7969930285327948841008) (lf 114912455614601) (lf 114912455614601)) (lf 3244303) (lf 116554944118828))) (node (node (node (lf 1188959098322862084) (lf 119858982158390) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 8781325796003048243212) (lf 4228259887) (lf 4228259887)) (lf 1540282755513507862) (lf 3506533)) (node (node (lf 11879587985) (lf 1035933474928508992) (lf 11879587985) (lf 11879587985)) (node (lf 12953526453) (lf 7453277321781414592534) (lf 12953526453) (lf 12953526453)) (lf 15504007363) (lf 1138788)) (node (node (lf 10404098780955983101962) (lf 123159932862560) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 109964384813188) (lf 7453340379872779288612) (lf 109964384813188) (lf 109964384813188)) (lf 1728691) (lf 810733700605444124)) (node (node (lf 12953329821) (lf 5903624711100845686792) (lf 12953329821) (lf 12953329821)) (node (lf 44535388872717) (lf 1071965575314260038) (lf 44535388872717) (lf 44535388872717)) (lf 3293467) (lf 8264961099116549947444)))) (node (node (node (node (lf 1106053) (lf 8265042163909842763828) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 7231871349203642138632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14966972615) (lf 972885278631592004) (lf 14966972615) (lf 14966972615)) (lf 3391789)) (node (node (lf 81000834017446539126980612) (lf 13422690376) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333678096) (lf 7674737324360576057356) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 16711950553) (lf 3383707)) (node (node (lf 12147925139) (lf 1008922871206674508) (lf 12147925139) (lf 12147925139)) (node (lf 140200551833775) (lf 7674566195271317061658) (lf 140200551833775) (lf 140200551833775)) (lf 1108016365720846502) (lf 136348502523980)) (node (node (lf 88521223397517) (lf 111059801817096) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486430125394151096454) (lf 8191246172719034187814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 140203773386943) (lf 1035913683048103964))) (node (node (node (lf 872488965) (lf 98962758090804) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 7453340364479616499720) (lf 15503581351) (lf 15503581351)) (lf 1008921229322158224) (lf 3375425)) (node (node (lf 1695889) (lf 17047388244) (lf 1695889) (lf 1695889)) (node (lf 828761849185206420) (lf 891813891221798932) (lf 828761849185206420) (lf 828761849185206420)) (lf 140202833862815) (lf 864790093561856052)) (node (node (lf 10256777031044682629126) (lf 1117019159478976588) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624206496) (lf 7453250305681208459296) (lf 106115624206496) (lf 106115624206496)) (lf 1958059) (lf 126452897726550)) (node (node (lf 6375596055) (lf 10738270240) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874309) (lf 909828291610361904) (lf 57729796874309) (lf 57729796874309)) (lf 3547567) (lf 15033172012))) (node (node (node (lf 13221666949) (lf 116560447045686) (lf 13221666949) (lf 13221666949)) (node (lf 10994466657705893576714) (lf 8781559980984648679432) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 117112149942421) (lf 3539285)) (node (node (lf 2214731785) (lf 917604) (lf 2214731785) (lf 2214731785)) (node (lf 9076653869361651925142) (lf 936830093333495828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12986944728738332016672) (lf 13422362631)) (node (node (lf 14564139157) (lf 1117009263874408532) (lf 14564139157) (lf 14564139157)) (node (lf 42336097181763) (lf 891800694129475616) (lf 42336097181763) (lf 42336097181763)) (lf 62129856913457) (lf 17046757476)) (node (node (lf 53330676293649) (lf 130854635290686) (lf 53330676293649) (lf 53330676293649)) (node (lf 936859236700815496) (lf 909831590682116158) (lf 936859236700815496) (lf 936859236700815496)) (lf 3178773) (lf 136347495612460))) (node (node (node (lf 1188989885118226438) (lf 1035927977370370102) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 4228243495) (lf 7453178237092054122508) (lf 4228243495) (lf 4228243495)) (lf 48934106603593) (lf 3285391)) (node (node (lf 1812111379) (lf 954873077937373256) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 972878684648833046) (lf 16711622837) (lf 16711622837)) (lf 195720049893444) (lf 16644137080)) (node (node (lf 120407194837147) (lf 17047437424) (lf 120407194837147) (lf 120407194837147)) (node (lf 1630279) (lf 7674755351953225105444) (lf 1630279) (lf 1630279)) (lf 16712130743) (lf 7822239228152575868956)) (node (node (lf 12953329809) (lf 7453151213295266594824) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 114361558171728) (lf 1695823) (lf 1695823)) (lf 3178785) (lf 109963242962996)))) (node (node (node (node (lf 1597573) (lf 98961818484788) (lf 1597573) (lf 1597573)) (node (lf 55528894275589) (lf 7453250292487068925960) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750412365) (lf 909835983359918150) (lf 53331750412365) (lf 53331750412365)) (lf 3309873)) (node (node (lf 85771571798154) (lf 1785932) (lf 85771571798154) (lf 85771571798154)) (node (lf 12282405043) (lf 7969903243938975268876) (lf 12282405043) (lf 12282405043)) (lf 122610245066907) (lf 810733703893778460)) (node (node (lf 10537312389) (lf 7516897356) (lf 10537312389) (lf 10537312389)) (node (lf 9371810785588483047582) (lf 7453277323980437848090) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 9076870067985174806694) (lf 1008922873824018516)) (node (node (lf 87971467575444) (lf 12349177868) (lf 87971467575444) (lf 87971467575444)) (node (lf 1646665) (lf 891813892698193962) (lf 1646665) (lf 1646665)) (lf 140203706269886) (lf 139648446627868))) (node (node (node (lf 1409392645) (lf 1008905279289163828) (lf 1409392645) (lf 1409392645)) (node (lf 11208532105) (lf 7453367386077380771848) (lf 11208532105) (lf 11208532105)) (lf 123159329702032) (lf 3162439)) (node (node (lf 1302663) (lf 16643981398) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 7305793440084505690132) (lf 34638307581975) (lf 34638307581975)) (lf 1008928926708908190) (lf 119858848129076)) (node (node (lf 10805764245) (lf 116554944135252) (lf 10805764245) (lf 10805764245)) (node (lf 4765294659) (lf 936849888300892192) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 17046757462)) (node (node (lf 10805829783) (lf 111061815083046) (lf 10805829783) (lf 10805829783)) (node (lf 57729259970569) (lf 7453367408067613327408) (lf 57729259970569) (lf 57729259970569)) (lf 3260681) (lf 2080812))) (node (node (node (lf 188423) (lf 981890284097372214) (lf 188423) (lf 188423)) (node (lf 95668988559498) (lf 999873891047030792) (lf 95668988559498) (lf 95668988559498)) (lf 972894631594852500) (lf 3408225)) (node (node (lf 5436088337) (lf 136354877866086) (lf 5436088337) (lf 5436088337)) (node (lf 12416639157) (lf 7453178242589612261398) (lf 12416639157) (lf 12416639157)) (lf 123710025113761) (lf 14227767303)) (node (node (lf 14564139145) (lf 123152819290198) (lf 14564139145) (lf 14564139145)) (node (lf 55530505183301) (lf 8781559994178788212768) (lf 55530505183301) (lf 55530505183301)) (lf 1657386792662138928) (lf 1117019160485757030)) (node (node (lf 10625756967207516225552) (lf 13556842570) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1663051) (lf 936856486981271620) (lf 1663051) (lf 1663051)) (lf 3162391) (lf 7517012012))) (node (node (node (lf 221195) (lf 116561118134336) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 7674566187574735667212) (lf 11879702695) (lf 11879702695)) (lf 66526426882121) (lf 3482023)) (node (node (lf 12013707411) (lf 1008916274136924232) (lf 12013707411) (lf 12013707411)) (node (lf 16711688377) (lf 8191210135125922136086) (lf 16711688377) (lf 16711688377)) (lf 1892455) (lf 954868683179196480)) (node (node (lf 981871590655615114) (lf 1117015860944175200) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 56630151028807) (lf 7453250308979743342630) (lf 56630151028807) (lf 56630151028807)) (lf 2039929) (lf 116558702215196)) (node (node (lf 8265006124671624773776) (lf 666607518621007880) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5302214727) (lf 122058139566174) (lf 5302214727) (lf 5302214727)) (lf 3227941) (lf 14631206964)))) (node (node (node (node (lf 1204363) (lf 98963563315252) (lf 1204363) (lf 1204363)) (node (lf 98967120789636) (lf 891813890416492552) (lf 98967120789636) (lf 98967120789636)) (node (lf 53331750395977) (lf 972886378143219782) (lf 53331750395977) (lf 53331750395977)) (lf 3473717)) (node (node (lf 385041) (lf 16643981388) (lf 385041) (lf 385041)) (node (lf 12282388627) (lf 972854492306014220) (lf 12282388627) (lf 12282388627)) (lf 120410617757850) (lf 1116978478555529244)) (node (node (lf 14295408773) (lf 123152013983820) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028272) (lf 882790196339834906) (lf 175926223028272) (lf 175926223028272)) (lf 66528037642343) (lf 116557293158484)) (node (node (lf 2214846491) (lf 12349259798) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 7453376411968333201450) (lf 40136939708425) (lf 40136939708425)) (lf 3227907) (lf 98962757812268))) (node (node (node (lf 4630683653) (lf 98963563511860) (lf 4630683653) (lf 4630683653)) (node (lf 12416491657) (lf 7453376393276635529224) (lf 12416491657) (lf 12416491657)) (lf 14698569923) (lf 3342663)) (node (node (lf 1695903) (lf 1785968) (lf 1695903) (lf 1695903)) (node (lf 1396149973036613654) (lf 7674737328758622568468) (lf 1396149973036613654) (lf 1396149973036613654)) (lf 1843297) (lf 1116991672695062580)) (node (node (lf 10805764233) (lf 119860995424340) (lf 10805764233) (lf 10805764233)) (node (lf 14161584323) (lf 7453340377673756033056) (lf 14161584323) (lf 14161584323)) (lf 16040911055) (lf 1117015861950873696)) (node (node (lf 12819095707) (lf 12752191550) (lf 12819095707) (lf 12819095707)) (node (lf 57730333745161) (lf 891809490222497840) (lf 57730333745161) (lf 57730333745161)) (lf 3244301) (lf 136347495530540))) (node (node (node (lf 1237127) (lf 954863184077553718) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 828744804203675660) (lf 26941055082509) (lf 26941055082509)) (lf 52232775720983) (lf 3539297)) (node (node (lf 11879456909) (lf 17047683192) (lf 11879456909) (lf 11879456909)) (node (lf 136902151184567) (lf 7453223278585886048278) (lf 136902151184567) (lf 136902151184567)) (lf 123709957996704) (lf 1785863)) (node (node (lf 972878684649324680) (lf 17046470742) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111478853827) (lf 7453250307880231714852) (lf 117111478853827) (lf 117111478853827)) (lf 2023635) (lf 17046790256)) (node (node (lf 123705863954589) (lf 14899019870) (lf 123705863954589) (lf 123705863954589)) (node (lf 14698504387) (lf 936857586492899398) (lf 14698504387) (lf 14698504387)) (lf 3162395) (lf 136347495825452))) (node (node (node (lf 1269899) (lf 136352327729216) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 7453232280287582666764) (lf 12819226795) (lf 12819226795)) (lf 66526963769417) (lf 3424633)) (node (node (lf 12013756563) (lf 1035937872303915080) (lf 12013756563) (lf 12013756563)) (node (lf 35738356211743) (lf 8191246163922941165590) (lf 35738356211743) (lf 35738356211743)) (lf 61029808136231) (lf 954873081225707592)) (node (node (lf 18143888236565) (lf 136347495825508) (lf 18143888236565) (lf 18143888236565)) (node (lf 98530627489893313900199942) (lf 936849888703545382) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 206716307046488) (lf 136349911810076)) (node (node (lf 2886000675) (lf 675614717875765256) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 7674755366246876266558) (lf 7449862223) (lf 7449862223)) (lf 3260711) (lf 12080513076))))) (node (node (node (node (node (lf 286739) (lf 864790091213045812) (lf 286739) (lf 286739)) (node (lf 11476983971) (lf 7453205256490795139080) (lf 11476983971) (lf 11476983971)) (node (lf 13893198023) (lf 7969930296323065118788) (lf 13893198023) (lf 13893198023)) (lf 3244331)) (node (node (lf 42334217805837) (lf 123158724870216) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 7453340366678639755276) (lf 62126769446957) (lf 62126769446957)) (lf 16711885013) (lf 3187075)) (node (node (lf 46732801187861) (lf 1117002666804641864) (lf 46732801187861) (lf 46732801187861)) (node (lf 140200686117047) (lf 828750302701420570) (lf 140200686117047) (lf 140200686117047)) (lf 135805726941351) (lf 1117002667811340360)) (node (node (lf 1279039888305635340) (lf 87970057289736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 127007486189767) (lf 7453340380972290916390) (lf 127007486189767) (lf 127007486189767)) (lf 140204310388959) (lf 85769423863836))) (node (node (node (lf 1597603) (lf 954862084565925940) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 101164197412872) (lf 12282290339) (lf 12282290339)) (node (lf 123709085573321) (lf 8781623070961850581072) (lf 123709085573321) (lf 123709085573321)) (lf 3211583)) (node (node (lf 1187975) (lf 126458065109076) (lf 1187975) (lf 1187975)) (node (lf 99517816152213) (lf 7453232284685629177876) (lf 99517816152213) (lf 99517816152213)) (lf 140202833862875) (lf 136348770959404)) (node (node (lf 7822230220957683957892) (lf 136347495727180) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 106115288670369) (lf 909811794104107034) (lf 106115288670369) (lf 106115288670369)) (lf 66527500738633) (lf 123154362794070)) (node (node (lf 4228112411) (lf 111061009776666) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 8781559999676346351658) (lf 48933166964745) (lf 48933166964745)) (lf 3449251) (lf 14227767340))) (node (node (node (lf 11074117765) (lf 139650057240628) (lf 11074117765) (lf 11074117765)) (node (lf 101166211170440) (lf 7674755336560062316552) (lf 101166211170440) (lf 101166211170440)) (lf 1531272257522401300) (lf 3391829)) (node (node (lf 2214731789) (lf 136354475212896) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322647) (lf 7969903248337021779988) (lf 135802505322647) (lf 135802505322647)) (lf 1585320401457315920) (lf 900819990092513334)) (node (node (lf 14563942549) (lf 1117009263874310228) (lf 14563942549) (lf 14563942549)) (node (lf 14161633475) (lf 7453376406470775062560) (lf 14161633475) (lf 14161633475)) (lf 140203773452463) (lf 9329049700)) (node (node (lf 1318945) (lf 14899675230) (lf 1318945) (lf 1318945)) (node (lf 119310502125705) (lf 972874283515314224) (lf 119310502125705) (lf 119310502125705)) (lf 3260687) (lf 116555749425196))) (node (node (node (lf 9740205138888510980100) (lf 139652607950902) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 5903651734897633214476) (lf 7449485359) (lf 7449485359)) (lf 1540279456911376406) (lf 3539301)) (node (node (lf 14027071633) (lf 139650862547008) (lf 14027071633) (lf 14027071633)) (node (lf 12953526453) (lf 891813891356016662) (lf 12953526453) (lf 12953526453)) (lf 15504007331) (lf 15436144742)) (node (node (lf 10404098780955983101962) (lf 123159932960864) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 954873085387358340) (lf 7453367401470543560740) (lf 954873085387358340) (lf 954873085387358340)) (lf 135255098540210) (lf 810733701544968220)) (node (node (lf 15100813469) (lf 828743704423596040) (lf 15100813469) (lf 15100813469)) (node (lf 1495239061920104516) (lf 936859785516154954) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3391773) (lf 819754095744565300)))) (node (node (node (node (lf 1138821) (lf 900818889037381684) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 7305658325498614562824) (lf 1351717) (lf 1351717)) (node (lf 16040714439) (lf 999906876395864132) (lf 16040714439) (lf 16040714439)) (lf 3178801)) (node (node (lf 702640716170477700) (lf 136352864600136) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953460911) (lf 8191246158425383026700) (lf 12953460911) (lf 12953460911)) (lf 16711885001) (lf 1105931)) (node (node (lf 14295408787) (lf 116555749425228) (lf 14295408787) (lf 14295408787)) (node (lf 140200551833759) (lf 7453223280784909303834) (lf 140200551833759) (lf 140200551833759)) (lf 1071983720075411622) (lf 136348770959436)) (node (node (lf 86322065875085) (lf 118756383326216) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035937878814244998) (lf 891803992664358950) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140204243271902) (lf 85769423978524))) (node (node (node (lf 1409359877) (lf 98963563397172) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 8191210127429340741640) (lf 15503646887) (lf 15503646887)) (lf 114912791167120) (lf 3440961)) (node (node (lf 1302667) (lf 15033172054) (lf 1302667) (lf 1302667)) (node (lf 99517749035156) (lf 909828289731313684) (lf 99517749035156) (lf 99517749035156)) (lf 140202699612367) (lf 900818890580885556)) (node (node (lf 12282159251) (lf 136347495825484) (lf 12282159251) (lf 12282159251)) (node (lf 869299194036617376) (lf 7453277327278972731424) (lf 869299194036617376) (lf 869299194036617376)) (lf 16040878283) (lf 9060614230)) (node (node (lf 6375858207) (lf 111061680865316) (lf 6375858207) (lf 6375858207)) (node (lf 44535120437257) (lf 999900284157935664) (lf 44535120437257) (lf 44535120437257)) (lf 3178761) (lf 819244))) (node (node (node (lf 13221798021) (lf 123157516910646) (lf 13221798021) (lf 13221798021)) (node (lf 10994466657705893576714) (lf 7969930263337716285448) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 119311307415701) (lf 3359063)) (node (node (lf 3288473609) (lf 16643981412) (lf 3288473609) (lf 3288473609)) (node (lf 9076626847213796245654) (lf 972858890352525332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1585320401054597152) (lf 13422878792)) (node (node (lf 12416458889) (lf 139652204724308) (lf 12416458889) (lf 12416458889)) (node (lf 55530505150531) (lf 7674755349754201849888) (lf 55530505150531) (lf 55530505150531)) (lf 62129856716849) (lf 17046790244)) (node (node (lf 10625612834976808796176) (lf 114362497499206) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 972888033719779464) (lf 936853188446388286) (lf 972888033719779464) (lf 972888033719779464)) (lf 3195157) (lf 123159932829740))) (node (node (node (lf 1187977) (lf 139650191458358) (lf 1187977) (lf 1187977)) (node (lf 7449468967) (lf 828750301761896460) (lf 7449468967) (lf 7449468967)) (lf 66526426882133) (lf 3342703)) (node (node (lf 1812127763) (lf 8265096218100487585864) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 999900282413105174) (lf 16711622837) (lf 16711622837)) (lf 195720049893412) (lf 2080903)) (node (node (lf 120407060603027) (lf 1035951066443448416) (lf 120407060603027) (lf 120407060603027)) (node (lf 43435608825923) (lf 7969903257133114802212) (lf 43435608825923) (lf 43435608825923)) (lf 17114783975) (lf 981884784794320924)) (node (node (lf 15100813457) (lf 7674512142180183867400) (lf 15100813457) (lf 15100813457)) (node (lf 5436465223) (lf 1071971072872398928) (lf 5436465223) (lf 5436465223)) (lf 3211553) (lf 12080218164)))) (node (node (node (node (lf 1204359) (lf 119858847645748) (lf 1204359) (lf 1204359)) (node (lf 10773348923200854310916) (lf 7453277314084833198088) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750412361) (lf 7969930297422576746566) (lf 53331750412361) (lf 53331750412361)) (lf 3375413)) (node (node (lf 85771370446980) (lf 15033172044) (lf 85771370446980) (lf 85771370446980)) (node (lf 12148170915) (lf 909804097522712588) (lf 12148170915) (lf 12148170915)) (lf 122060489244874) (lf 810733704162213916)) (node (node (lf 12147990677) (lf 136347495612492) (lf 12147990677) (lf 12147990677)) (node (lf 1144019320927797406) (lf 891813891624452122) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 62129454243941) (lf 1008922874092453972)) (node (node (lf 87971467575436) (lf 111060070252556) (lf 87971467575436) (lf 87971467575436)) (node (lf 44535120453701) (lf 909828291207708714) (lf 44535120453701) (lf 44535120453701)) (lf 3162371) (lf 12080021548))) (node (node (node (lf 2483134469) (lf 1008905280094470196) (lf 2483134469) (lf 2483134469)) (node (lf 11879637129) (lf 7674728314962298044424) (lf 11879637129) (lf 11879637129)) (lf 14698586323) (lf 3211591)) (node (node (lf 1433735) (lf 2080854) (lf 1433735) (lf 1433735)) (node (lf 170428463505446) (lf 7453367392674450538516) (lf 170428463505446) (lf 170428463505446)) (lf 1144037465621479582) (lf 98965107015732)) (node (node (lf 10134659209) (lf 116555749441620) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 999900283084193824) (lf 5033746499) (lf 5033746499)) (lf 13503521126143398363182) (lf 17046790230)) (node (node (lf 12819112095) (lf 12349423658) (lf 12819112095) (lf 12819112095)) (node (lf 57730333810761) (lf 7453376415266868084784) (lf 57730333810761) (lf 57730333810761)) (lf 3293449) (lf 1008916274136809516))) (node (node (node (lf 319495) (lf 864791191529979958) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 1071931485487693832) (lf 26941055131685) (lf 26941055131685)) (lf 117112082825364) (lf 3440993)) (node (node (lf 5436219409) (lf 17047535718) (lf 5436219409) (lf 5436219409)) (node (lf 12416639157) (lf 7305631311597431685142) (lf 12416639157) (lf 12416639157)) (lf 123709622460577) (lf 14228185172)) (node (node (lf 828750302433935496) (lf 1117015860944044118) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 55531042054213) (lf 936836690403262496) (lf 55531042054213) (lf 55531042054213)) (lf 1657386792661942320) (lf 139653412872294)) (node (node (lf 10625756967207516209168) (lf 118761215164496) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1486230763019452426) (lf 972885284000301124) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 3227927) (lf 136347495727148))) (node (node (node (lf 352267) (lf 12885606464) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 720652913172807692) (lf 12819243183) (lf 12819243183)) (lf 53332287332425) (lf 3252619)) (node (node (lf 14161191059) (lf 109958679674952) (lf 14161191059) (lf 14161191059)) (node (lf 2039993) (lf 7453376400973216923670) (lf 2039993) (lf 2039993)) (lf 61029942616135) (lf 105562176667712)) (node (node (lf 981870491076804746) (lf 126451354222692) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 56630687899719) (lf 7453277330577507614758) (lf 56630687899719) (lf 56630687899719)) (lf 206716307046488) (lf 14631010332)) (node (node (lf 1335331) (lf 828744803935240200) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 130854232637544) (lf 6375989323) (lf 6375989323)) (lf 3162407) (lf 123157382692916)))) (node (node (node (node (lf 1335435) (lf 139650056945716) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 909828288926007304) (lf 1368103) (lf 1368103)) (node (lf 62127843418185) (lf 999907975907491910) (lf 62127843418185) (lf 62127843418185)) (lf 3506485)) (node (node (lf 385055) (lf 2080844) (lf 385055) (lf 385055)) (node (lf 819754100241744018) (lf 7453160227091591118868) (lf 819754100241744018) (lf 819754100241744018)) (lf 999919527894007962) (lf 98965106622508)) (node (node (lf 14295670933) (lf 123152819290188) (lf 14295670933) (lf 14295670933)) (node (lf 175926223028256) (lf 7453376403172240179226) (lf 175926223028256) (lf 175926223028256)) (lf 62129454243913) (lf 1117009264881107028)) (node (node (lf 2214846487) (lf 111060741341206) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 7674755355251759988778) (lf 48933703852103) (lf 48933703852103)) (lf 3260675) (lf 1116991671687872556))) (node (node (node (lf 9463472261) (lf 1116991671688265780) (lf 9463472261) (lf 9463472261)) (node (lf 12416589961) (lf 7674737322161552801800) (lf 12416589961) (lf 12416589961)) (lf 14698569875) (lf 3457353)) (node (node (lf 1695919) (lf 16644784248) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 7969885233938512265236) (lf 105015777091735) (lf 105015777091735)) (lf 53332690018385) (lf 1116991672963498036)) (node (node (lf 12416458903) (lf 1008922871475208276) (lf 12416458903) (lf 12416458903)) (node (lf 15235326147) (lf 7453367399271520305184) (lf 15235326147) (lf 15235326147)) (lf 16040911023) (lf 1117015862219309152)) (node (node (lf 14966579355) (lf 13289062470) (lf 14966579355) (lf 14966579355)) (node (lf 99135754527527676485877828) (lf 7674755358550294872112) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 3293453) (lf 17046274092))) (node (node (node (lf 1368199) (lf 1144030865799151670) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 7305586270103599759372) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 48934106488855) (lf 3391845)) (node (node (lf 14026940557) (lf 119859653247040) (lf 14026940557) (lf 14026940557)) (node (lf 1515703) (lf 7305658333195195957270) (lf 1515703) (lf 1515703)) (lf 1013431976446263456) (lf 1785867)) (node (node (lf 972878685320429704) (lf 126451354222678) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 117111478853765) (lf 909828290805055524) (lf 117111478853765) (lf 117111478853765)) (lf 2023603) (lf 139654620831864)) (node (node (lf 12953329823) (lf 15972810856) (lf 12953329823) (lf 12953329823)) (node (lf 981897982089117834) (lf 972886383511928902) (lf 981897982089117834) (lf 981897982089117834)) (lf 3195163) (lf 17046569004))) (node (node (node (lf 1400971) (lf 13422395464) (lf 1400971) (lf 1400971)) (node (lf 12819226791) (lf 7453250294686092181516) (lf 12819226791) (lf 12819226791)) (lf 123709622493385) (lf 3449251)) (node (node (lf 14161240211) (lf 109958679789640) (lf 14161240211) (lf 14161240211)) (node (lf 1432179870104141854) (lf 891795196571336726) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 1612349146718330918) (lf 109960223178824)) (node (node (lf 18143888236557) (lf 17046569060) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217785703672605851654) (lf 972878685722574886) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16712122584) (lf 900805694897848348)) (node (node (lf 11208532131) (lf 7453178234893030866952) (lf 11208532131) (lf 11208532131)) (node (lf 14027448523) (lf 909831585313407038) (lf 14027448523) (lf 14027448523)) (lf 3309863) (lf 136351522422836))))))
set_option maxRecDepth 524288 in
private def p18595 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2360d38057056a330a036c08d069a2e1c5d98b1b173628b45798bcd034a033c0fe807504c6015c2ee8b3d044605ec1b98c97049e13d430386050cee1a242d985c30c22019403680a3051600cc1ba841886e701ec12b8b65008e025a111c0ef034a01d402b81670bc2177c33b86890b66175c2fd85c30bde01940368cdb0446028c0e8803306e613d420b85fe8bbb03bc0d280cf03fa01d413185dd049e181c33b85b3193a051455945dd81b6033c03a807b04ae18945b28ab3008e327404785af02f61a1c2ee81668bc701d4687434d869a2ddc5ba8a1116222b8403b81a701de05ac067805300ee09942f085e30cee19b42d9860904a6000c03245b780a601921a6c05704da0d3415a8ad515ca27ec5718075034e07f412986070c1619dc32985b30bca16da2fcc4d7086516de067807502d60004032434d84da0d344ff8b1515aa033c0d585b6869b09b402b8075069a069c1368b931a162b8a046c5f901190e4e5db836f80c20e4a1a6c1fd04a6181c33b85fb160102365c38bb316362e6c5168af3150e015c131807503fa033c0d280ef005a09641278c970c0e181430584f50cee1a24329859d0b66170c30885bf001601a4051828b011a0d341b78419883217fe5fc8bfb096e2ff22fccccd0bfe2c4458a8a6d1626015c13680730bf117fe6668075034e341c0d3807504da17fc5c98ae503fa03bc687c16b1a1b33041294d0989a606e425c45ff84da069c68480ef0bfe342e50a80cf0b6d17fe1368057034e01d42ff4d0984da015c03a8ae314c217e658082590bf20942666cccd16220ad456a4ccd80ea069c6668d0796ee2dd45708a7d04ca03bc12c816b04a2330666085e2999b01d402b826d056a2b944fd8ae314c2033c0fe802d04a6181c33b85b300c918a632986288bff2c040b58ccd0bfd3416681849b10cd340e5bd82b515d1340634385dc99ff19dc34485f50bf6184410b822319fb145c1454cb5801632d42ff4cfb804a0da20dac1b5018131fe63f82528a2b103428a4cf980ae088a668c05719a133de0748401018133d60748403018133ce0fc822099e30a3c06045d38cda174a677c2b5160133b631a85ae99d7320431b4ce985be0b2a1ebc33707ad339e1348b0099cb01b465281d499c70ad42db4ce184a6001c0b24cdf805a023266ecca30c0d32de029803103f632dc12945cb8b96028a66dc0530259024605480af0121336612b828899af17040514cd5889e0d8a63dc05318f5323e029806c98f700c403245db819a098c2db428d86360a322dbc0530b6e194c2ff8221000e000c63d45b780a616dc2ed8c8e99a705ec0e84cd181de069403b82b502ca330c62585e0999f194c305463d8c5618f2666c6530bc9332e2e180a2999332e41904cc7994a073a662cca30b79330e077812a849b01dc1264cc18cda182265fc089197b182c32985be993301ec06e8c98997707c42704cb98cfa18ba65bc60b001632d632985a08b5716ac3254cb3886a132233ec67f0cf917262e480a28c8f1a2c323460f8c06183c1444cb18a3230da312c0db0c4932be20280c0995b0a141244cab81b2166263fc0a318fe1812654c6870c05329e33b85fa994b17c4651c6770b65327602b8c9c994302f418b4c9f854631b66368578993b00bc03245bb8d1216ea64dc0df1933011c0474c9780ee015c0fe8c91049e17e62fc8c958d1218122fbc0571921168e064825d0515166603d803f011d00162fb85ff0b32168c2d7863b000917162e280a2800b00140344c938bfe194c31d4c9183fa088a1c0c33708c20e02647c065000204aa646c6890c21322e04083ff0181171e2e380a2989719dc2eb45c78b8e312c09546158b461852002c00506fd189603d81910c49175634385d49913015401880cd00ca19ce05186730b5d321e33685e298ef31dc2fb4c85834a04aa641c6870bed320634485de8c6b1a1c31a4c7f8d12170a2f6c0d3039e028c33985ec82eb01f40ba4c7d8bb219b42fe4c7b8256019463cc5d518ef1a1c2d745cf8d12173a63ac5a30bfd035606a81ce960307f411046738d0e1702312c045011d16a62d4867282f301f40bc45ad8b5a189256fcb0115be13e457f4c738ad231c617985808b5716ac3414c6f82020562636c67b0c331a2c30c45a78cfa169c317831c98d70a541554c69988e00a2633c31f057218b631686238d1a188a632c1cb063d318e0f181190329186e30d831f0b4e18ba630c07107a1317e179858298bb039c1984c5b83d61382327c68d0c9d316633f861a84fb09f412a4c57898e10d633e867f0cad10ae21580ad08693156236844298a70044012836298770d0461d4c5185ca0aa2491c923125b314428b85231259314649785191255248e49389250a3a248a627cc4f149e0e845204c4f989a29441d28a3e8c1f1a1c3074c4d876e0e7c522438b80c20e2a625c66d0bb1312605980b90051311e10182050acd311603084070715310e20880c09883029c05a81f4891312242c24c3f81ca0a4a61ec2790a9130ee040840707bd30e6040833b187112de200806107820ce41c644b3896e02f42594c3987fe0f7a103c20704a930de2bc8c3589de30ce33d865f8d16197a618c4270852030249bc937128211bc4aa493788e611e449b4c2f887210ec0144c2d850e1562615c20704f608c2490c41f084624821dfc377077d) (ReplayFast.packedGroup 6 0x4fc0a984b704b229645308a9501da00bc2ff81a50b5e182c2ea8c8307be0fb409685f70666117c27a836f151512de0fe82610c42093427a8607194612da4e5c1fd04c22a0c55782590bfe337412649af82f6059a346c17b0d17059c66082528d131824643816683f726ac01c81fb13691a1e623821c83f707ec023866a896f033c2ff8c8f0d0e2b1c1dc83a7158a12dc55d41fb83f62d7c0a285b28d0f033c2ff85b700662ada0fdc0cf04c2095c0fd467f8b5e19de65482528b6716cc12b89ae8b67033c0fe826103f609342d98aa48ceb0a0c2c74673984613ec6094039807203243398a7313c203240a78a828ce700e40618663048a19be02380928cdb10041b74663807e17260618092807326d433689ab03fa015c13080770cc6278412c8621049a13d43038ccf189616fc337813513f60694077812d0b920dec1f68a3d06de0ccc19c859d007228d2337c9e104a227b401a80888cdb26ac4c6803f0cd7036c049438f872231f41c7466985060302331c14f1381198665185b68cb7037c04941fb83f600c432cc24d19ba16da329c03703f60dce0448cbd04990cfe03b825703f60dca19ec33f067a159a328c5b718f20e3a168c18105a1192e073842c8c8b19cc2ff464382f6023a168c0ed0bb10b26164855f05a11906112863f99260dfa20dc05308350dce13083728c6701dc65b400580b20012318c19f1911176613585d887af01e41eb438187ee0e02315c06119ed176e0cf85da8c4f01cc66f462184d2325a309c3b9189901ae029806a80cf014c033422180ae08820b3c07502cd05ae03a816a86ff01641bf408980e602221bec05906f905a603a8168844b015c112412d80aa04b2095c0550255022e039808a84a701dc12946118cfe1982307c68b0c851836345860c8bcf1a2c2f345978cee165a2fac6770be9174633b85d08c171a1c66b43df8d0e0f7a302c6870c81180e31986308bf718cc31041b18cb606c22f9c65b0cb117ae32d86508bd3196c32545e58cb619122efc65b0bd1177633a866a8b8719d431f45c18cea198a2d2c68d0cd11686315866e8b3f19b42f944198d1210620d8c5eb0361002e2d2800a8b3b1684005459b8b3e002a2cbc59d001510662cd800a87bf165c0054065819a014c032439180ae339a1c7c0ef00aa32121c6c19d05190246024809084fb01fc13e431b81020f7a04bc07b012d024e03d80928463017c118425580fe0952103c07f040d093e030838c82670174099408f80f6023a04ac07b012905ce03e817282e301f40b8417780fa05da111c061071d0596030839081470d04622406d80be30aa034c9cb00da106405185c104ca05940348b1114da2c4c585807304b207f42ee4069834e088c02b8069142a29fc59680cf005a0c6c0bf8065998e0192111c07504ca2dd45088b2b14fa033c0bf802d04b2088a0b2c1d5026a099403b816515422c444ff8a6d03fa096412785b38c0e19dc2d985fe82cb01dc09a8265034e05940fe82530c0e19dc09f860e84a327b40c089e082cb01dc53e8aa704b203b40c0825119820592051c06d0146170658a8b77172601d40d3826d03fa094c30586530bca2eb409f8b2f051a04e4555428d80ea03b40be81648147106403680a316262dd450a81a703aa2cb418d828d155204e45cb441b898a0ee467242ff89d200a2146c0cf02fa331c64e41d5827e2e5a051c41900da177c0ea806913fe2c2c0518aa102722c62034c1fd00ee099402e81a700d2094c30286890c4e0a3409c82ff16650a360d3826514f507561328a1116222cac06781a706361844553813916f5028e18d81a1019e07f402b807704ca01ec64e85af0b661a1c33b85c10c0617c430980a3049e07540e7828d04ae106c0bd8b0f19362c8a034c26500ee07f412986050d12170c30386770bf616cc2ce81a700ae03b42ec817d140e033c01780a31922002c03483ed09ea0ccc1b88395071a2d1a53dcaa305ff0c6c17f461182fa175c0e745df80ee099420c806d0bbe07f409f81350c1e19dc30382528c1f16cc50f8aaf0bff033c64e45df80da04fc5bd441980da10640a08bac883301b420c85df02822e5a2f0c0570c0e33fc30245df84ca01dc0fe813d0bbe17845368b0b04b2177612786050d1218442ee45e183fa09940a08a831666032412c817f0bc117f62fe817f02fa29622feca7303022a8a2f7c23d14f5178603b82530c16194c2df85d9000202222eec2650bb9177e2ef81411631177e0fe807704ca069c129860b0ca617940b4859981b205ec2cc45dd81a60c6c14445d980ee069c686816488332dd409e8b2b0636034c132841916f5175e03b85f30bde19b434486090bbe338220cc077047a2d6c0fd825706e7183c129428b991a1812111ccbf04a101b60368223170e2ecc5cd8af3179a2c6c1b98b3d01de069403a841901a60a2a20cc257047a2d92145c1fd04c6015c02d824f192e181c30284f50cee1a242eb85c30c2204b4051828b06f60fb45fd8391078a2ffc2a88bfc86eb2d9411e8bcc86e7053c5e6422384462c545bb8b9315ca0d360d380ef04da07f42f14223936a088c5898ae3056a02342ec866d0bfa09945cb8057047a33cc5ae422383fa01dc02b826504a6181c30286770d1217ec308822301a633bc574814f15b1088e02b82651602340c15a814f047a2b6456e831b19b1)) (q (ReplayFast.packedGroup 6 0xfe41f88af7078a2f9a0a7c0c107da053a1bac2bf06e709a401c416781de059a15fc19d034a2b62003c13d000d053e13481fd00ee015c63f4007800e05ec2cc808384d207f40d28688800f053c6558a82800326d413481fd00ee015c01a808301c2037407280e913fe28b450389e106e6291c0bf85d70d16094c00381d1000232542dc8ccb082a022a041c035010605a64ff823f1631020e4da803502d20afc041898d04d200dc11d823f16bd0b4611d8adc8107020c13481fd02fe17f45038b3d04a6181c625808d026e2b6215fc1fd07260afc51682d119a2106a15fc269006e0afc1ba4393810609a40fe8393145a094412986071896023409a89fa872716cc15fc26903fa094c3038ca7027a08fc681839082d326d413481fd057e0e4c1b982530c12321c0b44599847e2ba21c9c2bf136a07f41c98a2d0bb23344076841b93f604d44f64393857e26d420d8a8719a20e4a20dc2bf136a00d411f841b03222f340fe85d901da2aba15fc035057e166402289e08b3316642dec23f150516ce11f8bcc857f0afc0bd89b504d207f403b8057083628b44f081a700f6094c3038c951896332c04683ed13f606d602e81b4883726d413481fd19562a1c1298607189602341c9c13d14c10afe0bd89b504d207f415f8393145a281c0be825313da181c625808d13f604e450f439384d207f42cc8a870bfa094c3038c4b011a04dc5304373834e067459e404582f632ac0478a07008a05f44f642bf806a09e405d826903fa01dc02b841b03ea0afc26a8373145a293452481a707fa31fa1b9c03504f202ec0fa84d50b2a04f40a782c91956341454342bf806a09e403b82bf072632ac51683731499106e1938a831956287a1c9c077150e2a641b9c1a707e631fa15fca4719562a4a135c4d503e909760e28310800f09ac6808ca904ba001c129428d81ba19ba12ec1a702cd095e13b81c519e908f60e28140842f03c40994149867a0d9a032c02d02fe0192034c41100d105061418c42825b10340b240db8ba216f2069cca503a101a62c6828c807307f43444035938200d44dd403784b6194a01ac069136a098c01c80d3006a2c4c53681fd04b209343038ca301b6034c58981fd04c629b412c824d047a2c3c01b85e1164d00d601a89b904c607f44cb802d0259022620089d4806b034c01a8a7f142a05fc11e8089006e2d72044c263047a2e945ae81f904ba02242de85bf0bea329c30a821719fa33e201ac0d3038e050415f814913c227ec01a813913d905060fe80d3038e098c15f81410293052413185fd04ae17bc01a823d1549050607789e104b205fc0a0824c84af095c329803b14b10afe0fe80d304c604b44f085ef03fa098c12b824d0bc22a5a096c0d302fe09641b94039936a098c0348039162629b458581fd04b2032412686071946053c06dc9ff005a16da01cc039137101a601f806916ee2c545c98a1701b62cbc0968bbf019a09a40fe82bf0cfe16da15fc0df0056024a096c0cd033a0afc5728139155600bc09642bf81de01d415f8033176a0e4c2d78c8f07762f0a1c9c26900ae320c30585f707da0fbc27a8659176d0afe13481fd00ae16dc2d78c830c160f7c2fb83ed07de0ccc1c940db97260514555802f057e036c5e1439389ea0e4a06dc26901b60c564e5806a81b7036c1ca83bd07522f045db84d7080210b215fcbbf025b034413489cb0b6d01a601f8069025a2dd450a805704c6033c2d98aa902722b8c0a28b2d0bb60acc15f8b9f008a196a15fc13915c62c4c0d2807500f6191415f83f307e202ac0548ba71746163418a8319083605345d046458c1616bc64783bb174916ce58986450b662e7c06f802f162603b4067807504c6015c03d81b7064604fc57181a50ca217fc15985af1a02182c3348ba707fa2e8c26a89af03e919a61f6828301820c54030858d173a0fe45d145b3962616cc322cb2d0bfe16bc680838c8b67033c589807504c6015c03d80db057e04fc57181a50c890afe15f83ef00c22e72096c9a70cee19a44da812d0b6604e406f899f008a023c0bd89aa8b6716cc023865a8cef269c33b89b513a604b24eac3390715274e4ea89d29423009c1b249d593aa030c13083bb191e272e0fd85ae8cef26d401f866901a6272c4ff8b230cee2a840228139029a2b54592819f0772131464785b5011e167c66949cb936a04b40498045008e16ca4d5c1fd033a0984344c0ef0d1519a64da81fd04c200fc01c89ff161605143348aa08cef07f413086698cfe17fa01fc03f01b2024a15fc3f1057e07145d142bf87da0fcc0608283174d0a361418548825b00e4069819d136a07f402b826100ee01a409680ab0152036406f8a47057e31fc1f883f3149229342c682f1062904b603489b5007204b40aac045012504b60ce81fd04c219dc096898c82830674344412d80f607f4130814102aa094c02d80d3033a015c13080770c0e182464a8c4b194e321c66585f707da13d4146838d158e2a7c077812d08be2aec1e28164851b067414683ed158a0fc41f98ac915960714334467781b227b40be838f81da1a2a15fc2b3057e0e3c4fd46758cea0c4232cc33906dd00e601c89aa8c43051454144b78b6e00b454141fb83fa19da01cc1fb0072033c4da81fd04c212dc0a28a8304b200b432c44b783f600e44da89cb019e07f402b826100ee) (ReplayFast.packedGroup 6 0x20403f855b0ad615a4329467385f21642337c08100fa126a032c19d00c919b62b585808cd307c4198466386b213b232cc3590885194e2a485328ca3041c2fdc2a50bf61936342857a8c8b11fc22846338a4630da304c07b00fa1822312c213186d1886040807d094e126a304c1eb032d1806040807d0c01181e15285fb0c99180621b849c8bfb104c1e842b9857215ec2d68684803b007405781328bef16ac22245f5986a15da105c04901250826104820b0acd0fde074843087bf015c0fc83de80f301e41fb860a898b046c15844bf8bea12fc2628b428beb302c2618b408bdf06dc06045e381ca17860dc80c08bb3103c0b245d784e6174610082548b93149c29189028b7f1474290851911fd16f629184f30b7330cc2bc45b38b521a022ccc02d0a6f0f8404545058a1208c20b3c1a502cd140e26a842c851710642d84289809e00a2130c4e50ae6159a126c26105120a2c12641bb87f613dc1bf40f9837603e409944eb81ba024a26fcc590c5d12de26d84dd091610ba24fc277062d106e20d833086d707c41b5441b84ae138220ac3dd093d0fe6235844487db197c27743e985da0aaa1e2c2f30b090e4e08b82aa871f047c17382aa871b15b42c0437581e605c21b9c34b08850dc621b845086d7138426d833104ae0caa1b0c361002a0daa1a6c5fb05450d1621b84528687197c2764335886e115a199c2e705610c56250849885ff11bc157c251088909ae0f5832a84a701c41e942518bd208fe341857a83f711cc2bd41dd886e125a0eac55d092d06462bd8cb9063d061e0f481dd018105d6234857a82d3048c157414f8232114a039c07900e610841f4407580ea01cc09fc1cb030d04e6073826a81fb0dfc6768066818f06ec07c81708187122c26f409d81fa05c204cc2df026502460d582b50255023607981b3031605c2041c17102ea03fc24b40318062019a03bc4eb05fd011628185050acd00e60fe826904a6181c65382b5072100de07785e2806b15c42c7402b868a0d0c2b34001806a26d4000809d006e00ac50a80cd01a203145968b9f14fe1894589803916ba08e45cb4039955200bc03d81f9007209dc0db862b173a2e941d484fb00d631dc67c403983f22e6c01c81d515c500e615a808d18fa0882015c035005600de000809b013a26d401a8037019a0344062803916162c8c53680450c4a2a82022c07b005e011413b81b70c5607ec58f85af00d60ea459340459636011456a813f1631011615a80eb072231f40954039800200dc06280cd013a26d401c8a730c42296401781fb0b5e01ac5418a97077a054c54a4039800200dc06880cd013602744da8035007201143128b4f166607f409c823915b22ca4077803100ed011601c8001006e03344da81fd013a189459e82530c0e312c0468ad902722cca01cc001006e26d401a803901a2033404d809d008a2a8c5a7802f01da07f403bc68d04ee2d4c18a807b076a0ea459f8b47012218aa022c0d1013a0114557809d01da07f404d868d01860252022c277036e07ec2d7807b04720114076802f00d601dc315808302a62dbc1d38b68810709dc0db862b02a607f412986330c0e329c2fb867306e20ef460a4077872a07f41ba815304a618cc610860706660e9c6538c110bee13d41114045836e09dc5628aa50c5600c455d806b074e054c5634039800200dc06880cd136a07f404c809d00ae00e45518b4f01da00bc12986071946329c2cb833300d617dc1ca837109ea01dc5a34039800200dc0688099013a26d401c8045155e03b401781fd00ae094c3038ca3194e165c03585f706660e541b884f500ee2f6a022c13f013a034401c8099008a03b4017808303fa026404e805717fe172400a804917f20ed403585af19060f7c2fb833509ea19b45fd408383fa015c12986071946312c653859700d602342fb8333072a0dc427a8af700ef1004127404595660d3454f403983fa2ff4129860718960234581813f17cd00de01a8169000226d401a8077007201144f080c7140e287c09c803713f5011611f8143071900e603b898d026e027404d8045047e00e2022c0c3008a0644655407783fa02741b9807704a2020c0a74077847e01dc1c6ca83018e2cca03bc23f027a2a0c03b808315d10dce331898c807300e45744001800226e215fc295055100ae11f8b96800326d401a8001057e00ac1b942bf80560afc1468b5e86eb0a345b642bf84d2272c63d402b84d207ec2d78c7b0b6e323c0158033005e0afa1b9c26903f616bc25b42d180ba070406042bf872a08e415f8b67154a2dc419c83bd19aa2dba15fc23916d20ea45b84007805a0ebc1f28067198a022a000c9b5006a0004003816882ff15042c7400784d207f400380e101ba03944f08a0702fe067415f89fb143e04e41c789ec857f06741b94007800e26320a7c9fb143e04e44f682530c12321c1c6813f140d00de041814504a1001e003814f04d208fc01b817f1665053e11f813d029d00de01b823b16bd053e1348077006e020c16840778302050c5574007800e01dc00385bd00b6070413b807b01820fb4134814f033a06a45a8814104ae10345aa8b4f168e13f42fb86010b4214dc2a58b52829f016c0e0827700f6053a03bc5bd047e01ec15f805b04ee09a40fe807700ae01141ba814f18fe071458280bd07e20e4c2178be68727))) (q (q (ReplayFast.packedGroup 6 0x27ce1d483a3184927b606d89e113cf01844d285c68df31d6414386f893cb01842e349e181b6018402d89a5189e2914030805b189e294c030805b189e0e7c52849a5872a263605c80a7085d1bde64081668d3b017c34e46a3948a0e6451d4643948228e41cd8a5289ab017c02d89a4884b31b415242398e5e1bdc14386a281b708e426a805b01b61094268814d1449109626a80db084a190c02d814d144d190e02d83a10c85109606d898d09a9036e11c84d5084a0e741da83af0696018406d84d1183d036e030814d01b5109611c84d500c21094268814d13c22f744f1c3a917d9278603083a3135f0eec5f145d387763012212c061084a05345f04425872a0ea4212844f181d10966078417803600341b3423989aa174c2128417135e016c11c814d0a27289c1cd8a1a84730e5411c4417935e0e54030814d082d10962e9842507460ea42894425884a26bc39e83950172029c030805b0e4e11d45298433189d27561da8c1c8ba7278426a85d313aa01840a6825893c313542e9898d80c2016c0a68a1c8ba7018402d898d0ba629024c6c9d5072a02e405380610ba6300c1d7898c93ab275426a45d3884a26bc2e9873c93ab0e5405c80a700c2016c00d800d085a0d8c22789e113aa171c51f49e1872a02e4053842d003600341b1844f00c2016c2e38a4093ab018402d86128b8f171c1dc83bb1839171e60b83bd18311356030805b09aa27ac2e38abd13770eec56145c789aa171a2e9c4750e4d171e02d806113d62b041ca80b9014e2b0c1de85c7157d13561ca80b9014e13541d183a9074e2b3c5668ad10b8f134421944d580b627cc02e89e313ce10942e389e502a627c41cf845f13de135439345c780b627cc02e81c702b2174c26885c6933716ac2bb45d380b60e544da85c781fa27ba212c3950172029c02d84bd012210942e3843313dd171e2e984bd084a018402d85c7143a053452045d3897a174a2e3c9af0b8e266a4dcc39b146d266e212805b1372266c51349b9884a02441ca80b9014e016c0a68433149d266e1ca805b084a288c4d7839b0472286a34ec05b04891a4e34e81cb0df1190e0a68a208c4f09b46714513872a02e405383a70c4d109628984250122190c349814d077a0e5405c80a700c226362168c1693170bac0934693935e171c3494643874e0e542128513029a0ea405c80a70122189e2168c248a2702441ca80b9014e144c1d484331599144e030899a8a1f144c2ad850e884b01842128aad07522ac2212c425028e01842d045d3935e171a2d0c5a1077a0e9c5f1442580ba016c212815e8b432f7c1d48bf2884b0e544d78061082f1244227825984b20ed41ce8be284b32f4c1d48bd881b72f741ce8bd481230e544d7806100b6105c06d8a1d077226ec5ef8091155a08e622784908123036c030841717c20174573805f16f2107421280eb047216bc2d885d50b7602445e582591502029c006809284b3016c0308a1d005e040405a805d0032022c313817b03062cc413e898d172a09645d5423980b6018450e802f0b6d036e20b806100ba036c4ea8afc81b7105c2d0898b077601845618395135e109420e84170b4226e4248844102a6029c030800d005e03ac4ea8b4b01b62a3c321805f00c22e34017810b0ba616d463d85ff16d608e45dd40db8306036a4eac5a1072a26bc20b898b1372124405c80b5096a10dc22b89c1803600341b249bd937a2c240c08a70937b060c0be8a6a93730eec1dc80611839262e2d083bb0772105c349c061029a30722e5c6f10af9171e23e84710e61168620b853980b601844c5441788460e841cf83a3082e109402d89b9144e294c4e0814d13ea03ac02d83a100be0e8c50989c1073e294c34980b9016a01840a9872f097226f41bb819f0ea214e42b7851304da1634518453980b6017c50980510b8e172c15a85a1146214e42c68a5693a732cc2be49cb8cf61864151438d842613ca06dc08b01b6042a170c06100b628741d08a2681fb018402d89f5074227aa004c2e10719000e004800301f92706030805d00b627f41d089f8937b018402d8a09074228124ddc3a3075e2f4a16ec56d05ba16024dcc06100b626e460f83bb148526e61d183a114a926de030805b07a100e601c84ee935f0bdc4d789b700ba018402f8bf117c22bbc5c0845f0b0615ac39684fb17e926de05c80b50b0615a425c49b58172029c21949af85ee269c33680b5017212e424789ab0e121d5c1bb8734935701845f049a5850a09121efc3df134a182a4d3c56905ee16024d2c2fb056d069e2b48580800b001467c41a5834a069c633499f83f226761378cf8932f138c299498d81ca0c940fa84d302b912562b88590860312540bc4271835e09c41804903830e137247fc05d00b607c40ac46f1868619ea2bfc5690afd1ba62b7858e8dcb0b5c63546c58ae20c1c2c9467f886e135426b8499011a0d120aac19702aa06522f2c5e50cc9199e175807102b918460088cfa869b12041a242698092025a0fec6110ce100e61a68666806f121c2c1401d8cfe1bb437482f10d8a007401c82f9006e15e429186e4806f01fc03e86790c4626dc4ce89a5056e09a40fe81a5006d00e637882f1003a02c403f801f0d1a08c44db89b3133a00e44de468d8ade14ec2c8468b80e2092a344cb99150a09645d8467f85e219de2c080b30162) (ReplayFast.packedGroup 6 0x15ea335c1950cd606622d3c2870b4d11b623688f9098623ca236c8ef11ea11b2477c933128611d4477446d91f611b44ab48f3927211c4479420b8232318c1058198901711cc4054a59881212e2526c05b00c2292605380b908620f32523c07d00f60662241c4830789290e08c848508b1284e08c8a12947b1444286840f0715186e30d82a28bd70be42ca438d8a5217aa0fec38d03fa30b24c9c087132526be0e584c8876f046422b43b1839626ba1d2c3b707620e946004a35996615ea518c47512a528b66198576944710dc2288345067601341b24a17890a114a50ac437009e012c22b45a78b4e15e2509c1e50335283e23b835708850d0e1ac8342941b11a41e84a09891e1612503c48f078916962d28678926b24d449f4a0588e620824ffc573059d23d6237847b11e927ee10989cb939615ea4fcc46f1055011e023809693eb084c15149f38a6a143a4f8c479055d27be1ff84d893db072c4f245ab8b5615ea476c35911d927ae28c857893d301c412248ed820e0a94476861e901f148c293880e8eff148c293877e8de700bc37949099212261428d897e93cf11bc23c895293cb33242bd493588e624d24f1c1d901812786117850e93ab17a433249c18a3a15da4dec61b054926ee29185548313072c0c448ed8bd21122261c47308fa23b2180c301098526e608384df854a137c19049af864226a665c8578889711e422545c78b8e057a21ac4350af926961ab8c548c0f181c1fc465188de19424cec4790ca1263616d82c892f300bc357490588f211ac39849018cf615da0c2c1cb030923f61e1850e91f311dc23c846b11f11b9623588b48073145c01c45038826140a06cc07b01b117261d489ae8a0b27944ea41a9835205aa065c5190b91001e0658006870301641c0403785ea00da277c51709dd06e61408504827306e409c40ff837e03fa13dc1170dc9081e13d82068e4f011c10e400389fa000a38ac421098d198633e85788c4f07ac26e461383e2136a2ffc47f06e117e62b58c70892b0c1c24a45f18ac614422f5c5590b6615f22e9c565059d171e10b8160800b037c04a4003800600122dfc04b024d16de291851d119514e6292851f0a5225e2289c0dd0525140e1d180d286030c0462744c3860229443098a52860327e42e3426d8a2e14942918904828324042df88fc81ff03fc18040d980b603640a0422183f209b4110444f886e12621dec4e7005100d6189803506210bbe177858086c707fc118432783ca0caa12cc2590e2a11cc388425988f211bc39341d18a3206b6378857881b713f44ce402f801a0e54017801b06c900be01789a501f900be4d2802f07520e8c1ce839513823022048c6b306ee1ae203cc2f70e6100be048853900c201e401783950172029c5f183bb0bf22f72048c9e70a7101e6017853900c2024412c89f104b2074401780db0a720c9c0678101072a02e4053806100be01442e381ad06c60ef45c78c1504c617fc2d7850300f2307a1b1c0cf0172029c030805f00a22e2c60982630bfe16bc2818079183506b600d800d18720d141b14079835a01e2193c06100ba27ca12cc153005d0746017853900c2054c4ea41ab850e0c82048c3270121034e2e983af076a3062048c0b7014e0a4a047c1ab0c4d00be0178061135100be06980910a720eec04780db019a00bc12c81d0812312f404841d180c2017457f40d3811e074429c80db00c22f7402e806115f2067c07580cd005e0e544f085b701a616c425e85cf021611044c6408f83a2036c0538061001a05ec0c1844f011e2a32227c0db02f614e41dd844f002e02d40b8444f82fa01845904259833e034a11fc4630bd608fa0b3cd0102cd07460e8819f00ba01840d18afd01b6016c08089ed09a205620e8c3950172029c216853901b6033401781d10cc217c20e8c4bd0a72036c06680b500c2005c0e8817b04b205c44de425982f6029c006808e8123130c04840fd80c2016c12c80fd146509664d78a3b072e294207eca3f075a291206dc25901fa018402d80db0a26287206dc25901b6018402d844f029a27aa227c0db01fa096422749af874226e2227c44f00b60e6c0a689e8889f016c0a689f485c3283c506839b1425034e06985b684b3113c1da82e104b2278c0308ac284b303f412c45d38ba63002227c06101fa0b845e980db029a2ad212cc06104b10b8607e806104b2036c07e839d0752053455c40fd81b60e5405c80a7003600341708363089e03f41d183a9135e2b3207ec05b072a006c0068363089e02e405380fd13de26be240842c85c3018402d89af05c22af44dd89ea85c30b844f1c14d01b526be06d839513da006c006848106c5263617b849085c30e544c6805b135e0b844f18a2085c326bc1d182e0935f016c0308a1d135e2f722d5c5ab088527ce57d83bd15fd27c65dc83bd177927b61ca89b48b430e941d88a3281b7018402d80db0b4227ac4f883a513e9168606d85a107520e9c56745a180c22afc1de8ac281b7036c4f0806113da168425083950172029c4f949ed89420e5405c80a713da27ce0a284db086527b6030805b143a288c1d28a2693ab275460183bd180927561d989d493cb0e741d483a718192786030805b13c2184c4f689e5147d27b61d283a714a127864f089f313c92786030805b189e294a06dc0db13c227b44d289f9874e)) (q (ReplayFast.packedGroup 6 0x924181829105a1105e10789ca87e3013c10e43df85ee069c3df43c588de16aa166caa300520434155413585ae15c414a81d9060e0b3409a832a86f3148c2fa42d3823e121422a42c1824631aa15cc123068909960ef8305065d07e61ee849683b30b4c63541af85a60afa094c4fd09f22f8a06bc1b302e102de29d873c8123071c19288fb0991019e107824680a3157403380911286019c2b486e103b20142048c0911882019c028846900ba016c17b815e80cf1b84028806708e6105c39a406780a202442ae86e1016e019c34940b78d7a0244370805108d2018402e805b016e310439884710e0e056408082a50bfa187c2f984cb08ba116c56b40b780a21574033c73108d2053c12c405180ce0144375406780c2017c2b4856b0eae00bc384848f05ee2fcc5ef84fb16fd014604886cb0db604a4355809101ae06bc37084a30af619ec30c82a305661a3c34286030cf2188c05b80b500c2016c1888051056e0c7415c82630c6218fa028c6e10bf6017402d84a30af619ec30c82a3007607340d1802f00c2014417d860b0dde16bc2b780670dce2a8428c86e2835f1b0c2b88a9881af04a435586e10af61a14301831f064209940d7868f0d0617cc017805b00a2133c1f880d70c1616bc4e585fb0076019c4c3898902a6263a094c091017202d4094857109721bec159857b0d0a180c02f805d00b607e418f831d038e0a1451282c1171228bc2ed8af483f3017c02e82f905be0b22094c1290ade1b04094856f0dc215ec34185f30cf6191c01780910aba018402d87090ada07e439141298dc215ec34185f3090626bc36d86790c9e188c33d8619005e15d402e805b078a25e436387030d220a8c2fd810106f604a40d883790882132424881c702b106c634286030d0617cc0e684cd034b035c1904129839204a417e81a503610dee075846486f300ec028810b0b9a118c1bd837907bd0f16370857b0d0617cc24189af0cf6191c2ae85870d2a0f1423386b08b0f1b842bd86830be619ec323806100b607e42ae80910dae15b602e805b0ad9120e37080910aba017402d86ad0de6120c37a856d890a053c6208c6f0bf5120e379857b0d0617cc33d8647078b018402d81f9878a110a06dc3fb03f2036a07ec05f00c227ca048c6ef01fa024420b86a113f61b8a20bc56f0dc211cc20b872c88cf046450b4417805e1bfc030805b08d20f3c1a581d10e55024635986e101221b0407e84730af619e4311841708ce15c415d86a888cf193c239856d08cd105e030846105e226fa048c0fd0dc21acc239823f01fa1b8435984730d8215bc04886af0af61a0c2f9867b0c8e017402d84830d620fe42648101038e105a241c6b301fa1b8423986c10ade1ae424180b9016a017c2428b91096a0dc41a58acc8907120c2c382f1138d161e2b786b909fa15c435485870b1615b415a89cc8adb15bc35c84fb1455120e2b886a90ade1ae4030805f00ba120c2c3858b15be018415a82f11795120e17889aa81fb120c07e86ea882f0bc40ab43c58ada131a07ec569078a123c030805b0e1226d420b80fd01a6140c2e486c9873a3022241c02f0d9215a42418708959f10c41e846c985e21d7c2b886c90ade1d543ac86e10172029c030805f00ba1c34218842117ba2df457582b509fa2f3c2c48bee8bfb018402d85fc959b074435b4acb88f228d2564c2f102bd2b1602f805d0ac6156c1674a2b80ba268a145c28b00cd1cf6030805f0a1d18fe2308a2a8adb0d2c20983cc84b3096438f846b0e7908860fc8cb5044103660e280d885c715b41718ac4834b06740d240db89fa18fc06d4033875e00cc0334ac7808631a2338c56f0a8e1642330c6610ce12b162468582958704cc14c82aa9583039c6574abf8902114a2f1c2790bc52af618583090181184e24086129577129c26e46438a0a190a55ccbf108c22f7a097c12f059d2a6616f8a98947b15cc1178a3c844f05440cd420d844e083255bc19301f2055a55ac1eb03352ace2b98510956310dc21d817884c30a541304a9796c62a1412d8b9882df05bc54b427384e60952557c1bd02f1130e261888708f6228a261c47909850c6e1a3831a897702a425d4aad82da1262555c0ab01520c4a554c3a107762872088c11100512a8e14b829900510a6e14d8aa29533017c05b8a98954f012432d4aa58386057a551c29d00512a864fe8461148928965c08a25175e2bbc2ed8b36953f107426749e382460ac20ecc72308d61cd20ccc19b033207640bc441f822e0ac21dfc41f077d03d607a80f70acd078e0f189e288ef107423b4a9980ba02d418982c8952f10fc24c447786a611dc6034a95801a006c02d806106d20f3a319c2130c652a4e07c8194951f14642918840951b15742284241841e0902545c227059d2a1e26c84e10956061a541c3390445204642285251021260e28d89829503211c53fc9fb0fbd29f653682a8897702b425d4a7b891a317a272c34b079d0ef627283bc94e701c412347c188e611e43e04a6d8432086c0144a6b8ae608bc27283850a21169e29185a694c301c41e745f78bee15f2475c35906ae23aa474c35906ae23a252cc46b0cb1255e1a584f092870464243845285db0bb40d3493394b21272489c0bd0861242e2af85808aab0a1c2aa48fb8942164a47cc46f122523d6178816091e711cc48548ef98ae) (q (ReplayFast.packedGroup 6 0x1b2460c42d780b601740ae4037823e0b9c635801d006e0dac24088fe806f0e3c2b2811f006e115a169c5030df62912027c04f10fe1084446404f883a108c44d4037823e0ccc02782e718d600741c7855f053215943e0803705a600a4017864085a7047c199804f071e0a642b2833b0f86261c45d4037823e0ccc027834b05ae0b9c635801d071e157c01b820f0aca1f0422a87b30dd60b4c44787c3113a1df420e80870e960faa22ac11f0666013c1738c6b003a0e3c14c855f0aca1f0422a864106ba1f2c51cc47311051906014864100ba1b3c242815c8f97047c1998455041e0d741bc888c8f87047c1738c6b0cd607940cd878d81f21e3222ac34b041e11f427942d785ce047c635801d071e157c01b8333041e15943e086e1118e0b5c169834b110e230c2798469068a22e216bc2e70dc2047c199838f0aca31ac00e82d7009e115a169c455059a0d7416947c1852e0e3a2a8c7c10f9611bc3e1454b8a9615445e4474b91b2149444746f58b1e0c5a1cdc39b0de9124e6068c1d072e309218dc49308120c6a387c74b0e1e0d6439040af815e0c4a51bc47f08b10b5e617845684c3020413082d685a730bc169443f8ace0d1e21f843d005109861a38260945f0b9c1974a2d8b26136c41d84d8945702a405584a7006a1652512c93712ea2584235894c89a313442154a17837a0272508c0ab017e12da07ac05b008203d24f9c46d132d24962ae84988eaf1d5c49249ef89d20f74299433f81920cfa2a6cc270a9a2f1221dc59107c6164a219c0e9086510e62b28439087629b40b449d58abe158c28649cd8ae2129c2c949c7861a19c2316c47f04a50c7e316831e937f10842ac43c1801e0f024cdc5271336283a4dac1b70a4126ae006801700b6049c0ae499781962fca408c80f1021263e41a87670396201a18ac77b020e1ff20b1c16306291dfe3bf878e81f703ec099498782ee12724c1c52712e123ee087811d00511eee27187ba9077039c47d46fb87421bea381c19f0e05115624284548e4703a441d40c38852030a0a0c0e90281081610283f084cb0b6c132464180b62b1a1b5c48106d5174e103824886c70d8c12445a5809631a21dcc26f0c810ece2ae85d2874f0ecc2d283a7073e0e6451b43b38e460ee41d983ab147d0ee660083b914651c8e3918c0292fb0d6423c85ca92ef104c2ac494994b2145c4ea866292870b643a14467886e119a22ac11d06be115220dc41b04d5241e240814e91f7101413648eb93aa13b2140c28104911c8e3918c168b5716ac21784d890771014219464187f613f432042d785ae0b3408d8c6a8107020c24d47bd82fe030425885da82ff12bc0bf47bb8a76081c29947b984fe08c22c1c2a90abe160a3c6c03f02ad1d0e3a185928c5b18b415b475383da1d4a3aec21307d91d3e2f7850c8d7f2ac40c9406980d21afc3a7858d038a0a0c18b82d90ea51d5e47588f106aa243a3a9c291066101a63a7806100be16340e28283062e0b6c5628ab300d11d3e14181c50b1a0c4a35fc6bf04791d1e2b784ab0a8a163a3a1c32b06520f8c2c8417782e205dc0df84968ceb00ac1c5425d84fe09720a4c04d029114e62b785928a4319d42c9417381e605ca065c0cb0a721d0c293852112ed1d0e29c874312f912a62548aac8e8714e44c144f389e6149c516473d8842154a394c43914790ab614a82d702360ab2061c1ef0185178604084090bc11c8e2d283af1481196623786588e2f2a4c0ab44f38a4e13ca389c1c5097117be2b1855b059509b614185ee828309e414940cb8282032c1368906849f01840608021049d06ee1d481ba8e1303a413c8cae87870f0c20041b5881e0dba099c1c10265039607281b485130cf4144470788a6053c1ba45a58b4a28e41d18c068b4b0e5c1ce8a4e8a0327ac2d2850086c70d8c1254703819a073a37fc04f06d107860f084da8df70e8c1cb8a3a8deb0eb460b46f38246291a373c0b1014a0a4c124409982c202640ac46c7845e0922361c117148d1ae635c846f08f21ca235cc71308e61c5a357c421099d19de33b807f0a761aba33bc6770d721d1c28e87428d731ae433b46c180f61afe03e81968d73146429187528d5f19dc3ae85230e9d1ab6010838a80ff020403f89968cef19dc37640d38752034a329c0b1015e007418845f18abe17c21c0c0b30162020403f865283530e0467581a88bfb15bc27185fc8cef0bdc33b46a982060a92353c1f109211796547883b0a3a20f21f5c3eb0bca13ca350c0df07fe10ba34ac1eb09b500ce06880328d27079447a4691928a14644a4468f83de1382339c6c507c6125215acb8315e20ad45e840f581ea00a2330c22f0c7f14ec271856f0a1918c618e85350ce517f629d850a8beb004c50845e3841e30da1f1c4110bc5060e291878c8303120422c417d830606040be40f781e603dc24c42bf85aa0afa0c1c18302f9000e1fd800284b7096c1f183de880310040b245db957a164a2d5c4d901ce136a0beca6f02fa29a20c0c181160d161e330855887eb1d2c35382130d7d0f0601083648413082413e4089878202221bfc33707ea0dfa2b6c0a9017a10ba203c011004a0d921f9c40706820dba15dc3fd07e6131a02ac05500ae0aea280c5190a0113362538498894712944f784968907047c15843df87be1ef43dd85230f7111c616c82cb059e) (ReplayFast.packedGroup 6 0x29a00cc00700be016c006801905e20874123401783a6005c01780fd0dc2001c173806708d20a14030805f00b6091c019810100ba143c29a81750cf61a0432385a901220fe403c40918e5e26ec395405d841e0174480865f0c8e05641fc872f0e5613bc396405d828a1d140a281388067001c173805f00b6091c033803301fa1b8423480b9016a018402e8157055615942af85f1013a05a40488d0909321cea0b4c20f0cae05a433e81450e8227043a241458a32148c3a8402f800e005c1738469005e029e02f805b048e1c1410783790e01014617381f10655005e00b818d08d2017c02d8979082e091a00bc0a708d2074c003806100b60f3424584850dde0d2c0a2867b0d06191c2f982f10dc2001c02e805b002e07940ab810108961b5a00bc00700a21b840488016814f02e4053842f03a602e424583f683a7001c02f805b05e209220c6c2f1000d05a632a86570cbe19f42bb847902b31c6438e84ef0e35053e23e84790df903f600382e701f90516030805b141a15ea084c12302d2159422b401780ba016c00b800d024e055a04dc1d70136074a07ec48b01d500ce003805d00b6079401940ed810e097a075c00700ba016c0f8815e816f159422940798e3a26ec38c4007800e190201ec4731469001e03c820f007a001c17582f7016e1c6438f86b10e3a148c64f40b780f2001c17b820f00c2016c24283cf069602dc3af875b0b7a1d3205bc06100f2001c02d8485079e083c17582f7069602dc07580ed029e16f428e8c9f0d6d03b63a885bd0e8103ae35e87590e9200e43aa407981da01e401e80070d96017402d8017001a0bac17b80fd0e3a1a6438c871f024e148c0ac80eb0916072c37040fd800e0bac17b805d00b612140ac810101fa042435e8749054a18742e084ed0e720d2c1b841098af219ec32f8619054a1adc276834b06e21ad207ec10100c2017c02d824507a20a1420980fd0e8a1d6428c8751016e1d6a07ec06100be03f4152861d0b52155c29a850f02121d2409cc51d0e81042629185170ea903f635e85230d6d03b603c8007016a029c0e38153028a07d40768345157e28dc1a5800705ee03f439c86cb00be016c0848245050a0c84317867d02721d442918740827314744f58744821315e433d865f027204220a7c1d10e8904e60e886e2821313b43a040fd8ac21574030805f0a2103b60e3803d000e1c7417b871f01d6148c38c40eb8e3e1b2c02f85790d0a180c190828513d101e601e80b9014e018402e805b00f21b5a047c4850d7e053a03cc485023205640f38ace807b00f426a8078807b001c175820f007a1b2c03c86bb050e1a7a01ec03d00f2272c2378238807b01e414280eb000e018402d808f007a071c0a981e70dc21bbc2bf86bd0d3a083c15183d10c3e104c076403d811e001c02e805b01fa056408082f7007903f603c848f0df21a92076c5f3120a133a03cc00705d601e4075800705ee03b437086ef01fa1d6405b87550e1a25243a440fd800e01e407580ed0dc20bdc220825900c2016c0fd867b0c8e110c1a58a4881db001c17b805d00b6122c0f38159020203b401ec03d0d7903b6030805b08de15ec33d864709ca111a01ec2a50c3e17a4030805b007901e60768079000d03b60768469091615ec370872f0d0216a407e872d0a3a161c210870a81fb1cac07e89ba81db1cbc076872d016e1cd2076c51d0af21a042d48977136d03ae07580ed02121a6c3658441000e063409c82eb13721aca09cc4690882001c02e805b002e00340e38138831b1b2c003805d00b6005c00689e5038e072c370848b0273262c0ac410981d60424237857b0cf6191c221834b14990426075846f0af619ec323806100b6122c1b983ce81db001c175828501d6017c02d80ed08d2091410789cb0d760de435b40ed80b601841e7834b078a08e2075c00705ee1baa047c2eb000d019e242811f05ad001e00380670dae190405a80a700ba016c24282d702be04640fa4067811e03ac076805b00ba1904245815f05ae040403340ed8c82122c16b811f0d6503ae04780070e21023e320848b05ae023c075811f0d5503ae00386d6811f016c02e86410916057c0f382d70202018407580ed011e2ae2076c06100ba2b9c576845b15dd03ae030805b02720f42047c6cb038e26f402f806100b6117c22e8a1d16f22f8409c8bdd01a2023a033c6cb038e137a01ec4e50891001e22a86eb000e1b84320848b05ae040417f86da800f001c36d4033822e055a003c47900ba016c2bd867b0c8e1114080850308f215ec33d8647088a110c01e81010d0617cc25e8067016a029c02e805b1596133c30380330b62173c0ab81f502f6001c08480eb01da29740c68ad280cf1b2c32082af0d92016c02e81010dc2055c0ae8469038e090425082a10dde014402f859305f2019c30d424180be016c26486550cba18643018321050a090415146c98202122c16b460780c2017402d89f708c22872157c2a10882190422a82af0d9227c4370805d00b6181a364c4550c820abc150844100ba016c398815f1356079c12c89c48c0f1b240af42af88d20abc398848b0c0e1b8226fc05f00b6137a367c12308ae159415546c983ce26aa26fccad09bd190601786ce8a07071c0ab4455834e1bba20ec47311dd0fae28b84ec871f2af43a1436b85e21d4a169c2d314a2))))) (q (q (q (ReplayFast.packedGroup 6 0x94c22682f4818f10e429180c712aa20dc328894082fb29ac33b857305be08bc0978071048e06ac363843f0ac617bc1028471060a0e1c4f082590799031e0bd857305be08bc09782470b7e1b1c64c8279050a30fc0ab84390a4615d451280c713da2022063c4390a4615d451282df02f6031c0be85fa80cf0b6c033408f8872148c04786610f29023e11782df00e21b1c13c844b0a260a4c61f80a908ca0464047444b8ae608bc16f812f0cee29ac03882470356112a232c5750872148c5128573045e0b7c097867714d601c412381ab0cc22a02231c1ef04ad117e01583ce8227044c01443e389160fb40b483e288bb122c16f80710d8e0a4c61f842909c10a762b9822f05b204bc0f8867714d610fc24580710ac2091c17a8160821f043c14e42cd86ba0b3214ec22f05be01c43638279052612ec06142798ae609e2087ca6b045e15cc33b82df091601c43638247021e04bc0d585bf02c230fc13cc27704f21d3a097c29d025d043e21b834d021e0bd20a7c48b029e0fb40b4445b803607ac16c832b060a0c0c198829102d203041c38627031a278222bc4a507b6125a223c2df03ce08bc2b9867714d6122c0388161022a06c42238ce888ab01c408c84850d25114e50a8686889708bc2b981e505b601c4123843f0ac2139c3438727022a066a21fc2db00e210fa224c0710035111e03886c7155609dc149444588e62562220cab3005628f221fc6770ae608bc363850d051e0a4429e843f060a030221fc67704920b24148813101810ab610d82ac887706ac0d7443991a2233433085b6883b0d2c080845688370bc415c441785e219a215bc623056d01860f8806085e71bcc179415b822e0bac0ad441385e6114a196c1eb06590ae60f5860905721a521fcc36106910fbe29e853f01810fb625681e087cf0c1c24a82db04b20cba1f1c68f01810bfe17f858e87ab13742b68520836f16540db803485af0c9416b43bd80ee14ca1c7c3070ca607e21bdc4ad0b250de607f862686e705e40cb428184f20a021b3c5610e510a2614481870182037c0cd4347920e046424081e709b603fc0ca42418522090206ec0dd0129001e003838e8643001c21f431d800e0d1a17fc00714590986003826085eb001c2d242f3800e10e216bc00708750b3600388fa857b001c41d42b9800e106a157c0070f790a8600387428537001c2f04289800e240a136c0070779098e0038c8a84bf001c1444259800e1c2212bc00704d909060038cf0847b001c3394239800e176a0fcc007157907d60038ac083c7001c16641d7800e0f8a0e9c00703c507260038aa28363001c14d41ab800e29b20c3c007030d0636003823c82eb001c12b40c1800e03020b4c007186100a6003802882b3001c617414f800e2a1a0a2c1d5006504e600380bd0ada240a084c571021104ae253805b0b5615742514111800e15bc3a385da82170a5433a4109800e0c1c4a140fd8bfa18fc075cc3b0f7502e6271853b0a6502d608385f6814f16e4331409d800e0d1c0fc80288123129c2b0855b092e14bc0194077800e01da02dc007094e18845168033894e163a017c00714f9006e448801b10e200bc4438033111e15a453d40338066071c4428891005e221c55d8413094e136c23480910aee1a042d4809d0a6a016a04ec891003621c4442802f110e129c01981c709b611a404885770cf2188c4ee801911161b144248abb0b2a277c441840105f2274427e84610579024600c888b0a3a2232030c2f1065d00be446889110fe013c030802f111e027451c8090813b22442ca84a10139018625e842b009e006c43880610942027417a89c2813b220c20e888e80c3224400d88710616013c25e842b111a00cc44289d90982275c017888f00c2020c4418491089e031c4d080a308c2273a048c5350a76222c28e89c100f316cc39e40339122006c438803318e6223a019c891110a223403088890a46220c03c809d012200cc2398886813b157424b849913ba028c06389d108c2268a048c88d1112148c2bb86810b5217741bc820f003621c4448888300f2163c2c985350a7626ec445828509fe26b410f8323048501e644288910942129c443847313a5018644480610fda148c31287a280cf0c1c1934061910a224400d88711112148c030857708d20ae426184a70d290186444887f0cf6197c1f684ed0cc6083c1a581091101006e00d888f00c2223444487a30a4626a40d54061838e221400d888f1122223444487a30a460a1c2c38413009e2aec443405f894e136a02ec52b092d00ce253846909b6136433f888308de220200dc01b0fda0bb4448401b8036223c017c9a71121006e00d8441005e130c019402f910a2244253802f020e1dc40f384db08d200ce441857b0cf6191c019405b8aa62232019c87f0cb22222017c2ff1105006e4428891110210dc00d85fb08d2220c2398887094e13340f087068037221444084370d9a1b44080834d068a115c441888708d20d2c0fd864d139619ec33c86830c0616b401d860f0c9e17cc00d84a1098e26bc264846308ca0dec0d881c907de042c2e685d50c1604ac17d831d04c60ada00dc88503ba0f5443f804f07cd006629d86e8802f001c0908110801b242c1544007800e00341798455001b1bac003806100b6006c006801700320b9c01b80eb0dc22a540a783670c86) (ReplayFast.packedGroup 6 0x76400e802f08560d8403b80a30a2501de27184d507120ca4022c27d0a66095c198402b805613e427d8be480572de427b8b84801b00ac172824b08e200ac0d7801d18a2072414b856305ca0ccc148828f04e60d84123800d0462006c022849d08560e9c05185090a6501160a3849100a203bc2b681c509b900ae10c847105ca00ac3348249008a1244236807709de00740f681df005e0ca4077c4e904fe1ee406083ef07120f64285855d07f101de1728219008a1b1c03b404585ba17e4169402b88e20b9411982e3005601140f881df064a11b40ae82a701de0074017842b00360a4418084e71506032c1d740ef877601de0658502808b0b9401580f115920a3c148821908e20cac0e0827d008a32ec032c42f080a098c05983bc808b0b940158161054e2b241958133058e052410c847101e2042c171846d0c86006a015c2e3051e08cc148821908e21244353805101f60d8408682a702760b3c00e802f00360c6401580cb008a034c09684dc808b3264217840109a215b420283d9088e02740b982e7008a0b8452289fd1496295c50084fd01dd01161ce8b4d16420194548402b80ee00ac2ae82ef01a6028c02285d70a650bbe217856d0c56101428742cf851e08cc148821908e20b9409a8131059e0ecc4ff827d0ab60e0401780c107b20d242ec853285c7269c44882e308560b942fc82ef15060e8a289cbeb17be0e5c5eb4477924224bc4a6847712e90ba6069801a801b0ba400642e7968a2c745448065147503ee17380fb06550576635815c87d30b9c2c285810296157c1f4415d95860572288c1330655140e1728bf2875f30345298643075e100461244ef85ce19a451784910265139e147823301820e242878723060100ae015851083b3076414a8573026e0b3a1ddc57319d103860708330805700ac624867482170a54085802b189103ee15580fb02ad0b4e12487b90651034e06982d28753141435142ef85de0ea41dd83ad14350ea651383af17b10e8e1d483a2832f065c6148bc70a9e30921d1ca2717da0e8c5f1411382260aaa171c2e70cd20b8c246858304761272272c0bf1941137e0e28713017e0c5a1dacbe5170a13ec5fb42ef97da28841da8bd4858715ac17742bb8ae200ca145c84d109e21444be884a84cf040414541a388421cf435787150ab20aec13381a30bd90616479890c82c726bc0b1818485170d2c19a42598ade09642b3426f84ea08c209cc0bb027109b629a84a70bd509662af826c82431bcc09042218c02096207dc2c301f5015e02b822080a7014c145400384de000a26dc11708a513561a4855d0a21111e6078c1f073a2952136c565088e1332058c56f0161053e1ab8355112502c6136814e815f02c405744c988ea11ec49d404d8436013415844c78d0a180c34085a9050e18c42aa435d8de60d720d5c11303560ac2261c9b50b2500be17581c9005d065e2a5854c81e707ac55a80f3032d13064698519119912ee2b7858f05420cc42a28291071d114e17881e50e2d078e0e9845282db02a40b6402f83c6008c01744a583e2014417380710265128e471851911c904ce0af80f10265127617581f100a2171c0e08ac888e3086c08d83328307127428e8182835311c40d4885a88e311e4238449d8f2614643c74459893a1164412449d88f22812238c47310b11196239878688b311e44fc442783e223d21afc427085207e408884ad0ce205a217fc403080a1bd2044c47f0cee15bc17f84ad02d2151c338827f06be143c2b080890c89111622c8519088a25c222cc95f08e625ca078c16101e2057a1afc50f11fa14340448a8c80970d7c025845888bb146446b41a988de2182077c0ef03510f4e1e883d3070a0da222dc9e71269114e1758071022e2ada226c1c50655104e50b81bd06ea0aaa1aec1230825048609186cf05560d7c1ae81c8802f048410d8219002d048615482b10242072200bc01703920aaa1c3c3870969112e242837084d30014134411985e204620acc1590689111e2538a170b25046608c81e5032b066c3c6819481a7034c2e48a33075a28fa1d4caa914420ea45ee44418a4e14a44bf443f84da143221cc147029a0caa1fbc0ad05250f8e037824a86f7074c0cd436787c612ac17f430f8656136c0ba84e0860b02ac05f843085eb0fdc62e8430859b11e447c413185b60c1409882c8853b228423988a2850b072c54f42798ae20c3c1bd426984d200fc1e94259890a0d14166837084a700440494205810e1f120b6c1db02da05520bec4811975056621b898701e612720a7c1590acd04963c887d9010e24a2020c35f07a6010422c4113824a044a087c43708a5023e0be8205029e05ec04784390a4e15d412982df045e15cc0978677021e204414a82ad04da1102102c205011e10e42938253853a006a102c14f02f6023c21c85230a4e081408788f6840b10e42918527011e053c0bd822f0ae619dc16f812f021e1944478848106ce2afc228811d04da28f419c8ab2829f053c21c8523011e1dec21c85270cee116a0a7c14f011e10e4291877f021f043c4e3845c829f023c0a784390a4e006a0a7c677088e271c0a7417d8872031e291851911a5026636284110929023e21c85190a46234c21c85270036023c2b98677045e29ac16f8071025e1b1c1238279035605f461f8293015203a406384850132)) (q (ReplayFast.packedGroup 6 0x4024811701f503e602484a700b604ac0f0855d099a03e41ba8666811b157404684cc822f15bc29d84e30a1a14ec2b7801904ba164207dc2eb01f5042e14e846f08f222ba07dc0e7139103d625185230a3a2382073c5b709810386104859081770d2c0d640b786ea02342b68aba814b288c0ac404d84460132051c4a9018101261758020805f00bc0248198806f11dc01b8c06808b004c0224077954a171a032c4eb012600fc032402f853206643358093015205e2010c021005e045c0f38194804300bc010807680cb02ac1b14021802a0094010802700ca00bc085814904aa02ac05d80bf0126028c25c809c8147045c0cc4065805e019403bc6c3002d019603b80270372019420780a3070a30f412483c70b09028e20782c302c9019603b800100ca01c41c280fa80cb00bc08b801500ee000433583390d9e006c05280a301f6024c0cd815100ca265a052c021081e14fc24880f903a6056a051c0ab015a152203bc02f014a01dc03880a280ef10ac03b80b6814b00bc1c9815f01ea03840388485014a0da4010802f0726045c0af800101ce03e433540a58ac615941e68349080a005c052843081c30004017841f022e0e4c07a80e106c20f0410580f901ce043601f822681cf03ec0ab85f1045a14f40e940e18ac615941a480e10702005a070c6cf01c1028e000802f079e0f4407d8aa7080a050421880a3049602940738507002e0cf4153819a81f70a042a483f706c503d601783930abe160401781170102005c19d840b01ea02dc530842d0c9601bc0b040f5805e0e4c040801706761b3c00a840b092201c407a833b0816152418283cc81eb01c42f883cd045a196c0f140e1885603ec07040b78792014400d40a38a1e0504124405181460e940288c09073e3012051c0a309250136026801a81470e6c60383a1180501461d58399183100de09a8147128d00be468802f006e014424480a3041e237407a8c3681470144038802f01460aa2032c4c911b900be01b817300ca057c000805100e20f4c21480b7043223040ae8369005e0f3c03f81b90dcd02de038868b016e091a028c03702e601940af801b06c204b410c88c102260aac086815d005e3124052838b00a213840a183a68227159414c811280cb047c0324173806e1234245801b090211a4096820f11ba053c279415f84361312051c297008b092c1378246806f00dc504815e806f057c01b88d111220b0c02280a30cca17a445689a5116d057e0af88dc82bb0094010815c82bf00dc46888ad11b6227c464852312f905761ee831d130d051e1a98357124d04d61aa8357122104b615482b1023604342b288c10227261c04083dd005d00de08f82ab0532159424182191182180401b81aa81f708d42f840f591a2117446e40b784ea0a4a051c14f09d9019605b82aa80a315b421780bf04aa0192022c8d70a36234201bc02507ba261a000c037026a000407a801d006e0004172847106d600bc028855f18a20aac05180270089028e1b580510ade10e4195832903be0a3c2eb80c1022615040a44051804e0a84003827d00a101162c4827d008a07e2028c541008b0f640a4403785ca0114000848b0572014407d841300e207c40af82c70cd20a3c0e080a3084e0a9c238809701e2281c01b831902e6008433b83690a060b9c387872508de1cda07dc045000203d624584a4808b0b940228c6b021a0afc10c82dd006e11c407a80fb005219dc28186b90e421cfc235873281f703d402282bf05ca000403880fb0ba6011400082bf01ea03ec132802105ca0ca41b5830301820e0c1ec8149080a318207dca6b004201c414782910466175c0988113018205241c1840507a103d6172804518d6051c198804505ca31ac09d82bf04f608cc164813107660572022c00100e2136c0228001003a0b94155856508e200bc012807101f6077c06b812c808b11c400e802f09d2009c000807105ca03d41b5817706520cc4272814705ea01141a0833b079505de1b58071051e175c0bb851103be03041c183d918c207d40a44177804a009c21c84df013a230207ac471003a00bc013800100e20b941b58177051e09cc0cb851103be0304238801d005e0004172807107b2052429e80f4832f0b94238801d005e31442b2843909be104c20a88c082ef0b9412541738432000421d825f08bd0576209812d825a23020a4c4e90a6504b6499849882270fcc19d83d908620f22085c3dd118103d61548247052e08c2070c36105d1013632185050b420ea2000c0e105ca013400082b1047603be0f2833081c3045c00040a3835e0c5a03bc35d06c1013600081e5022e03ea000c03700010036026808106760724089400185ca003403b81af056200740a183e902960004198830f13e5000600682e500ee0ac415485630abe052c1f481af0286038400e829701ea0004051833b07b20f74003842f0036042c334846d01dd042e11b85f08003003465582e500ee0ac4154814b07d206bc0a182970532159400e8331130e05dc00d8361046e09cc18780fd096610ac000846d17e6042c23b83ad097e14a44c1410b96e6301c54d825b175103be4b684930a4a14a44c04077801a32ac00d823b05ca19a41f4846d092201dc0658a9d08560d846128c0d07ca0e5c60e85d9032e1d5a03bc23b05ca19a41f4846d092201bc10c82350086) (ReplayFast.packedGroup 6 0x15e2005c045006e06b41aa801b186e0d3c1ac835b0696000404b8077084a040403c800b01c2015c0e5805909c614ec078833500b503c642e81a902950166436814b08e6218a02bc85b10d20cd407e400b820208444f5867b0d021a142f385dd0c06057c07081cb020601d463280570a0213fc02c83fb0b3a002c314863d04e200f41be40e18eda0cd43b7407980f2217a03bc0010fce1f943b081cb00ee052a04bc7e110a61094080833510a901e6080833510cd01de23987e2806f000403b8079012e148c40e85230f06031c4878931006e246a063c6511229025e04b80c7084a04040d6834b0301031e03c80c6812f01e40008097035a0d2c07040978002204c0d68357012e006a03cc077000201e4293801b0a46011406e847f01e2236c044868d006e18fc27082f911be087c0e3831e81e3148c437803710c9037629180dd01e2253c29d856f006624f2078c8ed0f2a14ec37485fd09421e1c1b6846f047d03764138359078a20ba03cc1ad00020d2c1ac811b00f215e203bc57500ee248c00080dd035a0d2c070842502020602070c81709020dc206ec57500ee248c063c1ad029e006c04b84251126041c3b940978002204c40a848b08de276a03bc0c700ed025623f837112d501de000809500ee006c3fd84250202025c05d8a36812f06b41ac88a6812b00042bc81d106960d641aa801b00f3011403c8625084a040451b87a680f31a042d48079012a04bc23f864506e2157441884c70f35025641488270f32208c2d3826d0aa901e640285ff100501de1aa81ac80df11f40a94045812a0114037853b092901be04a8045003a15bc178804900de0abc07e4045808a01dc04a80970162125429a808f1186233444c80790aed025e03b8045012e02c646184731161026600d847d1461025e2ba807705e2000406e85e51246060c06580970bf627144ca8107090a081203bc095008a15d40ad846902de01dc16c822f060e1b1404c898d038629cc23680a5096901de04a816f02b611a400e80770036149c0ad809508d205bc00e8077003611f402280e1016101de178856f00e21a2c16b813300ee14e2070c62501c102c604a816f0ade0bc400e804502b611a4000812508f211f4239801b00e21a2c53982d7045203c40b0829f10420474058416f800205bc04785230a32025c3ed8841125605743c9416f82de05cc0ad84730c4a1ea20b9c15b02de000423987f282df0114092804502c9038623480e10aa1059631287ac82bf22e419a88a282b7025400080dd0a46055400c85fd09420db411f88b282ab146429185e513f61f6a095c12b08961fd2092c0010fed02560aa82f100de0254092899482ab05540ad8473116d0576109899282b70114464415581ba148c53f8001108d054e1aa85ca829710d435741478a4629fa0a1c839105225f440f412b82561fc2022c04505b2023c4e440eb8c4a1eaa022c04505e201bc0be8613080603ac217404581ba15d4022814301d6110400d40eb83e20bc4038848b0a2100be2fe863f005e03aa022c2f1008a032a093c071024d04be2bc86f1103e0d2c1aa8833025e0dc20a1c2f10e8e1a34185838f01820f8a097c47f0035011600081f100e2122c022406f80de0a44125412781c610ba022c42701e2011409340c185220a3c00e80c0813b15bc04e412d88f2266a06fc0df0cb603ec0088aae82571fbc4be881906b21bc205ac779114a22c423780b48147182422b80a282471e3c4ce8944823f189408f412186b21fc208fc7d30f7e25f43e4411b86aa006a089c03f0325044616f89c8821b094c07940fb83d6055207cc14b021903ce0f580f306e503862128101068a1f3a06ec2f1139102e605c847d101502e64158475101902de0548912815f034c1e6801a813b138c04e8566809b0f3c026409d80320c6c05c4091880a100c2ca408d918e1b9445540658a861504060405b8ade1ba42c8850b038a0e1a024c3090ce100de21b809104b100be310835f094e2aec0f9811080431f340438916802f017c046805a8013129c55d815309b100060048001002e008402482950ae608bc4ff82cb038202bc1898283055a04bc21f402180420a5400b8009025a31ac01782190ba2098405c402f852a0024117809d13fd00860048001022d005e000800905aa045c024400d8746006a004c2eb01f60034010800911b9003600b800d01f60bb405b4017806e0bac00b827b0041005e01b82eb002e051a006c03705d60b044f181230d9e048417980490432086c155800d080e0d94017855f03ba12bc07089ef0a8600dc17589e30436048c37982c100ca0dea04ec137048d00de17580370042002401b80fb11b900de17681130236050c01b809d023e03ec05b40378286044c08f80fb006e03e405bc8d5116a227446788d9118e252445540378286044c08f80fb000200dc253812b016e12642ae80dc82b3122c1b341498816163a089c2eb034e0bac0a182b10556086c089403786c2006c2368491085600da06ec4a701ba0f520a3c2eb034e050e07d88be81bb134c2614097808e03746558095012e091405580130461038629680e0828312c455641358816020a096c571061a08ac16540fb81f6023c17589c8813b15c414a8279094e0aec310809101060c8429882190419005e253862102de005c0138015013903e624580f881f7))) (q (q (ReplayFast.packedGroup 6 0x2e464785b10b76022c2cc80c1166229bc206807b0481030664785af0c6a0794178833703762ce205ac21708a5022e17881e5166900b6059806301020794178817b02ae00b406680c501a202d45a78a7500f6063c1208b0d081a10445a48b59066e022c37b8636811706ec5ab402d83ca0bc40318157016602040bd8291191e16bc2d886350b76031c016808b00fa063c120818d0182103459980c30b322cd2061ca71066e06ec53b408b805a323c2d885bb0b5e02040f2817b0116032c06781670185033e586859914cd032e0f282f11665022e178806303ca055c08a8291012500b664785b50b3e0bc40bd8319039e1c0c0ce8ad3191e16d42cf817b06321c0c06385b10b7616bc31a81e505e2018c0ab80b301020a4403e818f048206342068ae9005a299452f83370376298a016c02d01160f8457540c785e20c9a061cadb0b32296a060cb5514f200b429b8b588167079405940b9819a034459a40b5819a034456d408183ca0204204824101670bc422640b1826e044a054c0b3086100a601481b1151502960478c36813b0804000821c812f084c00087e8812b02ac05483108113134c06b84988047104428a40118046004410e4085908a145c421406b80e208bc3638131052201aa03cc01b141e1494475406b89c601aa03bc22f13fd01d6166818480d715cc11783ef0a1900f6000802f007a149c035841b0916006a035c03d0a4600bc08c8937007a148c017867702aa01d417881e5064e0dac03581f880eb051c423406b89c612ec2c5858d00d501ce14d814880d710342854059881a103c2ca4057895e1514374403d80ae00bc01e80590c4a0464234806b0aa1015e0178059007a11a40358057005e11a422c806b83d61a5462d805f095612b4060832d01be03ca02dc2f101dd01662be867b00b2016c3ae87a480b7016401781190afa19ec1a1875d0f4d016601781190fde15f433d83430fe1015e01784550171012e34185f30d0216a433d860f00e6068a01ec02f023200f401781eb0096105c148828f01f6015c02080bd037e12da02bc0fb0c1205b4051816906f1012e0178609082e0a4407d804b093e0bc4135404b837e04e2020c0fb021a05e201ec11f028500c610987aa805f000401e802f0016083c2ba80310a46149c49687830036272c0638469121e012c10e820304020274498403d805e00c4291881c805f00bc01e800b041e30dc29385230aea272c00d82a30c3a1704278834b144a112c4a8847312cd00f6005802f041e00f461b85270036148c4e580dd08d20a8c30e85c109e20d2c1b8896d011218b201ecc370a4e006c2918cb10f260a8c476861d0d2217044ab8094805f00bc18c8031007a00c4291800b151e203c06e8847011211fc31f804103fe0872017c0310a46002c1078059005e015c42b80f5054618fc02d868c80af148c473402f80b200c4293852300d6006c017805680b7185c10f82f9056d015e005820f139611a4222853b09c618fc02d81ff00ae042a017c0310a4e01ac00d85190a4600bc469406b8062148c46d40598062011629187fc806f17d41f840318bc6002e018800b113100c6000800b0062016403a803712ca1e2c0e5847303f61a0c2f986af12d100de01b807500160164018806b0ca2011403b80b10bf615ec0808683068a17cc242801b0a520a144b84077801600c402c803700ea01ac32880450af2109434181010be60d14234848500360a14461404588b624fc2bd81cb0d0617cc3578122806f01d4022800b006220d44c7803708e61a0c2f986af107901d600588b08063002c01888d1117619dc2ba84a70032032c24580c307da136403281690b2a09fc13b89e88063002c45d8075084a04041a6800b006101d600587f880d7002c3bc4059808a002c43d40578442029201bc82d03f620d2018c0b50ff1002e0008031006e002c04787ef112a06b41338424806f0004018800b011e1dcc3f78425020e224a018c001006e015c005808f035a0d641aa834f0036016404781ad069610940808a37066a30dc108821500d6040c45c86dd0dbe0ec416f8071083226242d880cf006101ae212810100f1016600d800b011e30dc1088215011e109436a86d90eea040c20c82df00e216c4035898880af002c01b808f00ae023c3b181ad06960d5400d85790fea19ec341843706e20cd42f385f30c8a11a408081630fed015e09081ac806f0114005808f0fd6029c43a808f035a10941a5810100b1002e01b80010aea002c02b85230a4e24b448f881d0f06006c4ce890f126218fc11482211235015e005803700021fbc2128101035a0d2c02b8773133a224c19a889480af04043c08919020e0cd4486400b808a00dc000800b0a461464293801b007a01d403b80570fb61f7c31f822904421f4202bc52313f6015c2324077808a148c01e807500ee23b445440778f0a0c544f840758a46231202bc9fb08d209a40ae403d8a462a3c41b876b1012072c423882f08e600f40c884a105f214e2005c045006e00040d68c3706960d6c1ac8355069e006c00585790cf2188c02a8057084a0844080807702be01d43ba8079866a1dda03ac5790d0a180c34185f30d0216a433d86190bce1aa41d881cb00ea31942ce859b0b2e0bf417d8615190e05ac09f80850b460f942e2873d07fa132a03bc87500b30cd443c40578256) (ReplayFast.packedGroup 6 0xc940078b6307ea08f4031801500da08c40098093152e1eca00ac247027a0ad2007c01f00020054119828d150a003c192828f052200440d388d500a6069c0088be3005615040eb806501ca2fd40ed8af108c2008200fc1a70022233c0d3801111aa145c46c40118076004425884af003e0904178836b03f20ca200fc02700160004007c01f001e0872013c0110007000c02d401180220dac013866f03f208e42ca855d02820192013c3db03aa05fa008c6c5007a002400080110016083c0878026802301642ca800b041e0024362803d0002006400a81b505e20044227802680230004008801502e2035c05b832f047602bc37f8037065e08ec24283d080b3002c000830b00b22492013c45b004d0166008817080a701641b74051811e0442027c04f001900ee45e88c10076269c45d88bf0a4603aa01dc0010fe9009e4e587f8804b00ec0228025004e005c3db4027804e00ee02287a4806700ec451802511d2006c29380328077009400d812d1126009e013852700dd009e00d8025804a00ec028803d10e600f4013887480a300f443b8025804a00ee022803b007a1ec408b87b4807700bc0e8834b14850096012803b008a0f7a01dc523008a00ec01387c6807701143d440278cb211bc1284025808a00940d683590f4d009600087ef00ea15f433d86830be61a1430186470c320e5415282a30076084444980250da60414013844300e20d440298990808b0034022805103f615e4291896280a30004022867b0c32014429189f5108d014600080450c4a2002022c575008a084c31285231396289400680450426272c2398625011e149c00d802f0a46119c4a8404580020114000805d0fd60034028857d0d0216a400087fd185a10843f74051801a000402884730eca0004006847d0036116405d8a4280bb00340008051007a023c312805d13d615f423e801b00ce0b6c34b806b0ed10176000803d092a14d4006808f0c4a1ff434085a90e7a1fba028c17b00a2083c005405780022002028c17b014a00ba026c51b0035010629188d4806b023c2bc403388f6172a016c51f077d008e14d87bb00450036461800d118a00043fb852302c9009646288a30a46029c44b400d801a231a00bc3550a4e06b2006c9a71191002600484a7003100260048abb00be122c2b684a7001a0094016400d894e00340048abb00be005c2c9855d092e122c350819a802f00b42538621001a002455d801705060a22016c009094e165402080330aba13340de8035094e2842014c51f003500860108788802f129c1ff84050289003600b800d00122aec253805f091615b4012c52b0105005e253800d006616542ae84cd037a0dd2006c009094e00342ae849715760ffc02084a70a5628ac25b400d894e00cc02e843d0012129c2c980f700be0104310800d012a053408a813b00510036253803300122aec20284b6801318842538009001a07a40c584cd09361574016807300a10036253800901ee010400684c3002e1574044400d939a0aec25382790c42079c09a84628013188425380090b2616542ae84cd036607bc032400983de1884253802504ae0a0c15e8589081e13640ac800902a20032012c057017e00cc2ae84cd094e125c1f9834d03ce035c0128151024e1362012c02500c2135c308804c80c31364245801b18a6034a02bc4a7036e01060f884a70032129c02080ab1576038c02b86c505e20d8a020c05700820e3c03040579576010425380e9096d010625386c5017e02b405e805715760ffc04884050082020a02bc057017a02fc25386c503d6020c1ff840b09b21654191832502a20d8a031c0630f4101a61828431017a0bfc0484063812e21aa020c6f5008215740514027839a06942674015804e005410e401d8bca0072028c187005b129c01982830b2500ae4d9812907690076042883e8007000c14882f1072a00ac031801d005a014401f8a1306c100b607c8062803b000c1ca8237051e0a4417881e5081a0c9c0e2802d0039018e001839500d21034356806280d30bc41488003072a0e8c015c403005609ac219400383ca0bc41488003065600ae0ba86090151000e015800303ca0bc42248a028057000c0f282f10056112450e86c100c500b606c8068803b093c12089d500fa00740588076805700b400182f102f60a4418c833700f600ac1bf80810c7218ec2cf8c75011603540d08449143100ae1b6809b046e08ec0158b631706036c5fb409b945213dc5134081838a0a44178802d00f60cdc001817b06320dfc31c863b0b3e31d4040808b01aa067c22480b513ed022e5108bef046e08ec5be899f16c10206159808101aa28845f7823707722df2040c2b3013e067c112844913ee0b14505407b83ca0c9c0c6807b00d1018e0f282f1081a1134120402d800602041788449143d000e04081e505e205ec148828f0632018c059802d0172323c2da859f0116073c0d0819d01362c645e6807d05a206342068be917b6000c05a82c516f5026e17881e5016602e464785b50b3e0c640bd808b0136073c050819d034216bc3028c83005a0f5c25e806305e202d41598067097210345e58b17058a0b1c07f820916f20e445ca408b85e207940408b3305e2079405980b9191e16c42dd817b0116166406080c30822090403d8a6e818707941788b3a818305ec17881e50166)) (q (ReplayFast.packedGroup 5 0xe00580050212000a002c019004600540068421004200040038005008e004c4d84007802200cc00c8023002a0034210800b133210ac178807106d602dc00383e7085601a42e38485001d005e1ac8017003e0d2c08d848508a100ce01080870045006e211801a80630ddc00d40098012233a009c009002500be004887c805b00243ff402580122372011c0091139008600487b28033002446c4017801222aa008c0090ef9002e3768009802e004400480510016214200bc025002a0094011802f002e19840048099006a1a042e1801b003210dc1db834b004224744b8896f005a254a010c0350d0216a4047801100120082017c0091176119c011401980020062008c011004b00244684023801200ca00fc437007500260048045003e18cc00a88da803f0024022801500ad00263da801f00121eaa00fc001004a023c01a867b0cbe18643da80230f2e00ec21b84ed083a0a92001c11905e20c9c001836b001e0c2c18480650de9005e000802f003e006c00b85270af219ec01187ef0eba1efa017c01f004a0d1c017401f806200dc00d8099009e007c1c688cc806f0054468403380462342018c03d00222342013c661022d00761ab801a80170acc017887b0016083c2ba82b30062008c000803309ea00bc01380370a3a007449187d50546272c043861f08d2177c01d8009068a25c40808188806f002c1078001056600bc2bc8c9f0cf61e7440d87fd0c1a0a1c0764033856600bc46882b3022e0acc01788ca80630acc01788d08057145c0204027805e060c64f87668047014400a80330022008c2bd8681001a22642d488cd003e26fc08b80e6804700540854021913223344df801f8f5e2334143887a8033023c00f80190fe9007e64f87f4803300c445d400f801e0056004803a801f0054007857100662292007c571002a00cc008800f0ade000400c857b0d0216a400f85e5001a201c40d89bf050e1e7200fc00d002a15c4019899d0032003c2bd889900420a2c33c862300aa007a010c56f01cd007e21086810b52012c61687ae803300542b88033119900560068015003215a42b788d5113a23644a488ce803315a445540158ad2003c49c80150ad2258422185690ade235432485c107d6256a00ac91706b2256a007c569011a15c4019845a800f003c0f6856f0a761644191807f0032138c0248023000d003e178800e8027233c10987fe801f00440d388d500020c6400f800f1762004c00a8249007e010c542821d013a03240fb8b990d12093200ac20f03fe081c39386890f3e1f5c01c87dc80272ec4125824316c600fc1038a85067e2e62007c01f034e00440008291051e) (q (ReplayFast.packedGroup 2 0xa4484400b809a2722000c001001d00160078001000e000c008800f12f60034005894b000a2612008c011001d0006247800080231234000400f8b0a0002005c4870001002617b8000800f069c0004005803a01e2001c66d000300940018023001200bc00c8015001a10840108001005a005c0fe80270055) (ReplayFast.packedGroup 1 0x12001c00080050006002c4ae4003802200040028031001a000c0078013002a006c4e183c317c50056005897e8027))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18595 : (runProg 6 (evenMask 217) (s18595,get4 s18595 0) p18595).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6211 := (m.poolC false [10, 36] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h107 h116 h117 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u120 := (R u126 (R u118 (R u117 Z2800 117) 118) 126)
  have u114 := (R u126 (R u118 (R u117 Z2803 117) 118) 126)
  have u102 := (R u126 (R u118 (R u117 Z2806 117) 118) 126)
  have u86 := (R u126 (R u118 (R u117 Z2807 117) 118) 126)
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s18595 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5339 u29 29) u63 63) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z6777 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2010 71),Z7798,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3506⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5522 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1174 71),(R Z6994 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u76 Z2281 76),Z3862⟩,⟨⟨Z440,(R Z5696 u114 114),Z440,Z440⟩,⟨(R (R Z1579 u29 29) u63 63),Z7277,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,(R (R Z2637 u49 49) u59 59),(R Z4490 u114 114)⟩,⟨⟨Z657,(R (R Z5862 u63 63) u114 114),Z657,Z657⟩,⟨Z1791,(R Z7594 u28 28),Z1791,Z1791⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5373 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z938 u20 20),(R Z6843 u28 28),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2044,Z7833,Z2044,Z2044⟩,Z3570⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1288,Z7062,Z1288,Z1288⟩,Z2401,(R (R (R Z4198 u29 29) u86 86) u93 93)⟩,⟨⟨Z483,(R Z5736 u102 102),Z483,Z483⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7381 u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2674,Z4584⟩,⟨⟨(R u7 Z713 7),(R u61 Z6215 61),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1824,Z7674,Z1824,Z1824⟩,Z3325,(R Z5220 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5409 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),Z6865,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z2136,Z3661⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1374,Z7155,Z1374,Z1374⟩,Z2461,(R Z4310 u63 63)⟩,⟨⟨(R u76 Z580 76),(R Z5771 u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1698 65),Z7464,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2865 117),(R Z4674 u114 114)⟩,⟨⟨(R u71 Z748 71),(R u61 (R Z6547 u28 28) 61),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1845,Z7719,Z1845,Z1845⟩,Z3382,(R (R Z5268 u86 86) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5474 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z6911,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2207,Z3778⟩,⟨⟨(R u71 Z366 71),(R Z5638 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1429 84),Z7221,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2506 u110 110) u128 128),(R (R Z4394 u29 29) u93 93)⟩,⟨⟨(R u76 Z598 76),(R (R Z5814 u107 107) u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1759 u102 102) u114 114),(R Z7526 u28 28),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,(R u121 Z2961 121),Z4937⟩,⟨⟨(R u76 Z791 76),Z6725,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1928,(R Z7751 u28 28),Z1928,Z1928⟩,Z3445,Z5314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5349 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z6791 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),(R Z7810 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3522⟩,⟨⟨Z268,(R (R (R Z5526 u29 29) u93 93) u114 114),Z268,Z268⟩,⟨(R Z1203 u20 20),(R Z7014 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2285,Z3868⟩,⟨⟨(R Z461 u12 12),(R (R Z5706 u63 63) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1588,Z7300,Z1588,Z1588⟩,Z2658,(R Z4510 u63 63)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R u61 (R Z5991 u28 28) 61),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1803,Z7602,Z1803,Z1803⟩,Z3255,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5381 u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z947 84),(R Z6847 u28 28),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z2074,(R Z7851 u116 116),Z2074,Z2074⟩,Z3611⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5548 u29 29) u93 93) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7112,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,Z2431,Z4254⟩,⟨⟨Z512,(R (R (R Z5742 u63 63) u102 102) u114 114),Z512,Z512⟩,⟨(R (R Z1654 u94 94) u128 128),Z7405,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2683,(R Z4596 u107 107)⟩,⟨⟨(R u7 Z720 7),(R u61 Z6323 61),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,Z7678,Z1828,Z1828⟩,Z3335,(R (R (R (R Z5226 u29 29) u86 86) u93 93) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5419 u29 29) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6871,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3712⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1388,Z7160,Z1388,Z1388⟩,(R (R Z2477 u46 46) u64 64),Z4362⟩,⟨⟨(R u76 Z586 76),(R Z5780 u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1706,Z7469,Z1706,Z1706⟩,(R Z2876 u120 120),(R Z4686 u114 114)⟩,⟨⟨Z768,(R (R u61 (R Z6563 u28 28) 61) u116 116),Z768,Z768⟩,⟨(R Z1865 u116 116),Z7729,(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z3388,(R (R Z5276 u63 63) u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5489,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),(R Z6922 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2242,Z3784⟩,⟨⟨(R u71 Z370 71),(R Z5656 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1433,(R Z7251 u28 28),Z1433,Z1433⟩,(R u121 (R u117 Z2550 117) 121),(R (R (R Z4412 u29 29) u93 93) u120 120)⟩,⟨⟨(R (R Z623 u29 29) u45 45),(R (R (R Z5825 u45 45) u114 114) u120 120),(R (R Z623 u29 29) u45 45),(R (R Z623 u29 29) u45 45)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7546,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u121 Z3045 121),Z4947⟩,⟨⟨Z799,Z6740,Z799,Z799⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7758 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3456,Z5325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5361,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z873,Z6812,Z873,Z873⟩,⟨(R u71 Z2023 71),Z7818,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3546⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5531 u29 29) u63 63) u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1225 84),(R Z7020 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2289 u107 107),Z3927⟩,⟨⟨Z472,(R Z5715 u102 102),Z472,Z472⟩,⟨(R Z1600 u93 93),Z7326,(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2663 u116 116),(R Z4554 u107 107)⟩,⟨⟨Z689,(R (R u61 Z6023 61) u116 116),Z689,Z689⟩,⟨(R Z1816 u107 107),Z7627,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z3259 u125 125) u128 128),(R (R Z5046 u63 63) u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5394 u45 45) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z6854 u116 116),Z969,Z969⟩,(R (R Z2080 u102 102) u120 120),Z3619⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5553 u29 29) u93 93) u107 107) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1340 u94 94) u122 122),(R (R Z7135 u28 28) u116 116),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2443,Z4274⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5751 u63 63) u102 102) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z7446 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u117 Z2761 117),(R Z4614 u107 107)⟩,⟨⟨Z728,(R u61 Z6383 61),Z728,Z728⟩,⟨Z1832,(R (R Z7695 u28 28) u116 116),Z1832,Z1832⟩,Z3352,(R (R (R Z5230 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5425 u29 29) u93 93) u114 114),Z88,Z88⟩,⟨(R (R Z1047 u29 29) u53 53),(R Z6876 u116 116),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,(R (R Z2183 u110 110) u122 122),Z3722⟩,⟨⟨(R u7 Z341 7),(R (R (R (R Z5576 u29 29) u63 63) u93 93) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1392,(R Z7170 u116 116),Z1392,Z1392⟩,Z2485,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5793 u45 45) u107 107) u120 120),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1720,Z7476,Z1720,Z1720⟩,Z2897,(R Z4698 u120 120)⟩,⟨⟨(R Z780 u12 12),(R (R u61 Z6647 61) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1869 u116 116),(R (R Z7739 u28 28) u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,Z3415,(R (R (R Z5289 u45 45) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z5509 u29 29) u93 93),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u7 Z1149 7),Z6939,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2247,Z3828⟩,⟨⟨(R u65 Z415 65),(R Z5669 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z7255 u28 28) u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z4420 u29 29) u63 63) u93 93)⟩,⟨⟨(R Z646 u93 93),(R (R Z5840 u114 114) u120 120),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1768,(R Z7555 u116 116),Z1768,Z1768⟩,(R u121 Z3057 121),(R (R Z4967 u29 29) u93 93)⟩,⟨⟨(R u76 Z803 76),Z6744,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1986 7),(R Z7763 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3471,(R (R Z5330 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5366 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z6839 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z2036,(R Z7825 u116 116),Z2036,Z2036⟩,Z3564⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z5536 u29 29) u93 93) u102 102) u114 114),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1271 121),Z7026,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2344 u110 110) u125 125),Z4082⟩,⟨⟨(R u76 Z479 76),(R (R Z5725 u45 45) u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1606,(R Z7356 u28 28),Z1606,Z1606⟩,Z2668,(R Z4566 u114 114)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R u61 Z6083 61),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1820,(R (R Z7650 u28 28) u116 116),Z1820,Z1820⟩,Z3318,(R Z5198 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5402 u63 63),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1007 84),Z6859,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2117 121),Z3647⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5559 u29 29) u45 45) u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z7150 u116 116),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,(R Z2452 u107 107),Z4294⟩,⟨⟨(R u76 Z575 76),(R Z5759 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1689 65),(R (R Z7451 u28 28) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2850 u63 63),(R Z4642 u45 45)⟩,⟨⟨(R u71 Z740 71),(R u61 Z6471 61),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1836,Z7714,Z1836,Z1836⟩,Z3372,(R (R (R Z5262 u86 86) u102 102) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5464 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,Z6895,Z1079,Z1079⟩,(R (R Z2188 u110 110) u122 122),Z3762⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5584 u29 29) u93 93) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1425 84),Z7196,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R (R Z2501 u110 110) u128 128),(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u76 Z594 76),(R (R (R Z5804 u107 107) u114 114) u120 120),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1729,Z7482,Z1729,Z1729⟩,(R (R Z2904 u54 54) u64 64),(R Z4722 u120 120)⟩,⟨⟨(R u76 Z785 76),(R u61 Z6679 61),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u117 Z1909 117),(R (R Z7746 u28 28) u116 116),(R u117 Z1909 117),(R u117 Z1909 117)⟩,Z3427,(R (R (R Z5302 u63 63) u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),Z6945,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2254,Z3858⟩,⟨⟨(R u65 Z424 65),(R Z5678 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z7273,Z1553,Z1553⟩,Z2620,Z4462⟩,⟨⟨(R Z651 u93 93),(R Z5855 u114 114),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1779,(R Z7590 u28 28),Z1779,Z1779⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R (R Z4973 u29 29) u93 93) u114 114)⟩,⟨⟨(R u1 Z814 1),Z6757,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1995 7),Z7770,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3500,(R (R (R Z5334 u29 29) u93 93) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5342,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z6783 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2012 71),Z7799,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3517⟩,⟨⟨Z247,(R (R (R Z5523 u29 29) u93 93) u107 107),Z247,Z247⟩,⟨(R u71 Z1175 71),(R Z6995 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2282,Z3863⟩,⟨⟨Z446,(R Z5699 u120 120),Z446,Z446⟩,⟨Z1584,Z7278,Z1584,Z1584⟩,Z2651,Z4494⟩,⟨⟨Z663,(R Z5866 u120 120),Z663,Z663⟩,⟨Z1792,(R (R Z7595 u28 28) u116 116),Z1792,Z1792⟩,(R (R Z3120 u122 122) u128 128),(R (R Z5009 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5374 u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),(R Z6844 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2047,(R Z7838 u116 116),Z2047,Z2047⟩,Z3572⟩,⟨⟨(R u7 Z317 7),(R (R Z5544 u29 29) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),Z7076,(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2406,(R (R Z4218 u86 86) u107 107)⟩,⟨⟨Z485,(R (R Z5738 u102 102) u114 114),Z485,Z485⟩,⟨Z1638,Z7383,Z1638,Z1638⟩,Z2677,(R Z4586 u63 63)⟩,⟨⟨(R u7 Z714 7),(R (R u61 Z6227 61) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1825,Z7675,Z1825,Z1825⟩,Z3326,(R (R (R Z5223 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5410,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6866,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3672⟩,⟨⟨Z334,(R (R (R Z5566 u29 29) u93 93) u114 114),Z334,Z334⟩,⟨Z1379,(R Z7156 u116 116),Z1379,Z1379⟩,Z2463,(R (R Z4314 u29 29) u93 93)⟩,⟨⟨(R u76 Z583 76),Z5772,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1700 65),Z7465,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2866 117),(R Z4676 u114 114)⟩,⟨⟨(R u71 Z749 71),(R u61 (R Z6551 u28 28) 61),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1849,(R Z7721 u116 116),Z1849,Z1849⟩,Z3384,(R Z5270 u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5476 u107 107),Z141,Z141⟩,⟨(R u7 Z1135 7),(R Z6915 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2210 u41 41) u59 59),Z3780⟩,⟨⟨(R u71 Z367 71),(R (R Z5640 u114 114) u120 120),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u76 Z1430 76),Z7232,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u121 (R u117 Z2544 117) 121),(R (R (R Z4398 u29 29) u93 93) u114 114)⟩,⟨⟨Z599,(R (R (R Z5815 u63 63) u107 107) u120 120),Z599,Z599⟩,⟨(R Z1760 u102 102),(R (R Z7529 u28 28) u116 116),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2962 121),(R (R Z4938 u29 29) u93 93)⟩,⟨⟨(R u76 Z795 76),Z6731,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1931,(R (R Z7752 u28 28) u116 116),Z1931,Z1931⟩,Z3446,(R Z5318 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5354 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z6808 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z7812,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3524⟩,⟨⟨Z269,(R (R Z5527 u29 29) u93 93),Z269,Z269⟩,⟨(R Z1205 u20 20),Z7016,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u76 Z2286 76),Z3875⟩,⟨⟨(R Z462 u12 12),(R (R Z5708 u102 102) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1589,Z7301,Z1589,Z1589⟩,(R Z2660 u116 116),(R (R Z4518 u102 102) u107 107)⟩,⟨⟨Z679,(R u61 Z6003 61),Z679,Z679⟩,⟨(R Z1813 u107 107),Z7614,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3256,(R (R Z5030 u45 45) u114 114)⟩⟩,⟨⟨⟨Z35,(R Z5383 u107 107),Z35,Z35⟩,⟨(R u84 Z948 84),Z6849,(R u84 Z948 84),(R u84 Z948 84)⟩,(R (R Z2077 u102 102) u120 120),Z3613⟩,⟨⟨(R u71 Z321 71),(R (R Z5549 u29 29) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7122,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,Z2435,(R (R Z4258 u29 29) u93 93)⟩,⟨⟨(R Z514 u12 12),(R (R Z5744 u102 102) u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7417,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u118 (R u117 Z2748 117) 118),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u7 Z722 7),(R u61 Z6327 61),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,(R Z7690 u28 28),Z1829,Z1829⟩,Z3337,(R (R (R (R Z5227 u29 29) u45 45) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5420 u29 29) u93 93) u102 102),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6872 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R (R Z2162 u46 46) u58 58),Z3713⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5572 u29 29) u93 93) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1389,Z7162,Z1389,Z1389⟩,(R (R Z2478 u46 46) u64 64),(R (R Z4370 u29 29) u93 93)⟩,⟨⟨(R u76 Z587 76),(R Z5782 u63 63),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1712,Z7471,Z1712,Z1712⟩,Z2884,(R Z4688 u114 114)⟩,⟨⟨Z774,(R u61 Z6579 61),Z774,Z774⟩,⟨Z1866,(R Z7734 u28 28),Z1866,Z1866⟩,Z3390,(R (R Z5278 u86 86) u107 107)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5497 u114 114),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),Z6925,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2243,Z3789⟩,⟨⟨(R u1 Z389 1),(R (R Z5660 u102 102) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7252 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u121 (R u117 Z2551 117) 121),(R (R Z4414 u29 29) u93 93)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5829 u45 45) u120 120),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R (R Z1764 u102 102) u114 114),Z7549,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u121 Z3046 121),(R Z4949 u120 120)⟩,⟨⟨Z800,Z6741,Z800,Z800⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7759 u28 28),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3465,(R (R Z5327 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5363 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R Z6816 u116 116),Z882,Z882⟩,⟨Z2030,Z7819,Z2030,Z2030⟩,Z3547⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5532 u29 29) u93 93) u102 102),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R Z1232 u86 86) u120 120),Z7022,(R (R Z1232 u86 86) u120 120),(R (R Z1232 u86 86) u120 120)⟩,Z2332,(R Z3963 u120 120)⟩,⟨⟨Z476,(R (R Z5718 u102 102) u107 107),Z476,Z476⟩,⟨(R Z1603 u93 93),Z7337,(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R Z2664 u116 116),(R Z4556 u107 107)⟩,⟨⟨(R Z700 u110 110),(R u61 Z6047 61),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1817 u107 107),Z7637,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z3260 u125 125) u128 128),(R Z5048 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5396 u45 45) u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),Z6856,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z2081 u120 120),Z3620⟩,⟨⟨(R u71 Z326 71),(R (R (R (R Z5556 u29 29) u93 93) u107 107) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1341,Z7139,Z1341,Z1341⟩,(R Z2448 u107 107),(R Z4278 u107 107)⟩,⟨⟨(R Z545 u107 107),(R Z5754 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1659,(R Z7447 u28 28),Z1659,Z1659⟩,(R (R u117 Z2771 117) u125 125),(R Z4616 u107 107)⟩,⟨⟨(R u71 Z733 71),(R u61 (R Z6411 u28 28) 61),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1833,Z7699,Z1833,Z1833⟩,Z3353,(R (R (R Z5233 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5433,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z6879 u116 116),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,(R (R Z2185 u110 110) u122 122),Z3756⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5578 u29 29) u93 93) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1421,(R Z7178 u28 28),Z1421,Z1421⟩,Z2487,(R (R (R Z4379 u29 29) u93 93) u102 102)⟩,⟨⟨(R u76 Z591 76),(R (R Z5796 u107 107) u114 114),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1723,(R Z7477 u116 116),Z1723,Z1723⟩,(R (R Z2899 u54 54) u64 64),(R Z4700 u120 120)⟩,⟨⟨(R Z781 u12 12),(R u61 Z6655 61),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1870 u116 116),(R Z7741 u28 28),(R Z1870 u116 116),(R Z1870 u116 116)⟩,Z3417,(R (R Z5297 u63 63) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5510 u29 29) u93 93) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),Z6940,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2248,Z3829⟩,⟨⟨(R u65 Z418 65),Z5670,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1438 84),Z7259,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2586 u54 54) u58 58),Z4422⟩,⟨⟨Z647,(R Z5844 u120 120),Z647,Z647⟩,⟨Z1770,Z7557,Z1770,Z1770⟩,(R u121 Z3059 121),(R (R (R Z4968 u29 29) u93 93) u102 102)⟩,⟨⟨Z804,Z6745,Z804,Z804⟩,⟨(R u7 Z1987 7),(R (R Z7764 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3472,(R (R (R Z5331 u29 29) u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5367 u102 102) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),(R Z6840 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z2038,Z7827,Z2038,Z2038⟩,Z3566⟩,⟨⟨(R u7 Z304 7),(R (R (R (R Z5539 u29 29) u93 93) u102 102) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1276 121),Z7027,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2345 u110 110) u125 125),(R Z4086 u107 107)⟩,⟨⟨(R u76 Z480 76),(R (R (R Z5729 u45 45) u102 102) u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1614,Z7364,Z1614,Z1614⟩,Z2669,Z4570⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R u61 Z6143 61),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1821,Z7654,Z1821,Z1821⟩,Z3319,(R (R Z5200 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5403 u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1008 84),(R Z6861 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u121 Z2119 121),Z3649⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z5560 u29 29) u45 45) u93 93) u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z7152,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,(R Z2453 u107 107),(R Z4302 u120 120)⟩,⟨⟨(R u76 Z576 76),(R (R Z5760 u63 63) u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1692 65),(R Z7452 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2862 117),(R (R Z4646 u45 45) u63 63)⟩,⟨⟨(R u71 Z742 71),(R u61 Z6511 61),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1837,Z7715,Z1837,Z1837⟩,Z3373,(R (R (R Z5265 u86 86) u102 102) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5466,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,Z6902,Z1082,Z1082⟩,Z2194,Z3763⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5585 u29 29) u63 63) u93 93) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u76 Z1426 76),Z7197,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2503 u110 110) u128 128),(R (R (R Z4386 u29 29) u93 93) u107 107)⟩,⟨⟨(R u76 Z595 76),(R (R Z5805 u107 107) u114 114),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1731,Z7495,Z1731,Z1731⟩,(R u121 Z2955 121),(R (R Z4726 u63 63) u120 120)⟩,⟨⟨Z787,(R (R u61 Z6695 61) u116 116),Z787,Z787⟩,⟨(R u117 Z1911 117),(R Z7748 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z3428,(R (R Z5304 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5515 u29 29) u93 93) u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),Z6953,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2256,Z3859⟩,⟨⟨(R u65 Z427 65),Z5691,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1558,Z7274,Z1558,Z1558⟩,Z2623,(R Z4466 u63 63)⟩,⟨⟨Z652,(R (R Z5856 u63 63) u114 114),Z652,Z652⟩,⟨Z1782,(R Z7591 u28 28),Z1782,Z1782⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R Z4976 u29 29) u93 93) u120 120)⟩,⟨⟨(R u1 Z817 1),Z6758,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1996 7),Z7776,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3501,(R (R Z5335 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5344 u45 45),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z847 65),Z6786,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2013 71),(R Z7801 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3519⟩,⟨⟨Z262,(R (R (R Z5524 u29 29) u45 45) u93 93),Z262,Z262⟩,⟨Z1182,(R (R Z6999 u28 28) u116 116),Z1182,Z1182⟩,(R u76 Z2283 76),Z3864⟩,⟨⟨Z450,Z5700,Z450,Z450⟩,⟨Z1585,Z7280,Z1585,Z1585⟩,Z2656,(R Z4502 u120 120)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5867 u63 63) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1794,(R Z7596 u28 28),Z1794,Z1794⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z5018 u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R Z6845 u28 28),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2048,(R Z7844 u116 116),Z2048,Z2048⟩,Z3579⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5545 u29 29) u93 93) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z7089,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2429,(R Z4246 u86 86)⟩,⟨⟨Z486,(R (R (R Z5740 u102 102) u114 114) u120 120),Z486,Z486⟩,⟨Z1640,Z7384,Z1640,Z1640⟩,Z2678,(R Z4588 u63 63)⟩,⟨⟨(R u7 Z716 7),(R u61 (R Z6255 u28 28) 61),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R Z7676 u116 116),Z1826,Z1826⟩,Z3327,(R (R (R (R Z5224 u29 29) u86 86) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5415 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z6867 u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3677⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5569 u29 29) u93 93) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z7158,Z1384,Z1384⟩,Z2472,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u76 Z584 76),(R (R Z5776 u114 114) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u65 Z1701 65),(R Z7466 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2868,(R (R Z4682 u114 114) u120 120)⟩,⟨⟨(R u71 Z751 71),(R u61 (R Z6555 u28 28) 61),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1851,Z7723,Z1851,Z1851⟩,Z3385,(R (R Z5271 u86 86) u114 114)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5485 u45 45) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),Z6916,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2212 u41 41) u59 59),Z3782⟩,⟨⟨(R u71 Z368 71),(R Z5644 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1431 84),Z7242,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2547 121),(R (R (R Z4400 u29 29) u93 93) u114 114)⟩,⟨⟨(R Z620 u29 29),(R (R Z5817 u45 45) u114 114),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1761 u102 102) u114 114),Z7533,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,(R u121 Z2963 121),(R Z4943 u107 107)⟩,⟨⟨(R u76 Z796 76),Z6733,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1937,(R Z7753 u28 28),Z1937,Z1937⟩,Z3447,Z5320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5356,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,Z6810,Z859,Z859⟩,⟨(R u71 Z2021 71),(R Z7813 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3528⟩,⟨⟨Z270,(R (R (R Z5529 u29 29) u93 93) u120 120),Z270,Z270⟩,⟨(R Z1207 u20 20),Z7017,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u76 Z2287 76),Z3881⟩,⟨⟨(R u76 Z469 76),(R Z5710 u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1597,Z7302,Z1597,Z1597⟩,(R Z2661 u116 116),(R Z4546 u102 102)⟩,⟨⟨Z680,(R u61 Z6007 61),Z680,Z680⟩,⟨Z1814,Z7615,Z1814,Z1814⟩,Z3257,(R Z5042 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5384 u107 107) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),Z6850,(R u84 Z950 84),(R u84 Z950 84)⟩,(R Z2078 u102 102),Z3614⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5550 u29 29) u63 63) u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1338 u122 122),(R Z7130 u28 28),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2437,Z4262⟩,⟨⟨(R Z515 u12 12),(R Z5745 u102 102),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7428,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u118 (R u117 Z2749 117) 118),(R Z4602 u107 107)⟩,⟨⟨(R u7 Z723 7),(R (R u61 Z6343 61) u116 116),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1830,(R Z7691 u28 28),Z1830,Z1830⟩,Z3339,(R (R (R Z5228 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5421 u29 29) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1044 u29 29),Z6873,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2171,Z3715⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5574 u29 29) u93 93) u114 114) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1390,(R Z7165 u116 116),Z1390,Z1390⟩,(R Z2479 u64 64),(R (R Z4373 u29 29) u93 93)⟩,⟨⟨(R u76 Z588 76),(R Z5786 u120 120),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1713,(R Z7472 u116 116),Z1713,Z1713⟩,Z2885,(R (R Z4690 u63 63) u114 114)⟩,⟨⟨Z778,(R u61 Z6599 61),Z778,Z778⟩,⟨(R Z1867 u116 116),(R Z7735 u28 28),(R Z1867 u116 116),(R Z1867 u116 116)⟩,Z3412,(R (R Z5283 u86 86) u107 107)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z5500 u120 120),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1146 7),Z6926,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2244,Z3823⟩,⟨⟨(R u1 Z392 1),(R Z5663 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),(R Z7253 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z629,(R (R (R Z5836 u45 45) u63 63) u120 120),Z629,Z629⟩,⟨Z1765,Z7552,Z1765,Z1765⟩,(R u121 Z3048 121),Z4956⟩,⟨⟨(R u76 Z801 76),Z6742,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1977,(R (R Z7761 u28 28) u116 116),Z1977,Z1977⟩,Z3469,(R (R Z5328 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5364 u102 102) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z6823,Z884,Z884⟩,⟨Z2032,(R Z7821 u116 116),Z2032,Z2032⟩,Z3550⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R (R Z5534 u29 29) u45 45) u93 93) u102 102),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u121 Z1265 121),Z7023,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2334,Z4058⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5722 u102 102) u107 107) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1604,Z7347,Z1604,Z1604⟩,Z2665,Z4562⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R u61 (R Z6063 u28 28) 61),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1818,(R Z7645 u28 28),Z1818,Z1818⟩,(R (R Z3261 u125 125) u128 128),(R (R Z5055 u63 63) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5397 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z999 84),Z6857,(R u84 Z999 84),(R u84 Z999 84)⟩,(R (R Z2082 u102 102) u120 120),Z3642⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5557 u29 29) u93 93) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z7145,Z1358,Z1358⟩,(R Z2449 u107 107),(R Z4282 u45 45)⟩,⟨⟨(R u76 Z573 76),(R (R Z5755 u107 107) u114 114),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u1 Z1663 1),(R Z7448 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,(R (R Z4618 u63 63) u107 107)⟩,⟨⟨(R u71 Z736 71),(R u61 Z6427 61),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1834,Z7706,Z1834,Z1834⟩,Z3355,(R (R (R (R Z5234 u29 29) u63 63) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5435 u45 45),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z6881 u116 116),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,(R Z2186 u122 122),Z3759⟩,⟨⟨(R u7 Z343 7),(R (R Z5579 u29 29) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1422 84),Z7182,(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2489,(R (R Z4381 u29 29) u93 93)⟩,⟨⟨(R u76 Z592 76),(R (R Z5799 u107 107) u120 120),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1724,Z7478,Z1724,Z1724⟩,(R (R Z2900 u54 54) u64 64),Z4702⟩,⟨⟨(R Z783 u12 12),(R (R u61 Z6667 61) u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1871,(R Z7743 u28 28),Z1871,Z1871⟩,Z3422,(R (R (R Z5300 u86 86) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5511 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z6941,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2250,Z3830⟩,⟨⟨(R u65 Z421 65),(R Z5673 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u76 Z1439 76),Z7262,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2613,Z4430⟩,⟨⟨(R Z649 u93 93),(R Z5850 u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1771,Z7572,Z1771,Z1771⟩,Z3071,(R (R Z4969 u29 29) u93 93)⟩,⟨⟨Z808,(R Z6746 u116 116),Z808,Z808⟩,⟨(R u7 Z1990 7),(R (R Z7766 u28 28) u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3491,(R (R (R Z5332 u29 29) u45 45) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5370 u102 102) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z6841 u28 28),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z2041,(R Z7828 u116 116),Z2041,Z2041⟩,Z3568⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5540 u29 29) u93 93) u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1277 121),(R Z7032 u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2346 u110 110) u125 125),Z4114⟩,⟨⟨(R u76 Z481 76),(R (R Z5732 u102 102) u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7375 u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2671,(R Z4578 u120 120)⟩,⟨⟨(R u7 Z707 7),(R u61 (R Z6195 u28 28) 61),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z7667,Z1822,Z1822⟩,Z3321,(R (R Z5202 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5405 u114 114) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1010 84),Z6863,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u121 Z2126 121),Z3651⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z5563 u29 29) u45 45) u93 93) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1367 u25 25) u59 59),Z7153,(R (R Z1367 u25 25) u59 59),(R (R Z1367 u25 25) u59 59)⟩,Z2454,Z4306⟩,⟨⟨(R u76 Z577 76),(R (R Z5765 u45 45) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1694 65),Z7455,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2863 117),Z4666⟩,⟨⟨(R u71 Z745 71),(R u61 (R Z6535 u28 28) 61),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1838,(R Z7716 u116 116),Z1838,Z1838⟩,Z3375,(R (R Z5266 u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5470 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z6907 u28 28),Z1088,Z1088⟩,Z2196,Z3764⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5586 u29 29) u63 63) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1427,Z7209,Z1427,Z1427⟩,(R (R Z2504 u110 110) u128 128),(R (R (R Z4389 u29 29) u45 45) u93 93)⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5806 u63 63) u107 107) u114 114),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1740,Z7506,Z1740,Z1740⟩,(R u121 Z2956 121),(R (R Z4728 u63 63) u120 120)⟩,⟨⟨Z788,(R (R u61 Z6703 61) u116 116),Z788,Z788⟩,⟨(R u117 Z1914 117),(R Z7749 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3441,(R (R Z5310 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5519 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),Z6965,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2259,Z3860⟩,⟨⟨(R u65 Z430 65),(R Z5693 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1559,Z7275,Z1559,Z1559⟩,Z2632,Z4474⟩,⟨⟨Z653,(R (R Z5860 u114 114) u120 120),Z653,Z653⟩,⟨Z1787,(R Z7592 u28 28),Z1787,Z1787⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z4977 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z6762 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),Z7782,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3503,(R (R (R Z5337 u29 29) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5346 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z6787,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2016 71),Z7808,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3521⟩,⟨⟨Z267,(R (R Z5525 u29 29) u93 93),Z267,Z267⟩,⟨Z1197,Z7003,Z1197,Z1197⟩,(R u76 Z2284 76),Z3866⟩,⟨⟨Z459,(R Z5705 u120 120),Z459,Z459⟩,⟨Z1586,(R Z7297 u28 28),Z1586,Z1586⟩,Z2657,Z4506⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R u61 Z5971 61),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1797,Z7599,Z1797,Z1797⟩,Z3254,(R (R Z5026 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5379 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R (R Z6846 u28 28) u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z2061,Z7845,Z2061,Z2061⟩,Z3608⟩,⟨⟨(R u71 Z319 71),(R (R Z5546 u29 29) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1322,Z7101,Z1322,Z1322⟩,Z2430,(R Z4248 u86 86)⟩,⟨⟨Z491,(R (R Z5741 u102 102) u114 114),Z491,Z491⟩,⟨Z1649,(R Z7386 u116 116),Z1649,Z1649⟩,Z2680,(R Z4594 u107 107)⟩,⟨⟨(R u7 Z719 7),(R u61 Z6271 61),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,Z7677,Z1827,Z1827⟩,Z3333,(R (R (R Z5225 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5416 u63 63) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6869,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R Z2160 u41 41) u58 58),Z3708⟩,⟨⟨(R u7 Z336 7),(R (R Z5570 u29 29) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1386,Z7159,Z1386,Z1386⟩,(R (R Z2475 u46 46) u64 64),Z4322⟩,⟨⟨(R u76 Z585 76),(R Z5777 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1703 65),Z7468,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2869,(R (R Z4684 u114 114) u120 120)⟩,⟨⟨Z758,(R u61 (R Z6559 u28 28) 61),Z758,Z758⟩,⟨Z1853,(R Z7728 u116 116),Z1853,Z1853⟩,Z3386,(R (R Z5274 u86 86) u120 120)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5487 u45 45) u63 63),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),Z6917,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2213 u41 41) u59 59),Z3783⟩,⟨⟨(R u71 Z369 71),(R (R Z5651 u63 63) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u76 Z1432 76),(R Z7250 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u121 Z2548 121),(R (R Z4402 u29 29) u93 93)⟩,⟨⟨(R Z621 u45 45),(R (R Z5820 u45 45) u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1762 u114 114),Z7540,(R Z1762 u114 114),(R Z1762 u114 114)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4946 u114 114)⟩,⟨⟨(R u76 Z797 76),(R Z6738 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7754 u28 28),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3452,(R Z5324 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5360 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,Z6811,Z864,Z864⟩,⟨(R u71 Z2022 71),(R Z7815 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3545⟩,⟨⟨(R Z294 u86 86),(R (R Z5530 u29 29) u93 93),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u84 Z1213 84),Z7019,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u76 Z2288 76),(R (R Z3919 u29 29) u93 93)⟩,⟨⟨(R u76 Z470 76),(R (R Z5714 u102 102) u120 120),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1598,Z7314,Z1598,Z1598⟩,(R Z2662 u116 116),(R Z4548 u102 102)⟩,⟨⟨Z683,(R u61 Z6015 61),Z683,Z683⟩,⟨(R Z1815 u107 107),(R Z7616 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z5044 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5387 u107 107) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z6853,(R u84 Z952 84),(R u84 Z952 84)⟩,(R (R Z2079 u102 102) u120 120),Z3616⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z7131 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2441,Z4266⟩,⟨⟨(R u76 Z522 76),(R (R Z5750 u102 102) u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1657 u128 128),Z7438,(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u117 Z2757 117),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u7 Z725 7),(R u61 Z6379 61),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1831,(R Z7694 u28 28),Z1831,Z1831⟩,Z3351,(R (R (R (R Z5229 u29 29) u86 86) u93 93) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5424 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1046 u53 53),Z6874,(R Z1046 u53 53),(R Z1046 u53 53)⟩,Z2177,Z3716⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5575 u29 29) u93 93) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1391,(R Z7168 u116 116),Z1391,Z1391⟩,(R (R Z2480 u46 46) u64 64),(R (R Z4374 u29 29) u93 93)⟩,⟨⟨(R u76 Z589 76),(R (R Z5787 u63 63) u120 120),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1718,Z7474,Z1718,Z1718⟩,Z2888,(R (R Z4692 u63 63) u114 114)⟩,⟨⟨(R Z779 u12 12),(R u61 Z6635 61),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1868 u116 116),(R Z7736 u28 28),(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3413,(R (R Z5285 u45 45) u86 86)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z5507 u63 63) u120 120),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u7 Z1148 7),(R Z6936 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2245,Z3825⟩,⟨⟨(R u1 Z398 1),Z5665,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u76 Z1436 76),(R Z7254 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R (R Z4418 u29 29) u63 63) u93 93)⟩,⟨⟨Z632,(R Z5838 u114 114),Z632,Z632⟩,⟨Z1766,Z7553,Z1766,Z1766⟩,(R u121 Z3055 121),(R Z4958 u45 45)⟩,⟨⟨(R u76 Z802 76),Z6743,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1984 7),(R Z7762 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3470,(R (R (R Z5329 u29 29) u93 93) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5365 u45 45) u102 102),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z887 u20 20),Z6833,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2035,Z7823,Z2035,Z2035⟩,Z3563⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R (R Z5535 u29 29) u93 93) u102 102),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u121 Z1270 121),(R Z7025 u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R Z2342 u110 110) u125 125),Z4060⟩,⟨⟨(R u76 Z478 76),(R (R Z5723 u102 102) u107 107),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R Z1605 u93 93),(R Z7355 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2667,Z4564⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R u61 Z6079 61),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1819,(R Z7646 u28 28),Z1819,Z1819⟩,Z3317,(R (R (R Z5194 u29 29) u86 86) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5400 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z6858,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2115 121),Z3644⟩,⟨⟨(R u71 Z328 71),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),Z7146,(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,(R Z2450 u107 107),(R Z4290 u114 114)⟩,⟨⟨(R u76 Z574 76),(R (R Z5758 u107 107) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R Z7450 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2848 u53 53),(R (R Z4620 u63 63) u107 107)⟩,⟨⟨(R u71 Z739 71),(R u61 (R Z6455 u28 28) 61),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1835,Z7712,Z1835,Z1835⟩,Z3357,(R Z5251 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5440 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z6883 u116 116),Z1077,Z1077⟩,(R (R Z2187 u110 110) u122 122),Z3760⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5580 u29 29) u63 63) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u76 Z1423 76),Z7195,(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2498,(R (R Z4382 u29 29) u93 93)⟩,⟨⟨(R u76 Z593 76),(R Z5800 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1726,(R Z7481 u116 116),Z1726,Z1726⟩,(R (R Z2902 u54 54) u64 64),(R Z4706 u63 63)⟩,⟨⟨(R Z784 u12 12),(R u61 Z6675 61),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R Z1897 u45 45) u53 53),(R Z7744 u28 28),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,Z3425,(R (R Z5301 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z6944 u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2253,Z3854⟩,⟨⟨(R u65 Z422 65),(R (R Z5677 u107 107) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z7272,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2619,(R Z4434 u107 107)⟩,⟨⟨(R Z650 u93 93),(R (R Z5854 u114 114) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1773,Z7582,Z1773,Z1773⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R (R Z4971 u29 29) u45 45) u93 93)⟩,⟨⟨Z811,(R Z6754 u28 28),Z811,Z811⟩,⟨(R u7 Z1992 7),(R (R Z7768 u28 28) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3498,(R (R Z5333 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5372 u63 63) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z6842 u28 28),Z917,Z917⟩,⟨Z2042,(R Z7830 u116 116),Z2042,Z2042⟩,Z3569⟩,⟨⟨(R u7 Z314 7),(R (R (R (R Z5541 u29 29) u63 63) u93 93) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1282 u93 93),Z7047,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R Z2347 u125 125),(R Z4190 u86 86)⟩,⟨⟨(R u76 Z482 76),(R (R Z5735 u102 102) u120 120),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7377,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2672,Z4582⟩,⟨⟨(R u7 Z710 7),(R u61 Z6211 61),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,Z7673,Z1823,Z1823⟩,Z3323,(R Z5206 u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5406 u114 114),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),Z6864,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u121 Z2128 121),Z3656⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5564 u29 29) u45 45) u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,Z7154,Z1373,Z1373⟩,Z2459,Z4308⟩,⟨⟨(R u76 Z578 76),(R Z5768 u114 114),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u65 Z1695 65),Z7462,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u117 Z2864 117),Z4668⟩,⟨⟨(R u71 Z746 71),(R u61 (R Z6543 u28 28) 61),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1839,Z7718,Z1839,Z1839⟩,Z3378,(R (R (R Z5267 u63 63) u86 86) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5472 u63 63),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6910,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2198,Z3776⟩,⟨⟨(R u71 Z364 71),(R (R Z5629 u45 45) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z7220,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2505 u128 128),(R (R (R Z4391 u29 29) u45 45) u93 93)⟩,⟨⟨(R u76 Z597 76),(R (R Z5808 u107 107) u120 120),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1753,(R Z7525 u28 28),Z1753,Z1753⟩,(R u121 Z2957 121),(R Z4730 u63 63)⟩,⟨⟨(R u76 Z790 76),(R (R u61 Z6711 61) u116 116),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1919 u102 102),(R Z7750 u28 28),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3443,(R (R (R Z5311 u63 63) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5521 u29 29) u93 93) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1172 71),Z6976,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2279,Z3861⟩,⟨⟨(R u65 Z431 65),(R (R Z5695 u114 114) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1577 u29 29) u63 63),(R Z7276 u116 116),(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,(R (R Z2635 u49 49) u59 59),(R Z4478 u107 107)⟩,⟨⟨Z654,(R (R (R Z5861 u63 63) u114 114) u120 120),Z654,Z654⟩,⟨Z1788,(R Z7593 u28 28),Z1788,Z1788⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z4999 u120 120)⟩,⟨⟨(R u65 Z840 65),Z6773,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2007 71),(R Z7785 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3505,(R (R Z5338 u29 29) u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18595 ok18595)
