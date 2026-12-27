import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 101165405241370) (lf 57349)) (node (lf 15235063971) (lf 981884780365135900) (lf 15235063971) (lf 15235063971)) (node (lf 4362469408) (lf 8486367065097252634678) (lf 4362469408) (lf 4362469408)) (node (lf 12913153249393756454942) (lf 9371999954911015813216) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 221195) (lf 116557561364508) (lf 8781505956480817807402) (lf 221195)) (node (lf 90068884532267569981440010) (lf 1080990361923141660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15503777987) (lf 9150449853951027707962) (lf 15503777987) (lf 15503777987)) (node (lf 531481387455791142) (lf 792708307113869320) (lf 531481387455791142) (lf 531481387455791142))) (node (node (lf 14027071633) (lf 954865384912748602) (lf 14027071633) (lf 14027071633)) (node (lf 106114751766673) (lf 8265123224305089069100) (lf 106114751766673) (lf 106114751766673)) (node (lf 112713499443340) (lf 9371927879724791709760) (lf 112713499443340) (lf 112713499443340)) (node (lf 110621361578709332299202606) (lf 1071957875780075532) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 120409073901723) (lf 1026940571136852058) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 8486403092794760036404) (lf 16711622837) (lf 16711622837)) (node (lf 14295916739) (lf 8265123241897275113548) (lf 14295916739) (lf 14295916739)) (node (lf 8121139288) (lf 7674701299961603538964) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 1335431) (lf 3309887) (lf 891813892027105312) (lf 1335431)) (node (lf 12148056227) (lf 981890277923356700) (lf 12148056227) (lf 12148056227)) (node (lf 13356277955) (lf 8412634131997808754742) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 9372063010803357253738) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 112709673787525) (lf 918828891312324652) (lf 107764488273988) (lf 112709673787525)) (node (lf 26391299309580) (lf 8855247897879028072492) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490512069) (lf 8043735281518988918842) (lf 13490512069) (lf 13490512069)) (node (lf 15504023753) (lf 7674737322161552801800) (lf 15504023753) (lf 15504023753))) (node (node (lf 1220629) (lf 954868683179196480) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8634112148975479734316) (lf 12148170915) (lf 12148170915)) (node (lf 16040730831) (lf 8043699260418551283784) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762366017742) (lf 6125012668180596998164) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1302559) (lf 1144037459715145824) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 8486457135990288580660) (lf 105015911276715) (lf 105015911276715)) (node (lf 117112149942421) (lf 8486484175180238897236) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204243271870) (lf 693636811892932630) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 765702102512386084) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1144024264971190300) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55530505150469) (lf 8486484158687564480566) (lf 55530505150469) (lf 55530505150469)) (node (lf 123709957996704) (lf 7453151213295266594824) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1302673) (lf 900818890580885556) (lf 882809986475393086) (lf 1302673)) (node (lf 7449485359) (lf 9150422824656682041388) (lf 7449485359) (lf 7449485359)) (node (lf 99739700883462732043010058) (lf 9371972912422530613306) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974473) (lf 7231790286609372577804) (lf 1974473) (lf 1974473))) (node (node (lf 954862087049461892) (lf 954873077803057163) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170917) (lf 8633895980591412068404) (lf 12148170917) (lf 12148170917)) (node (lf 101553901350691461298487312) (lf 8412697192288196706376) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507124760752) (lf 6272631656766815633428) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12819095707) (lf 1144050653854679160) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956091) (lf 9150593965840568942644) (lf 69823350956091) (lf 69823350956091)) (node (lf 135254024700054) (lf 8855473099850629562452) (lf 135254024700054) (lf 135254024700054)) (node (lf 3227913) (lf 855766398478565398) (lf 3227913) (lf 3227913)))) (node (node (node (lf 73735) (lf 3187075) (lf 101166210547750) (lf 73735)) (node (lf 11879620745) (lf 1026940568519524380) (lf 11879620745) (lf 11879620745)) (node (lf 125908377182341) (lf 9150620988537844842550) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442787) (lf 693629115311538184) (lf 15772442787) (lf 15772442787))) (node (node (lf 3288473613) (lf 864791193341919286) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 8633977040986658373676) (lf 16040583343) (lf 16040583343)) (node (lf 1679437) (lf 9371846814931498893376) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 693631314334793740) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 2214764553) (lf 1035940071326973963) (lf 2214764553) (lf 2214764553)) (node (lf 101717107859607) (lf 7379562419573154644020) (lf 101717107859607) (lf 101717107859607)) (node (lf 132505178546321) (lf 9371972920119112007752) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523817079) (lf 765693306419363860) (lf 8523817079) (lf 8523817079))) (node (node (lf 87046201075363972919820304) (lf 900818886352863260) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866551) (lf 7084387493895012302902) (lf 140200551866551) (lf 140200551866551)) (node (lf 51683154083914) (lf 9150612001129799385178) (lf 51683154083914) (lf 51683154083914)) (node (lf 3227927) (lf 828752501724708890) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 155659) (lf 3309863) (lf 7674755346455666966554) (lf 155659)) (node (lf 12013887651) (lf 1080963973643681820) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 7527172402059630149686) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913288357382577569822) (lf 9150621013826612281444) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 1269899) (lf 126450682527755) (lf 101166881636400) (lf 1269899)) (node (lf 129205167022243) (lf 1117021358502264860) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 936849886690279432) (lf 16040911047) (lf 16040911047))) (node (node (lf 1812111379) (lf 1035930175722176523) (lf 1812111379) (lf 1812111379)) (node (lf 132504104607889) (lf 8855419034664868462636) (lf 132504104607889) (lf 132504104607889)) (node (lf 5436465223) (lf 9371954901322555981888) (lf 5436465223) (lf 5436465223)) (node (lf 132507192090831) (lf 5682272796012252938260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 981886983952621706) (lf 1080983766396960858) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 34638576050203) (lf 9371846808334429126708) (lf 34638576050203) (lf 34638576050203)) (node (lf 1728659) (lf 9150593979034708475980) (lf 1728659) (lf 1728659)) (node (lf 16712122552) (lf 882786896731209748) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 1597579) (lf 3342661) (lf 855771896036704288) (lf 1597579)) (node (lf 11611185285) (lf 1080969471201902620) (lf 11611185285) (lf 11611185285)) (node (lf 13624729795) (lf 9150503894947532996662) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 5903588682303826657288) (lf 1843297) (lf 1843297))) (node (node (lf 918828891648401546) (lf 1008900883859898412) (lf 999907981276201030) (lf 918828891648401546)) (node (lf 11879686315) (lf 7379517379178834346028) (lf 11879686315) (lf 11879686315)) (node (lf 14027399365) (lf 8855392020763685584954) (lf 14027399365) (lf 14027399365)) (node (lf 1974503) (lf 936823495189987336) (lf 1974503) (lf 1974503))) (node (node (lf 46732801122323) (lf 1035933474257109003) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282388627) (lf 9371999926323713490988) (lf 12282388627) (lf 12282388627)) (node (lf 14966972615) (lf 8633995070778330677320) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762097385646) (lf 7010456383720266088468) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6375612447) (lf 1144039658134208523) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 9371900851529957670964) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 117112082825364) (lf 8412724220483030745172) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162371) (lf 8781370837496880168982) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 7231979450987862016036) (lf 9463472261)) (node (lf 12282355879) (lf 1053954470104891420) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853827) (lf 8486511180285328752694) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 5682272789415183171592) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 981883684142137396) (lf 8781541996272953114686) (lf 1433739)) (node (lf 4228243495) (lf 7822284272944942678060) (lf 4228243495) (lf 4228243495)) (node (lf 120410416455883) (lf 9150639005135377612858) (lf 120410416455883) (lf 120410416455883)) (node (lf 61030076604459) (lf 666609716570521612) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10256632915856606773254) (lf 1008916276754251848) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 101716973625493) (lf 7084387492795500675124) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178595533) (lf 9150566955237920948296) (lf 132505178595533) (lf 132505178595533)) (node (lf 811091) (lf 738671708655091732) (lf 811091) (lf 811091))) (node (node (lf 14966841503) (lf 900814488306286620) (lf 14966841503) (lf 14966841503)) (node (lf 69823216705591) (lf 8855464075059188760628) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526963769429) (lf 9371999948313946046548) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 936831191771381782) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122439) (lf 126452897726475) (lf 855775194571587622) (lf 1122439)) (node (lf 1351817) (lf 1144034160575987740) (lf 1351817) (lf 1351817)) (node (lf 8412670170696942895236) (lf 9371999931821271629878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778798116) (lf 720650713075810312) (lf 6778798116) (lf 6778798116))) (node (node (lf 5435957257) (lf 981884783653765174) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446959) (lf 8043699245025388494892) (lf 62126769446959) (lf 62126769446959)) (node (lf 44535388872717) (lf 8043735284817523802176) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574827) (lf 720652912099065868) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 48380659286036) (lf 981901276328181844) (lf 48380659286036) (lf 48380659286036)) (node (lf 135802505322647) (lf 8265006135112823734324) (lf 135802505322647) (lf 135802505322647)) (node (lf 8855378520966094717072) (lf 9371981927318366765128) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523800631) (lf 792714904183635988) (lf 8523800631) (lf 8523800631))) (node (node (lf 123156108132496) (lf 1008905279020367900) (lf 123156108132496) (lf 123156108132496)) (node (lf 140200551833759) (lf 8264979114614571089974) (lf 140200551833759) (lf 140200551833759)) (node (lf 122610245066955) (lf 9371981937213971415130) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 828753601236353050) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 548899) (lf 3244331) (lf 738678305724858400) (lf 548899)) (node (lf 55528357404707) (lf 900822184887795740) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953526433) (lf 8412616117599299239990) (lf 12953526433) (lf 12953526433)) (node (lf 15101321423) (lf 9150666049822886068324) (lf 15101321423) (lf 15101321423))) (node (node (lf 24740957921293) (lf 136348502523932) (lf 882809992917844030) (lf 24740957921293)) (node (lf 8633913990596238000266) (lf 7084360466799689891884) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 8633977048683239768122) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407143526599) (lf 7231979435594699227144) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013707411) (lf 1116994970222804999) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 8486511174787770613804) (lf 3959857203) (lf 3959857203)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735727) (lf 6272568606372032331796) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 18143888236557) (lf 1026943867054456843) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820228122) (lf 8486421107193269551156) (lf 34088820228122) (lf 34088820228122)) (node (lf 48933972369477) (lf 9150611993433217990732) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826908110910) (lf 909808494495481876) (lf 69826908110910) (lf 69826908110910)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 891800693055733792) (lf 7158066364012550996100)) (node (lf 15369281669) (lf 954873077803057180) (lf 15369281669) (lf 15369281669)) (node (lf 15235375299) (lf 8412670160794827784246) (lf 15235375299) (lf 15235375299)) (node (lf 53332287299617) (lf 5903624711100845686792) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 253963) (lf 1116987273641295879) (lf 114361558040656) (lf 253963)) (node (lf 11611234445) (lf 8486322023603420708908) (lf 11611234445) (lf 11611234445)) (node (lf 936859236700815496) (lf 8855419042361449857082) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712081637) (lf 5682263784414951669772) (lf 16712081637) (lf 16712081637))) (node (node (lf 46732801187861) (lf 1144019867529101376) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 8265096218100487585864) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584202832) (lf 6125039689778361270292) (lf 7584202832) (lf 7584202832))) (node (node (lf 4228112407) (lf 1117019160754192486) (lf 4228112407) (lf 4228112407)) (node (lf 1581237) (lf 8634058110177997701172) (lf 1581237) (lf 1581237)) (node (lf 14161600663) (lf 9150593983432754987092) (lf 14161600663) (lf 14161600663)) (node (lf 3252619) (lf 7453250300183650320406) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000375941) (lf 3277151) (lf 7231889380094826070054) (lf 10000375941)) (node (lf 12416508069) (lf 1008922871206674460) (lf 12416508069) (lf 12416508069)) (node (lf 117111747322053) (lf 9371954895824997842998) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504023779) (lf 6493929528659879837704) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 1080962874132037643) (lf 7674737355146901635140) (lf 1695879)) (node (lf 11879702695) (lf 9150449846254446313516) (lf 11879702695) (lf 11879702695)) (node (lf 129207314784459) (lf 7527172407557188288576) (lf 129207314784459) (lf 129207314784459)) (node (lf 58830449360938) (lf 675616915825278988) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 12282224791) (lf 1035937874518523976) (lf 12282224791) (lf 12282224791)) (node (lf 34638307680295) (lf 8043618184630142189620) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709085556937) (lf 8634085142770878251080) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023651) (lf 7010510426915794632724) (lf 2023651) (lf 2023651))) (node (node (lf 53330676293663) (lf 1026915279751708700) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117051) (lf 9150620987438333214772) (lf 140200686117051) (lf 140200686117051)) (node (lf 8120901717) (lf 8486511200076538052698) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 6125039693076896153626) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 98965375057948) (lf 828759099868315690) (lf 1122313)) (node (lf 828759099600830600) (lf 1080987063388209180) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12027628456416746422278) (lf 7527136375461634375738) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15369789605) (lf 7453223270889304653832) (lf 15369789605) (lf 15369789605))) (node (node (lf 9731940489) (lf 1053942377423388726) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 9371864818334892130348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 43985633050636) (lf 8855392024062220468288) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129856897103) (lf 7453250294686092181516) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 32437539397651) (lf 1026937272601968724) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076626847213796245654) (lf 8855301945472603127860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 9150666034429723279432) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 891813891221798932) (lf 16712130743) (lf 16712130743))) (node (node (lf 123158188531856) (lf 1080962874132037660) (lf 123158188531856) (lf 123158188531856)) (node (lf 9371810785588751483038) (lf 9150422830154240180278) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122060489244826) (lf 9372063002007264231514) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326235) (lf 7305676349792728727578) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 765699903489130528) (lf 1204357)) (node (lf 55528894275589) (lf 1116994970222805020) (lf 55528894275589) (lf 55528894275589)) (node (lf 1597507) (lf 9150485880549023481910) (lf 1597507) (lf 1597507)) (node (lf 140202833862815) (lf 9371999958209550696550) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 80999653353768227677749252) (lf 810742500255236140) (lf 1071961177267748926) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 8264952087519248678956) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 7822338323837052616762) (lf 48933166948361) (lf 48933166948361)) (node (lf 135805189808295) (lf 7305793433487435923464) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161207443) (lf 1144016568994218042) (lf 14161207443) (lf 14161207443)) (node (lf 3959840803) (lf 8486529189186280128556) (lf 3959840803) (lf 3959840803)) (node (lf 7449862223) (lf 9150639008433912496192) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485263) (lf 7453160227091591118868) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 17594132414484) (lf 1035951068926492768) (lf 17594132414484) (lf 17594132414484)) (node (lf 12819325083) (lf 9371864822732938641460) (lf 12819325083) (lf 12819325083)) (node (lf 48384216547348) (lf 9150639015030982262860) (lf 48384216547348) (lf 48384216547348)) (node (lf 140204310388927) (lf 5903651740395191353366) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2483101701) (lf 3244363) (lf 1071944679627096096) (lf 2483101701)) (node (lf 1368103) (lf 1035937872303685660) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9150539923744552026166) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332220182560) (lf 828743704423596040) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 385055) (lf 1144008872681259052) (lf 130854232637528) (lf 385055)) (node (lf 1433647) (lf 9371765739143089799212) (lf 1433647) (lf 1433647)) (node (lf 50032947060803) (lf 8486511182484352008250) (lf 50032947060803) (lf 50032947060803)) (node (lf 2040037) (lf 6272559594774731063308) (lf 2040037) (lf 2040037))) (node (node (lf 98966046916740) (lf 918844280247222283) (lf 98966046916740) (lf 98966046916740)) (node (lf 29140413874196) (lf 8043600170231632674868) (lf 29140413874196) (lf 29140413874196)) (node (lf 62128917192777) (lf 8855392028460266979400) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194321) (lf 7010483405318030360596) (lf 16175194321) (lf 16175194321))) (node (node (lf 10805829783) (lf 1144042956669141003) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 8412724202890844700724) (lf 1564735) (lf 1564735)) (node (lf 16577519767) (lf 8855464092651374805076) (lf 16577519767) (lf 16577519767)) (node (lf 3326211) (lf 855785094336987158) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 882806693175001126) (lf 13221666949)) (node (lf 12416508041) (lf 1080980466318344220) (lf 12416508041) (lf 12416508041)) (node (lf 117111478853765) (lf 9150611981338590085174) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772475619) (lf 675614716802023432) (lf 15772475619) (lf 15772475619))) (node (node (lf 7600842271574581133446) (lf 1116991672963498036) (lf 936857580050448454) (lf 7600842271574581133446)) (node (lf 12819226795) (lf 8043681230626878980140) (lf 12819226795) (lf 12819226795)) (node (lf 8634004080183119200394) (lf 8412616123096857378880) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 129207851638955) (lf 6272586616372495335436) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5972877333) (lf 1080973871060746312) (lf 5972877333) (lf 5972877333)) (node (lf 531458844581576726) (lf 8633913994989921583156) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 123709085556881) (lf 8486529204579442917448) (lf 123709085556881) (lf 123709085556881)) (node (lf 1859763) (lf 8781397857995132813332) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293661) (lf 1144008871808172060) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117039) (lf 9371999930721760002100) (lf 140200686117039) (lf 140200686117039)) (node (lf 8120901705) (lf 9371954915616207143002) (lf 8120901705) (lf 8120901705)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13490069641) (lf 105557411463179) (lf 1071957877793341482) (lf 13490069641)) (node (lf 58827831861283) (lf 1053967664244621340) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490512067) (lf 8412580091001303466042) (lf 13490512067) (lf 13490512067)) (node (lf 1892455) (lf 747672310840082440) (lf 1892455) (lf 1892455))) (node (node (lf 10805715081) (lf 1116992772206690358) (lf 10805715081) (lf 10805715081)) (node (lf 16174686383) (lf 8486457131592242069548) (lf 16174686383) (lf 16174686383)) (node (lf 114912724033677) (lf 8412697187890150195264) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 882806691430170636) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 50031738707987) (lf 1117009264881107028) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 7822320306140008218676) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107586627) (lf 8486457149184428113996) (lf 6107586627) (lf 6107586627)) (node (lf 2023655) (lf 999900282278887444) (lf 2023655) (lf 2023655))) (node (node (lf 2886000675) (lf 864791188308672540) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 7822284278442500816950) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 792718202718519322) (lf 3293473) (lf 3293473)))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 855768597501820954) (lf 90117)) (node (lf 11476983971) (lf 1026920777309929500) (lf 11476983971) (lf 11476983971)) (node (lf 12953575609) (lf 8855301946572114755638) (lf 12953575609) (lf 12953575609)) (node (lf 12913288357932669026334) (lf 9150666047623862812768) (lf 12913288357932669026334) (lf 12913288357932669026334))) (node (node (lf 352267) (lf 119855827861532) (lf 7305793452179133595690) (lf 352267)) (node (lf 129204227498147) (lf 1117019159478976540) (lf 129204227498147) (lf 129204227498147)) (node (lf 15503843527) (lf 9371810782835944980538) (lf 15503843527) (lf 15503843527)) (node (lf 15504007367) (lf 855785093397463048) (lf 15504007367) (lf 15504007367))) (node (node (lf 14027202705) (lf 981886982677020730) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 8412697176895033917484) (lf 12953460881) (lf 12953460881)) (node (lf 114362968211596) (lf 8412724209487914467392) (lf 114362968211596) (lf 114362968211596)) (node (lf 110621361574202983892762670) (lf 7231979437793722482700) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 120409073868947) (lf 1035947767908483083) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 8633977045384704884788) (lf 16711688377) (lf 16711688377)) (node (lf 14295916691) (lf 9150566957436944203852) (lf 14295916691) (lf 14295916691)) (node (lf 991350) (lf 855765298966937620) (lf 991350) (lf 991350)))) (node (node (node (lf 1597575) (lf 3350935) (lf 936849888300892192) (lf 1597575)) (node (lf 15369281699) (lf 1008911876090232860) (lf 15369281699) (lf 15369281699)) (node (lf 13624713411) (lf 8486421108292781178934) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 9372063014101892137072) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552868493) (lf 954857688331354156) (lf 1071964475802632260) (lf 112711552868493)) (node (lf 24741830492172) (lf 9150395803058917769260) (lf 24741830492172) (lf 24741830492172)) (node (lf 110514274869385) (lf 8265096210403906191418) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892581) (lf 891787498916200456) (lf 1892581) (lf 1892581))) (node (node (lf 1946329107) (lf 954868679756480523) (lf 1946329107) (lf 1946329107)) (node (lf 12148170899) (lf 9150620983040286703660) (lf 12148170899) (lf 12148170899)) (node (lf 13893198023) (lf 8265060189303468556360) (lf 13893198023) (lf 13893198023)) (node (lf 9372026984762366017710) (lf 6272586620770541846548) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 2214846491) (lf 1035953265466703883) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276699) (lf 8634031088580233429044) (lf 105015911276699) (lf 105015911276699)) (node (lf 14295908548) (lf 8855419056655101018196) (lf 14295908548) (lf 14295908548)) (node (lf 140204243140798) (lf 6272613643467817746454) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 792723700276658212) (lf 2483200005)) (node (lf 11745419427) (lf 954875276826345500) (lf 11745419427) (lf 11745419427)) (node (lf 55531042021381) (lf 8855419040162426601526) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709957996704) (lf 7674512142180183867400) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1433745) (lf 918833289358835764) (lf 8781532989073698357310) (lf 1433745)) (node (lf 3154468903) (lf 9371783753541599313964) (lf 3154468903) (lf 3154468903)) (node (lf 99740291179273090748661770) (lf 8855473085556978401338) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2040009) (lf 7305577262904345001996) (lf 2040009) (lf 2040009))) (node (node (lf 116560313360516) (lf 954873081494143048) (lf 116560313360516) (lf 116560313360516)) (node (lf 12148170901) (lf 8855256909476329340980) (lf 12148170901) (lf 12148170901)) (node (lf 101553901350691461298454544) (lf 8486484168583169130568) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974947) (lf 6493992585651732906004) (lf 974947) (lf 974947))) (node (node (lf 14966579355) (lf 1144050654123114616) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956087) (lf 9371954894725486215220) (lf 69823350956087) (lf 69823350956087)) (node (lf 135254830006422) (lf 9150621005030519259220) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260681) (lf 7305793441184017317910) (lf 3260681) (lf 3260681)))) (node (node (node (lf 188423) (lf 3219847) (lf 999900283486847014) (lf 188423)) (node (lf 1450149) (lf 1035947767908483100) (lf 1450149) (lf 1450149)) (node (lf 8412670172896167502018) (lf 9371981917422762115126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8634112179769926238370) (lf 828750301493461000) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 5435957261) (lf 900819990092513334) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959783715651750) (lf 9150485875051465343020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388921925) (lf 8412634137495366893632) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 6272613637970259607564) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5972959253) (lf 1080976069815566412) (lf 5972959253) (lf 5972959253)) (node (lf 135802102669463) (lf 7527136372163099492404) (lf 135802102669463) (lf 135802102669463)) (node (lf 132506252353681) (lf 8634112164368642523208) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147495) (lf 828759098391920660) (lf 8121147495) (lf 8121147495))) (node (node (lf 123708011454623) (lf 918833285130780700) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200551866543) (lf 7379535399074901999670) (lf 140200551866543) (lf 140200551866543)) (node (lf 51683154083866) (lf 9371972930014716657754) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277079) (lf 7453223280784909303834) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286731) (lf 3326247) (lf 909811793030365210) (lf 286731)) (node (lf 15235113123) (lf 1116992771199516700) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 7822320307239519846454) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101321435) (lf 9371981942711529554020) (lf 15101321435) (lf 15101321435))) (node (node (lf 1400971) (lf 128652189450268) (lf 1071957878195994672) (lf 1400971)) (node (lf 6862972516324592599178) (lf 1117024657037197340) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 8265042167208377647162) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 101164197281800) (lf 16040911015) (lf 16040911015))) (node (node (lf 1812127763) (lf 1053944576715079738) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 9150566939844758159404) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376005711) (lf 8486529200181396406336) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 5903633724897170210836) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 981886983751221386) (lf 1080983766665396314) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 32439015923739) (lf 7822338320538517733428) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569923) (lf 8486529206778466173004) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 8781532965983954173972) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7305793446681575456800) (lf 1335443)) (node (lf 15369347237) (lf 1116998268757737500) (lf 15369347237) (lf 15369347237)) (node (lf 14161600707) (lf 9371864823832450269238) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018385) (lf 630578720528236552) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918828891447050372) (lf 1035922479140667403) (lf 1071965575314260038) (lf 918828891447050372)) (node (lf 97318390292621) (lf 7822239236948668891180) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455598217) (lf 9150539925943575281722) (lf 114912455598217) (lf 114912455598217)) (node (lf 16711999689) (lf 999873890375893000) (lf 16711999689) (lf 16711999689))) (node (node (lf 3557007381) (lf 1080969472745799744) (lf 3557007381) (lf 3557007381)) (node (lf 12550824099) (lf 9150666019036560490540) (lf 12550824099) (lf 12550824099)) (node (lf 16040714439) (lf 8855355999663247949896) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 693635712381304852) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 2080595991) (lf 1080990361923141643) (lf 2080595991) (lf 2080595991)) (node (lf 1581243) (lf 8265123228703135580212) (lf 1581243) (lf 1581243)) (node (lf 14295793812) (lf 8486511196778003169364) (lf 14295793812) (lf 14295793812)) (node (lf 3187075) (lf 738672808166719510) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 3162463) (lf 855774095059959844) (lf 10000343173)) (node (lf 15503581351) (lf 1117004865827602460) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289283) (lf 8634085132875273601078) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 5903633718300100444168) (lf 7181475939) (lf 7181475939))) (node (node (lf 1695883) (lf 1035926877187244043) (lf 936853182003937342) (lf 1695883)) (node (lf 7449468967) (lf 8043645201829859950636) (lf 7449468967) (lf 7449468967)) (node (lf 129206509478091) (lf 9371999934020294885434) (lf 129206509478091) (lf 129206509478091)) (node (lf 60480320979018) (lf 8191020978444014092300) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 100615985488019) (lf 1008916277022687304) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148056213) (lf 7379535397975390371892) (lf 12148056213) (lf 12148056213)) (node (lf 123709085573321) (lf 9371927884122838220872) (lf 123709085573321) (lf 123709085573321)) (node (lf 811059) (lf 6272640663966070390804) (lf 811059) (lf 811059))) (node (node (lf 8191210140627843104918) (lf 918828887084204060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 9150611980239078457396) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510288981) (lf 9150666041026793046100) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 999881586957287446) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 94560953008139) (lf 8781532975879558823974) (lf 1237127)) (node (lf 1515697) (lf 1026943867054456860) (lf 1515697) (lf 1515697)) (node (lf 8412670172895966150788) (lf 9150666024534118629430) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 55531914428452) (lf 8781370829800298774536) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 3288604689) (lf 1008906381418037302) (lf 3288604689) (lf 3288604689)) (node (lf 35737416605713) (lf 8486421102795223040044) (lf 35737416605713) (lf 35737416605713)) (node (lf 43985633099844) (lf 8265096213702441074752) (lf 43985633099844) (lf 43985633099844)) (node (lf 62129856929871) (lf 738667310608580620) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1269787) (lf 1008922871206674439) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 8412580087702768582708) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8855446076609906966672) (lf 8855491107652069310536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7986798647) (lf 8781442893991406600212) (lf 7986798647) (lf 7986798647))) (node (node (lf 123158188531870) (lf 1026919677798285340) (lf 123158188531870) (lf 123158188531870)) (node (lf 7084410014100092207262) (lf 8412553067204515938358) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 122610245066907) (lf 8855491117547673960538) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 7453232287984164061210) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 828753601639006240) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 954865381221548060) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953460897) (lf 8486403093894271664182) (lf 12953460897) (lf 12953460897)) (node (lf 17114603743) (lf 9372026978707803340900) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740957888517) (lf 136347495137291) (lf 891817192172601406) (lf 24740957888517)) (node (lf 8633913991695749628042) (lf 7379508371979579588652) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964745) (lf 8855337977568157040698) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 7305766411889671651336) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161191059) (lf 1116994970222805003) (lf 14161191059) (lf 14161191059)) (node (lf 3557187619) (lf 8634085127377715462188) (lf 3557187619) (lf 3557187619)) (node (lf 7449731147) (lf 9371972915721065496640) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 828744804740546580) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 15944730714125) (lf 1026943869671735392) (lf 15944730714125) (lf 15944730714125)) (node (lf 32438948806682) (lf 8633995059783214399540) (lf 32438948806682) (lf 32438948806682)) (node (lf 48933972369429) (lf 9371972922318135263308) (lf 48933972369429) (lf 48933972369429)) (node (lf 69826907979838) (lf 936830092259754004) (lf 69826907979838) (lf 69826907979838)))) (node (node (node (lf 1089541) (lf 3293511) (lf 7674755349754201849888) (lf 1089541)) (node (lf 125905692565637) (lf 981894675969933340) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613893) (lf 8486457137089800208438) (lf 1613893) (lf 1613893)) (node (lf 53332622901328) (lf 6051198663690790535176) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 385035) (lf 1116987274648551468) (lf 999913478834339920) (lf 385035)) (node (lf 11879686285) (lf 8633895976193365557292) (lf 11879686285) (lf 11879686285)) (node (lf 1663051) (lf 9150566947541339553850) (lf 1663051) (lf 1663051)) (node (lf 16175112393) (lf 5903624713299868942348) (lf 16175112393) (lf 16175112393))) (node (node (lf 46732801122309) (lf 1144019866924613643) (lf 46732801122309) (lf 46732801122309)) (node (lf 29140480991253) (lf 7379517383576880857140) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 8412670170690432434248) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584202800) (lf 6272613642368306118676) (lf 7584202800) (lf 7584202800))) (node (node (lf 6375596055) (lf 1144040758250029158) (lf 6375596055) (lf 6375596055)) (node (lf 1581229) (lf 8855419039062914973748) (lf 1581229) (lf 1581229)) (node (lf 16577716423) (lf 9371954912317672259668) (lf 16577716423) (lf 16577716423)) (node (lf 3260675) (lf 765694405930991638) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 1368229) (lf 1026937269984591900) (lf 1368229) (lf 1368229)) (node (lf 125907840344261) (lf 8486529194683838267446) (lf 125907840344261) (lf 125907840344261)) (node (lf 15772459235) (lf 828744803935240200) (lf 15772459235) (lf 15772459235))) (node (node (lf 1433759) (lf 1116991671687872519) (lf 891820484265033796) (lf 1433759)) (node (lf 12819243183) (lf 9371810775139363586092) (lf 12819243183) (lf 12819243183)) (node (lf 129207314800843) (lf 7822320312737077985344) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 5903651734897633214476) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 819742003734659206) (lf 1035937872303685643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638307581975) (lf 8264979113515059462196) (lf 34638307581975) (lf 34638307581975)) (node (lf 132505178579145) (lf 8855446071655795523656) (lf 132505178579145) (lf 132505178579145)) (node (lf 2023635) (lf 7231871355800711905300) (lf 2023635) (lf 2023635))) (node (node (lf 4362346525) (lf 1035922479140667420) (lf 4362346525) (lf 4362346525)) (node (lf 106115691372719) (lf 9371981916323250487348) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526963769417) (lf 8634085152666482901082) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162383) (lf 6272613645666841002010) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9740205138888510980100) (lf 100064886702108) (lf 792726998811541546) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1117015860944044060) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 7822284280641524072506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 125909316706469) (lf 738665111585325064) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715085) (lf 1053942377691824182) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 8043735273822407524396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 114912724082885) (lf 9150539929242110165056) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856897071) (lf 765688908372852748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 50029725442067) (lf 1035944471588290644) (lf 50029725442067) (lf 50029725442067)) (node (lf 9076653869361651826838) (lf 9150449850652492824628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6107603027) (lf 9372026963314640552008) (lf 6107603027) (lf 6107603027)) (node (lf 17114783975) (lf 909828289731313684) (lf 17114783975) (lf 17114783975))) (node (node (lf 1335331) (lf 1116991671687872540) (lf 1335331) (lf 1335331)) (node (lf 9371810785588483047582) (lf 9371783759039157452854) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122060489179290) (lf 8486529217773582450784) (lf 122060489179290) (lf 122060489179290)) (node (lf 3178785) (lf 7453250302382673575962) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 792721501253402656) (lf 1335429)) (node (lf 10773132750418740527108) (lf 1144016568389681180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4765294659) (lf 9371846809433940754486) (lf 4765294659) (lf 4765294659)) (node (lf 14967070927) (lf 9150666050922397696102) (lf 14967070927) (lf 14967070927))) (node (node (lf 81000833945388945089052676) (lf 819749699509993516) (lf 891820490707484740) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 8412526040109193527340) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 8855355991966666555450) (lf 48933703852041) (lf 48933703852041)) (node (lf 9076870067985174806694) (lf 7674728314962298044424) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 12013756563) (lf 1144016569262653498) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 8634103141776224976940) (lf 3959840787) (lf 3959840787)) (node (lf 14027448523) (lf 9150666030031676768320) (lf 14027448523) (lf 14027448523)) (node (lf 140203773485231) (lf 675621313871790100) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 17594132414476) (lf 1117015860944044039) (lf 17594132414476) (lf 17594132414476)) (node (lf 12550824107) (lf 8043735278220454035508) (lf 12550824107) (lf 12550824107)) (node (lf 396363501956268052) (lf 9150666036628746534988) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 140204310257855) (lf 6272586621870053474326) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 4630585349) (lf 3293515) (lf 828753601907441700) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 1053952271081603100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025113761) (lf 7010429355525432049672) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81605370723245044590002182) (lf 837768496066019380) (lf 7305793463174249873470) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 7379535393577343860780) (lf 3288719403) (lf 3288719403)) (node (lf 58829979623499) (lf 9150593969139103825978) (lf 58829979623499) (lf 58829979623499)) (node (lf 1876169) (lf 6493920523659648335884) (lf 1876169) (lf 1876169))) (node (node (lf 116558232961156) (lf 918844284475113544) (lf 116558232961156) (lf 116558232961156)) (node (lf 3557064724) (lf 8264961099116549947444) (lf 3557064724) (lf 3557064724)) (node (lf 62128917192721) (lf 9150539933640156676168) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194289) (lf 7453205263087864905748) (lf 16175194289) (lf 16175194289))) (node (node (lf 12819112095) (lf 1117024658043895920) (lf 12819112095) (lf 12819112095)) (node (lf 35738356244535) (lf 8486511179185817124916) (lf 35738356244535) (lf 35738356244535)) (node (lf 135254830104774) (lf 9150611997831264501844) (lf 135254830104774) (lf 135254830104774)) (node (lf 3350935) (lf 936849887629803542) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 891813892429758502) (lf 13221798021)) (node (lf 1515687) (lf 1117009263874179100) (lf 1515687) (lf 1515687)) (node (lf 125908377247941) (lf 9371972910223507357750) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007363) (lf 8781325793804024987656) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187857) (lf 1144013269854748679) (lf 999907975236354118) (lf 1187857)) (node (lf 16040452267) (lf 8265042159511796252716) (lf 16040452267) (lf 16040452267)) (node (lf 8634058124478226456714) (lf 8486403099391829803072) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 130857656139978) (lf 828747003226963980) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 2214780937) (lf 1117002667811340360) (lf 2214780937) (lf 2214780937)) (node (lf 101717107957911) (lf 8855274923874838855732) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579089) (lf 8634103157169387765832) (lf 132505178579089) (lf 132505178579089)) (node (lf 1728691) (lf 6494019607249497178132) (lf 1728691) (lf 1728691))) (node (node (lf 4362346513) (lf 819754091852234780) (lf 4362346513) (lf 4362346513)) (node (lf 140200686117023) (lf 9150666023434607001652) (lf 140200686117023) (lf 140200686117023)) (node (lf 1794139) (lf 8486529214475047567450) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 720660608680460314) (lf 3293455) (lf 3293455)))) (node (node (node (lf 900799099506311300) (lf 109960223064092) (lf 7231979454286396899370) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 1117018059967332380) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893181639) (lf 8486367067296275890234) (lf 13893181639) (lf 13893181639)) (node (lf 61029808136231) (lf 8781397851398063046664) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879456905) (lf 1116992772475125814) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607919) (lf 8634031084182186917932) (lf 132504104607919) (lf 132504104607919)) (node (lf 114362968260804) (lf 8486484164185122619456) (lf 114362968260804) (lf 114362968260804)) (node (lf 69826438291503) (lf 909828289194442764) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 85231410240267290920763402) (lf 1117009263874179083) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 8043681235024925491252) (lf 12953526455) (lf 12953526455)) (node (lf 6107586579) (lf 8634031101774372962380) (lf 6107586579) (lf 6107586579)) (node (lf 16577781943) (lf 1071957876316946452) (lf 16577781943) (lf 16577781943))) (node (node (lf 11208532131) (lf 900819985864507420) (lf 11208532131) (lf 11208532131)) (node (lf 4362584112) (lf 8043645207327418089526) (lf 4362584112) (lf 4362584112)) (node (lf 53332690034767) (lf 9371972933313251541088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326241) (lf 855785094605422618) (lf 3326241) (lf 3326241)))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 7453376403172240179226) (lf 286725)) (node (lf 12013854883) (lf 1035927976698888220) (lf 12013854883) (lf 12013854883)) (node (lf 12953575601) (lf 9150449851752004452406) (lf 12953575601) (lf 12953575601)) (node (lf 105785658228184424664121374) (lf 9372063005305799114848) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 614411) (lf 119856096296988) (lf 8781532978078582079530) (lf 614411)) (node (lf 129205167038635) (lf 1144040757645852700) (lf 129205167038635) (lf 129205167038635)) (node (lf 8486430125394151096454) (lf 7527172404258653405242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504007335) (lf 882806691161735176) (lf 15504007335) (lf 15504007335))) (node (node (lf 7674638256168252833928) (lf 1008908580441292858) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16174817457) (lf 8486484153190006341676) (lf 16174817457) (lf 16174817457)) (node (lf 1695823) (lf 8855446067257749012544) (lf 1695823) (lf 1695823)) (node (lf 132507192090855) (lf 855760900920426508) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 837756402512576650) (lf 1035947770391609434) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1116998273120780468) (lf 8855337974269622157364) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1794259) (lf 8412724216084984234060) (lf 1794259) (lf 1794259)) (node (lf 8121139288) (lf 8781505944386189901844) (lf 8121139288) (lf 8121139288)))) (node (node (node (lf 1204363) (lf 3178821) (lf 101165807894560) (lf 1204363)) (node (lf 125905692565667) (lf 1026926274868150300) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 8633995060882726027318) (lf 14161584323) (lf 14161584323)) (node (lf 17114587295) (lf 5460866824533992112136) (lf 17114587295) (lf 17114587295))) (node (node (lf 774698310208405636) (lf 981879286095626284) (lf 936857586492899398) (lf 774698310208405636)) (node (lf 26391299260428) (lf 9371756731943835041836) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027399367) (lf 8412670162993851039802) (lf 14027399367) (lf 14027399367)) (node (lf 16712081639) (lf 8781541966586139164680) (lf 16712081639) (lf 16712081639))) (node (node (lf 29139004465171) (lf 954868683447631936) (lf 29139004465171) (lf 29139004465171)) (node (lf 12550856883) (lf 9371981911925203976236) (lf 12550856883) (lf 12550856883)) (node (lf 14966972619) (lf 8412634141893413404744) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 6493947549655459119124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214846487) (lf 1080989262411497483) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 8855392017465150701620) (lf 105015911211163) (lf 105015911211163)) (node (lf 14295908500) (lf 9150566961834990714964) (lf 14295908500) (lf 14295908500)) (node (lf 140203706269886) (lf 828750302432985110) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 4630683653) (lf 3260753) (lf 101166076330020) (lf 4630683653)) (node (lf 12282290339) (lf 1026932871938015260) (lf 12282290339) (lf 12282290339)) (node (lf 97926090784102505085681668) (lf 9150566945342316298294) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101198496) (lf 666607517547266056) (lf 15101198496) (lf 15101198496))) (node (node (lf 1695889) (lf 954862086109429812) (lf 7674737351848366751806) (lf 1695889)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 99740291233317385855918090) (lf 9150620990736868098106) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117024664420122824) (lf 7453151215494289850380) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1237015) (lf 981894679258415176) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9150404814656219037748) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912858317001) (lf 8634058121173113978952) (lf 114912858317001) (lf 114912858317001)) (node (lf 974931) (lf 828752501322055700) (lf 974931) (lf 974931))) (node (node (lf 12819095703) (lf 810742494416699420) (lf 12819095703) (lf 12819095703)) (node (lf 69823350956079) (lf 8486529193584326639668) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108007568218308758) (lf 9371981933915436531796) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3326217) (lf 882787996242837526) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 100064886702087) (lf 1071957877524906022) (lf 319495)) (node (lf 12416491657) (lf 1080983764853276700) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 8855491097756464660534) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 7305631303900850290696) (lf 1876069) (lf 1876069))) (node (node (lf 2214731785) (lf 918834388870463542) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 9371846803936382615596) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 8633995066380284166208) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 828750301761896460) (lf 1957999) (lf 1957999))) (node (node (lf 5972860937) (lf 1080976070084001868) (lf 5972860937) (lf 5972860937)) (node (lf 105015642841239) (lf 7822284277342989189172) (lf 105015642841239) (lf 105015642841239)) (node (lf 8855446076609906966728) (lf 8855473093253559795784) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8121147447) (lf 7010555462912068419604) (lf 8121147447) (lf 8121147447))) (node (node (lf 123708011454609) (lf 954862082686615580) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866527) (lf 7527109351664846848054) (lf 140200551866527) (lf 140200551866527)) (node (lf 51683154018330) (lf 8855473103149164445786) (lf 51683154018330) (lf 51683154018330)) (node (lf 3326231) (lf 738675007189975066) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548875) (lf 3162411) (lf 936833390794637338) (lf 548875)) (node (lf 8338730055520019054755) (lf 1144014369366392860) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 8043681236124437119030) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 9150639028225121796196) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1663115) (lf 131948911755275) (lf 7231979457584931782704) (lf 1663115)) (node (lf 8633859947400709554314) (lf 1144050653250650140) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 8412616119798322495546) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 999900281473581064) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 1080966174210916410) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 9371927868729675431980) (lf 1466419) (lf 1466419)) (node (lf 7449747535) (lf 8634103152771341254720) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 6051207677487115059220) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 8043618172539877081226) (lf 1117012562409111563) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34088820293674) (lf 8265060178308352278580) (lf 34088820293674) (lf 34088820293674)) (node (lf 14698569875) (lf 8634103159368411021388) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 891794095985967124) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597587) (lf 3211591) (lf 882793493800976416) (lf 1597587)) (node (lf 12148056197) (lf 1144019866924613660) (lf 12148056197) (lf 12148056197)) (node (lf 15235342531) (lf 8043735279319965663286) (lf 15235342531) (lf 15235342531)) (node (lf 53332690018337) (lf 5534689829625983565832) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 139275) (lf 1053936879865249836) (lf 936859785516154954) (lf 139275)) (node (lf 11611234469) (lf 8043600165833586163756) (lf 11611234469) (lf 11611234469)) (node (lf 13490495625) (lf 9371900854828492554298) (lf 13490495625) (lf 13490495625)) (node (lf 2040039) (lf 1071931485487562760) (lf 2040039) (lf 2040039))) (node (node (lf 5704491029) (lf 1116998269764829248) (lf 5704491029) (lf 5704491029)) (node (lf 12550824083) (lf 9372062976718496792620) (lf 12550824083) (lf 12550824083)) (node (lf 16040845519) (lf 9150503904843137646664) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 8781343814799604269076) (lf 1974385) (lf 1974385))) (node (node (lf 4228112411) (lf 1117019160485757030) (lf 4228112411) (lf 4228112411)) (node (lf 1532085) (lf 8412697181293080428596) (lf 1532085) (lf 1532085)) (node (lf 14967005383) (lf 8634085149367948017748) (lf 14967005383) (lf 14967005383)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 8781532974780047196196) (lf 11074084997)) (node (lf 15503646887) (lf 1144026463994478620) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311491) (lf 8855446061760190873654) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 6051207670890045292552) (lf 6778806339) (lf 6778806339))) (node (node (lf 1302663) (lf 1053941277911760948) (lf 8781587032269226901566) (lf 1302663)) (node (lf 7449600047) (lf 8412580083304722071596) (lf 7449600047) (lf 7449600047)) (node (lf 120410282221763) (lf 9150666026733141884986) (lf 120410282221763) (lf 120410282221763)) (node (lf 60480320978986) (lf 8781316788803793485836) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 10671546515) (lf 1026930672914726919) (lf 10671546515) (lf 10671546515)) (node (lf 828761849185206420) (lf 7527109350565335220276) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 132505178595529) (lf 8412724213885960978504) (lf 132505178595529) (lf 132505178595529)) (node (lf 679987) (lf 6494001592850987663380) (lf 679987) (lf 679987))) (node (node (lf 1318945) (lf 954857684640038940) (lf 1318945) (lf 1318945)) (node (lf 96114251522628260181950494) (lf 9371972909123995729972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 66526426865737) (lf 9372062998708729348180) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 1071939182068957206) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 94567328481308) (lf 8781541983078813581350) (lf 1368199)) (node (lf 1450121) (lf 1035951066443415580) (lf 1450121) (lf 1450121)) (node (lf 8412670172896167501956) (lf 9372062982216054931510) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6778552356) (lf 6272631650169745866760) (lf 6778552356) (lf 6778552356))) (node (node (lf 5436088337) (lf 1035927978913873974) (lf 5436088337) (lf 5436088337)) (node (lf 62126769446957) (lf 8633995055385167888428) (lf 62126769446957) (lf 62126769446957)) (node (lf 43985633099788) (lf 8412670166292385923136) (lf 43985633099788) (lf 43985633099788)) (node (lf 62129856929839) (lf 828753600296828940) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 32437673631771) (lf 1008922873824018516) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925158) (lf 8486367063997741006900) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855446076609906933904) (lf 9150639012831959007304) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 17114800375) (lf 855785094202769428) (lf 17114800375) (lf 17114800375))) (node (node (lf 1008911880453079184) (lf 1035926877187244060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751548590) (lf 8486340043499488362550) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 122610245001371) (lf 9150639022727563657306) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 828755800259641370) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1106053) (lf 3309867) (lf 747685504979615776) (lf 1106053)) (node (lf 55528894341157) (lf 981886979388424220) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115288670369) (lf 8633977046484216512566) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 9372063007504822370404) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143932933) (lf 136348770959388) (lf 936853188446388286) (lf 42333143932933)) (node (lf 1417261) (lf 7527082324569524437036) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 9150485882748046737466) (lf 48933703852101) (lf 48933703852101)) (node (lf 135805726941383) (lf 7674701293364533772296) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10403111059) (lf 1116994971498381370) (lf 10403111059) (lf 10403111059)) (node (lf 3557187603) (lf 9150593961442522431532) (lf 3557187603) (lf 3557187603)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994831) (lf 7010438369321756573716) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143888187405) (lf 1035951068658057312) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325107) (lf 8855355988668131672116) (lf 12819325107) (lf 12819325107)) (node (lf 48933972254741) (lf 9150621000632472748108) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826371108926) (lf 999880487445659668) (lf 69826371108926) (lf 69826371108926)))) (node (node (node (lf 872488965) (lf 3342663) (lf 909815091565248544) (lf 872488965)) (node (lf 125906229436549) (lf 1008916274136809500) (lf 125906229436549) (lf 125906229436549)) (node (lf 55530505150531) (lf 8634031089679745056822) (lf 55530505150531) (lf 55530505150531)) (node (lf 53332622901280) (lf 6124985639985762959368) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 647179) (lf 1116987274916986924) (lf 1071971072872398928) (lf 647179)) (node (lf 11611185293) (lf 8855256905078282829868) (lf 11611185293) (lf 11611185293)) (node (lf 50033081294923) (lf 9371927876426256826426) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974501) (lf 6051198665889813790732) (lf 1974501) (lf 1974501))) (node (node (lf 117110136283283) (lf 1144019867797536832) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557179428) (lf 7527091336166825705524) (lf 3557179428) (lf 3557179428)) (node (lf 62128917192781) (lf 8486457146985404858440) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129789599792) (lf 6493974571253223391252) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 6375858207) (lf 1144040757645852683) (lf 6375858207) (lf 6375858207)) (node (lf 1482925) (lf 9150566944242804670516) (lf 1482925) (lf 1482925)) (node (lf 14966907031) (lf 8486529211176512684116) (lf 14966907031) (lf 14966907031)) (node (lf 3293443) (lf 7305703369191469744150) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3342687) (lf 828759099599880230) (lf 13221601413)) (node (lf 12416589991) (lf 1035944469373550620) (lf 12416589991) (lf 12416589991)) (node (lf 112713432342661) (lf 8634103147273783115830) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369789635) (lf 7305586267904576503816) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695903) (lf 1116991672695062580) (lf 936856480538820676) (lf 1695903)) (node (lf 16040468655) (lf 7527172396562072010796) (lf 16040468655) (lf 16040468655)) (node (lf 129207314768067) (lf 8043681241621995257920) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 6051225687487578062860) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 2214780949) (lf 1053952273028038728) (lf 2214780949) (lf 2214780949)) (node (lf 65425170161703) (lf 8412553066105004310580) (lf 65425170161703) (lf 65425170161703)) (node (lf 114912724066449) (lf 9150593976835685220424) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023603) (lf 7453232284685629177876) (lf 2023603) (lf 2023603))) (node (node (lf 6509830173) (lf 1053936877918584860) (lf 6509830173) (lf 6509830173)) (node (lf 106115691372703) (lf 8855491096656953032756) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510288969) (lf 8855446081551400173658) (lf 6510288969) (lf 6510288969)) (node (lf 3211535) (lf 6493974574551758274586) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9731907717) (lf 102263641554972) (lf 936849888971980842) (lf 9731907717)) (node (lf 58827831877675) (lf 1144037459110920220) (lf 58827831877675) (lf 58827831877675)) (node (lf 12027736542807803314182) (lf 8043645209526441345082) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369543845) (lf 8781388844198808289288) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456909) (lf 1080963975187660854) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 8265096202707324796972) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724082829) (lf 9371900858127027437632) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 792710506137124876) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 50031738724379) (lf 1035944469373550603) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 9371810779537410097204) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5704933443) (lf 9372062992111659581512) (lf 5704933443) (lf 5704933443)) (node (lf 2089207) (lf 936849887495585812) (lf 2089207) (lf 2089207))) (node (node (lf 2617548835) (lf 1144013269854748700) (lf 2617548835) (lf 2617548835)) (node (lf 9371806279240076607646) (lf 7379562420672666271798) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410617757850) (lf 8634103170363527299168) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211553) (lf 7674611231267590848538) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1597573) (lf 3244351) (lf 855785095008075808) (lf 1597573)) (node (lf 10773348923200854310916) (lf 900825483422728220) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 7822338321638029361206) (lf 5033730115) (lf 5033730115)) (node (lf 17114587355) (lf 9372063008604333998182) (lf 17114587355) (lf 17114587355))) (node (node (lf 81000834017446539126980612) (lf 900814488306286599) (lf 909834889216999492) (lf 81000834017446539126980612)) (node (lf 26941055082509) (lf 8486313016404165951532) (lf 26941055082509) (lf 26941055082509)) (node (lf 396360752573235208) (lf 9150503897146556252218) (lf 396360752573235208) (lf 396360752573235208)) (node (lf 16175128805) (lf 882780299661443080) (lf 16175128805) (lf 16175128805))) (node (node (lf 14161240211) (lf 900825487650652224) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 9150611975841031946284) (lf 12282405043) (lf 12282405043)) (node (lf 14027448519) (lf 9372062987713613070400) (lf 14027448519) (lf 14027448519)) (node (lf 140203773452495) (lf 8781325800401094754324) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15944663597068) (lf 1117015861950873696) (lf 15944663597068) (lf 15944663597068)) (node (lf 12550824091) (lf 8265096207105371308084) (lf 12550824091) (lf 12550824091)) (node (lf 46734747664404) (lf 9372062994310682837068) (lf 46734747664404) (lf 46734747664404)) (node (lf 140203773386943) (lf 828747003898052630) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1409392645) (lf 3342667) (lf 8781397866791225835556) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 1080973869248479260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55531042054213) (lf 8265123229802647207990) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101313232) (lf 7231790284410349322248) (lf 15101313232) (lf 15101313232))) (node (node (lf 1187979) (lf 864790088797028363) (lf 7453367415764194721854) (lf 1187979)) (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 58829979639883) (lf 9371954898024021098554) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712081609) (lf 828743704692031500) (lf 16712081609) (lf 16712081609))) (node (node (lf 116560313360530) (lf 954873077803057159) (lf 116560313360530) (lf 116560313360530)) (node (lf 12416622771) (lf 8412535051706494795828) (lf 12416622771) (lf 12416622771)) (node (lf 101553310987325458780586000) (lf 9371900862525073948744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132507191877809) (lf 720657310145576980) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14966595743) (lf 1117024658312331376) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244527) (lf 8634085131775761973300) (lf 35738356244527) (lf 35738356244527)) (node (lf 122059885166742) (lf 9371972926716181774420) (lf 122059885166742) (lf 122059885166742)) (node (lf 3178761) (lf 101165136805910) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 909828290939273254) (lf 7231862348606289805445)) (node (lf 1368201) (lf 1144030862041055260) (lf 1368201) (lf 1368201)) (node (lf 117111747289221) (lf 8634112154473037873206) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007331) (lf 5903651732698609958920) (lf 15504007331) (lf 15504007331))) (node (node (lf 1140957193) (lf 1144013269854748683) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 8412616112101741101100) (lf 12819226791) (lf 12819226791)) (node (lf 8634058123378647646346) (lf 8855337980866691924032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 130857656139946) (lf 7010456379322219577356) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 5972959255) (lf 1117002668079775816) (lf 5972959255) (lf 5972959255)) (node (lf 105015777091751) (lf 9150422829054728552500) (lf 105015777091751) (lf 105015777091751)) (node (lf 132506252353737) (lf 8855464086054305038408) (lf 132506252353737) (lf 132506252353737)) (node (lf 135255098540210) (lf 828755799856988180) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 6510092321) (lf 837768490630152220) (lf 6510092321) (lf 6510092321)) (node (lf 105015911309487) (lf 9372026952319524274228) (lf 105015911309487) (lf 105015911309487)) (node (lf 52232909840411) (lf 8634103167064992415834) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 6272631660065350516762) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138699) (lf 109960491499548) (lf 7453340383171314171946) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 1144039658134208540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503794375) (lf 8633941019886220738618) (lf 15503794375) (lf 15503794375)) (node (lf 531485236082262086) (lf 6494019600652427411464) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 14026940553) (lf 1144014370239397942) (lf 14026940553) (lf 14026940553)) (node (lf 12953460909) (lf 9150539918246993887276) (lf 12953460909) (lf 12953460909)) (node (lf 936861435992506508) (lf 8855419045659984740416) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 110620845065368920025317422) (lf 936849886958714892) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 85232590831888008332066826) (lf 1117009265149542484) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 8265042163909842763828) (lf 16711622839) (lf 16711622839)) (node (lf 1745107) (lf 9150539935839179931724) (lf 1745107) (lf 1745107)) (node (lf 2023607) (lf 7231979442191768993812) (lf 2023607) (lf 2023607))) (node (node (lf 11476967587) (lf 918834384642424860) (lf 11476967587) (lf 11476967587)) (node (lf 4362584096) (lf 8265006136212335362102) (lf 4362584096) (lf 4362584096)) (node (lf 69825498701915) (lf 9150621011627589025888) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195173) (lf 909828290133966874) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 891797394520850458) (lf 548869)) (node (lf 15235080355) (lf 1053942375476805660) (lf 15235080355) (lf 15235080355)) (node (lf 12953575585) (lf 9371810780636921724982) (lf 12953575585) (lf 12953575585)) (node (lf 12913288357932668928030) (lf 8855473108646722584676) (lf 12913288357932668928030) (lf 12913288357932668928030))) (node (node (lf 1155211) (lf 125353654517788) (lf 8781587021274110623786) (lf 1155211)) (node (lf 129204361715875) (lf 1080992560946429980) (lf 129204361715875) (lf 129204361715875)) (node (lf 1646665) (lf 7822320309438543102010) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 891813890416492552) (lf 16577847527) (lf 16577847527))) (node (node (lf 1204243) (lf 1035930177937129530) (lf 1204243) (lf 1204243)) (node (lf 16174686353) (lf 8634058105779951190060) (lf 16174686353) (lf 16174686353)) (node (lf 5436465227) (lf 9150593972437638709312) (lf 5436465227) (lf 5436465227)) (node (lf 140203907735787) (lf 7674755338759085572108) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 981871590588432522) (lf 1053962168901124186) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1531963) (lf 9150485879449511854132) (lf 1531963) (lf 1531963)) (node (lf 1728707) (lf 8634085144969901506636) (lf 1728707) (lf 1728707)) (node (lf 991320) (lf 7453367392674450538516) (lf 991320) (lf 991320)))) (node (node (node (lf 1335435) (lf 3195205) (lf 999900283084193824) (lf 1335435)) (node (lf 125906229436579) (lf 1035933474257109020) (lf 125906229436579) (lf 125906229436579)) (node (lf 15235326147) (lf 8855355989767643299894) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 5682227753418909384712) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 918813498284261508) (lf 1008900880973791243) (lf 108863999901766) (lf 918813498284261508)) (node (lf 97318390292645) (lf 6863008545114027376684) (lf 97318390292645) (lf 97318390292645)) (node (lf 13490512009) (lf 8486457139288823463994) (lf 13490512009) (lf 13490512009)) (node (lf 16175128777) (lf 8781559980984648679432) (lf 16175128777) (lf 16175128777))) (node (node (lf 46731190509587) (lf 1035933476472012864) (lf 46731190509587) (lf 46731190509587)) (node (lf 12282388643) (lf 9150638997438796218412) (lf 12282388643) (lf 12282388643)) (node (lf 16040714443) (lf 8486421118188385828936) (lf 16040714443) (lf 16040714443)) (node (lf 9372026984762365821102) (lf 828747003763834900) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 4228128799) (lf 1117018061242564708) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 9150539922645040398388) (lf 102816351084699) (lf 102816351084699)) (node (lf 117112082825364) (lf 9371927890719907987540) (lf 117112082825364) (lf 117112082825364)) (node (lf 1148553160883421374) (lf 720658409657204758) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 1071957877390688292) (lf 4630814725)) (node (lf 15503515811) (lf 1035940071326973980) (lf 15503515811) (lf 15503515811)) (node (lf 97926681079912863791333380) (lf 8412724203990356328502) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859683) (lf 8191020976244990836744) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 954862086377865268) (lf 891817185730150462) (lf 1302667)) (node (lf 7449468971) (lf 7527136367765052981292) (lf 7449468971) (lf 7449468971)) (node (lf 99740291233317385788735498) (lf 9371981919621785370682) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 7674512144379207122956) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 1008916274136809479) (lf 3691241495) (lf 3691241495)) (node (lf 12416622741) (lf 9371765743541136310324) (lf 12416622741) (lf 12416622741)) (node (lf 123709085573325) (lf 8855419050058031251528) (lf 123709085573325) (lf 123709085573325)) (node (lf 974899) (lf 7231862348601457147924) (lf 974899) (lf 974899))) (node (node (lf 14966579351) (lf 819749693805658140) (lf 14966579351) (lf 14966579351)) (node (lf 69823350956063) (lf 8634103146174271488052) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332287332425) (lf 9150639019429028773972) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 891795195497594902) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 109960223064075) (lf 7231979452087373643814) (lf 581639)) (node (lf 1515685) (lf 1117012562409111580) (lf 1515685) (lf 1515685)) (node (lf 8412634141899923931268) (lf 9150639002936354357302) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6778798148) (lf 7674566185375712411656) (lf 6778798148) (lf 6778798148))) (node (node (lf 3288473609) (lf 954863185889493046) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 7822338316140471222316) (lf 35737416622125) (lf 35737416622125)) (node (lf 42336231399437) (lf 9150503900445091135552) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 7010483400919983849484) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5972959241) (lf 1117004867103031372) (lf 5972959241) (lf 5972959241)) (node (lf 105015642742935) (lf 8043645206227906461748) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265082710607389065360) (lf 9150620998433449492552) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 8523800679) (lf 7231916391796985692180) (lf 8523800679) (lf 8523800679))) (node (node (lf 105563922088080) (lf 981883680853491740) (lf 105563922088080) (lf 105563922088080)) (node (lf 140200551833775) (lf 7822257256844736544822) (lf 140200551833775) (lf 140200551833775)) (node (lf 50033282596890) (lf 9150621008329054142554) (lf 50033282596890) (lf 50033282596890)) (node (lf 3162395) (lf 6272640667264605274138) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 286739) (lf 3195179) (lf 1071941381092212762) (lf 286739)) (node (lf 1351717) (lf 864793387331960860) (lf 1351717) (lf 1351717)) (node (lf 12953526449) (lf 8265042165009354391606) (lf 12953526449) (lf 12953526449)) (node (lf 140202833862875) (lf 9371999957110039068772) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 1155085) (lf 136347495137287) (lf 855780692129726512) (lf 1155085)) (node (lf 8633913991695816810634) (lf 6715425585324827770924) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852103) (lf 8486403096093294919738) (lf 48933703852103) (lf 48933703852103)) (node (lf 15503777959) (lf 1071957875511640072) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403094675) (lf 1080966174479351866) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 5302214727) (lf 8855464081656258527296) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735759) (lf 6124994653782087483412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 18143888236565) (lf 1117012563684425818) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293658) (lf 8412634130898297126964) (lf 34088820293658) (lf 34088820293658)) (node (lf 1744981) (lf 8855464088253328293964) (lf 1744981) (lf 1744981)) (node (lf 69826908110942) (lf 7674755343157132083220) (lf 69826908110942) (lf 69826908110942)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7674737335355692335136) (lf 1597603)) (node (lf 15369412773) (lf 918844280247222300) (lf 15369412773) (lf 15369412773)) (node (lf 14161633475) (lf 8265096208204882935862) (lf 14161633475) (lf 14161633475)) (node (lf 53332689952801) (lf 5682263782215928414216) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 253969) (lf 1053936877918584843) (lf 1071967774337515594) (lf 253969)) (node (lf 95119232770189) (lf 8412535047308448284716) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 8265123232001670463546) (lf 14027399305) (lf 14027399305)) (node (lf 1892553) (lf 5534689831825006821388) (lf 1892553) (lf 1892553))) (node (node (lf 5704687637) (lf 1116998270033264704) (lf 5704687637) (lf 5704687637)) (node (lf 6863008549520194945170) (lf 6863008549512073887796) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1712209) (lf 8043735289215570313288) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 6051252713483388846100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6375596059) (lf 1117019159478976523) (lf 6375596059) (lf 6375596059)) (node (lf 1532077) (lf 8486484157588052852788) (lf 1532077) (lf 1532077)) (node (lf 14967005335) (lf 8855446078252865290324) (lf 14967005335) (lf 14967005335)) (node (lf 3227907) (lf 747680007421476886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221568645) (lf 3244383) (lf 828755801064947750) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 981901273039798300) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182403) (lf 9150593966940080570422) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 6124994647185017716744) (lf 7181492323) (lf 7181492323))) (node (node (lf 1433735) (lf 1053941278180196404) (lf 1071961172301512766) (lf 1433735)) (node (lf 11879702699) (lf 8633941012189639344172) (lf 11879702699) (lf 11879702699)) (node (lf 129206375243971) (lf 9372062984415078187066) (lf 129206375243971) (lf 129206375243971)) (node (lf 60480320782378) (lf 5682272791614206427148) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 12282159251) (lf 1026930672914726923) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 7822257255745224917044) (lf 1499191) (lf 1499191)) (node (lf 132506252353743) (lf 8486511190180933402696) (lf 132506252353743) (lf 132506252353743)) (node (lf 64877763379250) (lf 828753600833699860) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214846493) (lf 981879282806915100) (lf 2214846493) (lf 2214846493)) (node (lf 106115691405495) (lf 8634112153373526245428) (lf 106115691405495) (lf 106115691405495)) (node (lf 5973385289) (lf 8412724223781565628506) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 6051252716781923729434) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 98965106622492) (lf 8781559997477323096102) (lf 1630343)) (node (lf 1515657) (lf 1053965465221333020) (lf 1515657) (lf 1515657)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 15369789637) (lf 7305649318299359805448) (lf 15369789637) (lf 15369789637))) (node (node (lf 5436219409) (lf 1035927979182309430) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446929) (lf 9150503889449974857772) (lf 62126769446929) (lf 62126769446929)) (node (lf 42336164282380) (lf 8486457142587358347328) (lf 42336164282380) (lf 42336164282380)) (node (lf 69826572574823) (lf 828755799320117260) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 50029859676187) (lf 1008922871206674443) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651925142) (lf 8633941016587685855284) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8855446076609772716176) (lf 9371999941716876279880) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2040055) (lf 882806691967041556) (lf 2040055) (lf 2040055))) (node (node (lf 1008911880453079184) (lf 1053941275965161500) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9371810785588751548574) (lf 8855274924974350483510) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 122060489244874) (lf 9150666044325327929434) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293467) (lf 7231889373497756303386) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 828755800662294560) (lf 1138821)) (node (lf 55528357404677) (lf 1008908577555300380) (lf 55528357404677) (lf 55528357404677)) (node (lf 869299194036617376) (lf 8855337975369133785142) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 140202833862863) (lf 9150639029324633423974) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 42334217805837) (lf 810742494416699403) (lf 104465953390654) (lf 42334217805837)) (node (lf 26941055131685) (lf 7822230229749414133804) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 9371846811632964010042) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 855758701897170952) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 1144016568389681159) (lf 12013723795) (lf 12013723795)) (node (lf 3959873587) (lf 9371954890327439704108) (lf 3959873587) (lf 3959873587)) (node (lf 7449731143) (lf 9371981922920320254016) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994799) (lf 7305586274501646270484) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 144131132739452940) (lf 1035951066443415563) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 12819325099) (lf 9150503893848021368884) (lf 12819325099) (lf 12819325099)) (node (lf 48384216547396) (lf 9371981929517390020684) (lf 48384216547396) (lf 48384216547396)) (node (lf 140204310388959) (lf 1071938082557329428) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1409359877) (lf 3195211) (lf 936836689329520672) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 1026930672914726940) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042021443) (lf 8855392018564662329398) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332622835744) (lf 6493920521460625080328) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 385031) (lf 1144008871808172043) (lf 122058139484248) (lf 385031)) (node (lf 792728653582860428) (lf 9150404810258172526636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 58829174317131) (lf 8412724206189379584058) (lf 58829174317131) (lf 58829174317131)) (node (lf 16711983305) (lf 6124985642184786214924) (lf 16711983305) (lf 16711983305))) (node (node (lf 117110136283269) (lf 918844280247222279) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557179412) (lf 7822239241346715402292) (lf 3557179412) (lf 3557179412)) (node (lf 62127843418129) (lf 8634031099575349706824) (lf 62127843418129) (lf 62127843418129)) (node (lf 7583957040) (lf 828750302298767380) (lf 7583957040) (lf 7583957040))) (node (node (lf 10805829787) (lf 1117021359777448042) (lf 10805829787) (lf 10805829787)) (node (lf 105565599989932) (lf 9371927873127721943092) (lf 105565599989932) (lf 105565599989932)) (node (lf 16577716375) (lf 8634103163766457532500) (lf 16577716375) (lf 16577716375)) (node (lf 3318163) (lf 792716003695263766) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 855785095410728998) (lf 11074183301)) (node (lf 1450151) (lf 1053958868151468060) (lf 1450151) (lf 1450151)) (node (lf 125908377215173) (lf 8855464076158700388406) (lf 125908377215173) (lf 125908377215173)) (node (lf 15369789603) (lf 7674521149379438624776) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695919) (lf 1116991671687872523) (lf 1071964470836396100) (lf 1695919)) (node (lf 11745452199) (lf 7822320301741961707564) (lf 11745452199) (lf 11745452199)) (node (lf 8043708269824413548682) (lf 8265042170506912530496) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411765419) (lf 6125012663782550487052) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675913) (lf 1053952273296474184) (lf 1543675913) (lf 1543675913)) (node (lf 531458844581576742) (lf 8486340042399976734772) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 132506252353741) (lf 9371954905720602493000) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859795) (lf 747678907909849108) (lf 1859795) (lf 1859795))) (node (node (lf 53328528777233) (lf 1116987273641295900) (lf 53328528777233) (lf 53328528777233)) (node (lf 140200686117047) (lf 9150639001836842729524) (lf 140200686117047) (lf 140200686117047)) (node (lf 8120967257) (lf 9150593986731289870426) (lf 8120967257) (lf 8120967257)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490004101) (lf 102263909990428) (lf 101166478983210) (lf 13490004101)) (node (lf 58827831894059) (lf 1035953265466703900) (lf 58827831894059) (lf 58827831894059)) (node (lf 12027736546106338197510) (lf 8265006138411358617658) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 125909249589412) (lf 828753600028393480) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 14026940557) (lf 1080963975456096310) (lf 14026940557) (lf 14026940557)) (node (lf 12953460911) (lf 8412670155297269645356) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 8265123235300205346880) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 855785093665898508) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 50031738740763) (lf 1080980468130512980) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 7527172400960118521908) (lf 12416639157) (lf 12416639157)) (node (lf 5704933395) (lf 8265096220299510841420) (lf 5704933395) (lf 5704933395)) (node (lf 17114783927) (lf 101165002588180) (lf 17114783927) (lf 17114783927))) (node (node (lf 2885984291) (lf 837769590141796380) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 7527136373262611120182) (lf 1581121) (lf 1581121)) (node (lf 999919527894007962) (lf 8855464099248444571744) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277089) (lf 765696604954247194) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 882806692772347936) (lf 1204359)) (node (lf 11611185315) (lf 954868679756480540) (lf 11611185315) (lf 11611185315)) (node (lf 5033746499) (lf 8265060179407863906358) (lf 5033746499) (lf 5033746499)) (node (lf 14967070879) (lf 9150666053121420951658) (lf 14967070879) (lf 14967070879))) (node (node (lf 81000834017453136398098442) (lf 900814492802809900) (lf 936856486981271620) (lf 81000834017453136398098442)) (node (lf 26391299309604) (lf 8633886968994110799916) (lf 26391299309604) (lf 26391299309604)) (node (lf 114912455614661) (lf 9371864826031473524794) (lf 114912455614661) (lf 114912455614661)) (node (lf 16711999717) (lf 8781532959386884407304) (lf 16711999717) (lf 16711999717))) (node (node (lf 7748434236364146507923) (lf 900825487919087680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 9371972904725949218860) (lf 12550840499) (lf 12550840499)) (node (lf 14966989007) (lf 7822338331533634011208) (lf 14966989007) (lf 14966989007)) (node (lf 140203773452463) (lf 6051225691885624573972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17594132365324) (lf 1117015862219309152) (lf 17594132365324) (lf 17594132365324)) (node (lf 12550758555) (lf 8412670159695316156468) (lf 12550758555) (lf 12550758555)) (node (lf 48384216432660) (lf 8265123246295321624660) (lf 48384216432660) (lf 48384216432660)) (node (lf 140204243271902) (lf 7453178242589612261398) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 828755800930730020) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1117002666804314140) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101313184) (lf 7305577260705321746440) (lf 15101313184) (lf 15101313184))) (node (node (lf 1187975) (lf 900818886352863239) (lf 7674728344649111994430) (lf 1187975)) (node (lf 4228259887) (lf 8264979109117012951084) (lf 4228259887) (lf 4228259887)) (node (lf 58829979607107) (lf 9150611983537613340730) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040049) (lf 7010429357724455305228) (lf 2040049) (lf 2040049))) (node (node (lf 954862087049461892) (lf 954873081225707592) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973740181) (lf 8486322028001467220020) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901283135817486237712) (lf 8265123239698251857992) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 8781370836397368541204) (lf 16174948529) (lf 16174948529))) (node (node (lf 10671579287) (lf 1144046255204073483) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244511) (lf 8855446060660679245876) (lf 35738356244511) (lf 35738356244511)) (node (lf 135254830104726) (lf 8634112170965712289876) (lf 135254830104726) (lf 135254830104726)) (node (lf 3211529) (lf 999900282413105174) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3252619) (lf 936849888703545382) (lf 1105927)) (node (lf 12416589989) (lf 1008926169741606940) (lf 12416589989) (lf 12416589989)) (node (lf 125907840311429) (lf 8855473083357955145782) (lf 125907840311429) (lf 125907840311429)) (node (lf 15772442819) (lf 828747002958528520) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214731789) (lf 837769595577647158) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 8486403088396713525292) (lf 16040452263) (lf 16040452263)) (node (lf 8634058124478159274122) (lf 9150485886046581620800) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 130857655943338) (lf 7453178237092054122508) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 5972877321) (lf 1144024265575612488) (lf 5972877321) (lf 5972877321)) (node (lf 105015777091735) (lf 9371783757939645825076) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709085524113) (lf 9150611991234194735176) (lf 123709085524113) (lf 123709085524113)) (node (lf 2023543) (lf 7231889370199221420052) (lf 2023543) (lf 2023543))) (node (node (lf 53330676293649) (lf 864790088797028380) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015911309471) (lf 9372062981116543303732) (lf 105015911309471) (lf 105015911309471)) (node (lf 50033349713947) (lf 8855464095949909688410) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 6493992588950267789338) (lf 3162391) (lf 3162391)))) (node (node (node (lf 106507) (lf 116557292929052) (lf 7674701312056231444522) (lf 106507)) (node (lf 90068884532267570048622602) (lf 1053968763756265500) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893165251) (lf 8855301948771138011194) (lf 13893165251) (lf 13893165251)) (node (lf 531485236082262054) (lf 828755799051681800) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 11879587985) (lf 900822189384204346) (lf 11879587985) (lf 11879587985)) (node (lf 16174686381) (lf 9371900847131911159852) (lf 16174686381) (lf 16174686381)) (node (lf 114362968260748) (lf 9150566950839874437184) (lf 114362968260748) (lf 114362968260748)) (node (lf 110621361578709332567638062) (lf 101164465717260) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 85232590957989897410068490) (lf 1008926172627337306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953526453) (lf 8412616116499787612212) (lf 12953526453) (lf 12953526453)) (node (lf 14698586323) (lf 9371900864724097204300) (lf 14698586323) (lf 14698586323)) (node (lf 2039929) (lf 7305766418486741418004) (lf 2039929) (lf 2039929))) (node (node (lf 12013838499) (lf 954863182198259740) (lf 12013838499) (lf 12013838499)) (node (lf 35738289045536) (lf 8412580088802280210486) (lf 35738289045536) (lf 35738289045536)) (node (lf 53332690034719) (lf 9150639026026098540640) (lf 53332690034719) (lf 53332690034719)) (node (lf 3227941) (lf 936849887898239002) (lf 3227941) (lf 3227941)))))))
set_option maxRecDepth 524288 in
private def p39137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebc00947ad8f5a004a8fac06523e948763b78788904b022c412513f811644fa1a2c057068944e60459138a21f040488744d7811a135a055c0870155136604684d889bb023426e424f80da093a149c08b05250a2e045828a851b022c146428f81160a3a87bc08b21ed0a460458290890b01bc242415380d6054a03dc06900f5029e04380a6814b021c05240a9810e02a2876c08921d9061e0448186830b02240c2418b8112062a870c06d21c1486e17091bea4331dac3a752178372461e0359186a42b197c0185213868e04e2908c3b303cd46960798087056a02928bdc06b0372054a407d1a5101d1fb6040817f0fda0a02410c627103b16142fa48138e0e1e923f6c8130fd92016429882087970b2403281ad079645ec402885f103920f6411883c8fcf21843f3480980fe038414e803f01311ed600987b51011483e016846aa41b043c018520b83720362904c47d0b8146e68dc8280a1f3022c87c50fd809e43f28bac2db0e5502ee05d872f22e908f6032823ca35301a48d447d98fb202ea903c1030a3e0362902d19d0139480e4fb83c3141d480617b80d8a3ff0be406c51fd8e5e14fa8fdc82b0f7908fe11f80baa3eb0b0c8bd483790c620da26dc08d09b51f4e03080bb0fa621843de8073000a45fa417c0ff03d11f5e05d87d30fae218442f87bd105e47d423851f986ce0fd226fc08d09bd47de24b853ca3eb001c03951eba3d6137a8f9c035013947c612b8740a3df141c030841f092211ca8f6c83f0a7d47ae01180d88fbb1f7405d51e98f1a18228f3c0bb0fa621843de8072a3cb1b2426351098c5e44228f1c38b0e9d47863e980baa2eb45d417a517fa2fe08f28e8d1d110110f2e1c483caa33f18bc2a1423fa33e08fa40fc859103d477e8d087eaa317004c05d918b0f5920564298814a3bb07141b651938116464a8edc10d237920d64118834a33b467405d47d58faa02ea8c6c389017646340bd51098176150c88487d2a3b31f043e551d785a60fc213dc08304f547561e083fa9027216440951d39092208c3e851d190a61f3a3dbc7b71091473e8e78ba3025a27ba8e7c12b025e295a3dac8530f6947362b985d10b311f6e3ed80baa3970c4419b51c98aae1d028e3c36f04b60dd28e2c31707920e3a8e1c0f323354706188838ea37f148406c480181e220028b9c0c1018e45ca8dec06b038a0d7c0a951bb86220cd28dcc0bb2316203a406c861101946de42f88048f83217c3e047b180c61ec23f0c0d507e91ec605d87d70f621f840a4512b809644aa3e4c8630f9145de8bb82f2a357020c03281f9235609f440191b590c6203a8cfd19f100946ce03291aaa363068c0c880bb013646763e988610f8d2006043804901491eee4e989ed042a29da3dbc0bb0f761f723d5c80110121eac3db87bd106646728d7c7d7017546768ce8072a35b217c41751ab83f208f28d4c4af00f5469e04c82f10f9246964318818a347023428d80d8a343217c3f0519f90be1f5a40dc7b7103546760038472953b1bd454e519b810e45ca3efc8610fbd466642c87ec893f127c2335185a30a20028cbc2dd06e1465643088008fd3218c3f4519383fa0a4a415c8611055464605d87d70f6220bc238518f817646363f4918b90c61f528c4c40d07e106260448188a30f04340a947e38fc62164403518590c21ef28bec08b22f944860469120a3071edc40451818c961b2a8bfc80901761edc3ed517d85b20a3a0c6c089031945ee0fc823a831b04540c6517985e245de05d9175902e21843e9517380a202928b8c0c101860fd28b7c7670f2145b629784faa2d702240c643ef8a5218f21f6c3ef01a60fb28b4c70d0f41459e2e98780a2cb11442d14205840a081c3ae51638a7218ca8b0c1d50c69457e1c7874d0bc545763b18780a2b705d40cc51598ec21e4a8abc2e507f545561008030a2a715cc2f151518ed21e4a8a7c1dd07f945360908336a29707641fe514987061e228a3c55b0e8145163b687a0a28745043ae42fb86120bec06c5141805600b4331513f85b20a2a412c2d705191ea622d84fa8af715cc2bd84450026209443087a88adf134427d45658aca03142b7513d8ed20f0c1ab513b803200b4232513983fa0ab414551378b6a16b408f4345868a044409c51058852441289ac08d0a4610a426f5133821a04e2898c2f31002218440b512f818a03540f4512d80de1de4242512b80d203e403d512990b21f8a893c485224b1a0c346875ca247032c0688030840307fc100875c8b7b1de42de806f0a461212890c52509bd447e07c81b903cd447629680d8a2371d443ab85bea23317f431b511781f206e40f4484b90c2212a88ac10d027507c605f80cd03d907ae0f880c103d5444e56883af190144463b68788a21f18ec886c51f0ad9442e07f830aa213218441f510785aa1ca2882c08d0a46135a2e1c5c30ea616f2881c5bf0b7a1de48804235811a108c11a51018a3a01bc24f8421090943fe0de863b0a3e189a87ec06901fa12ac03d423589e6146c26b4227846a089c01847858eca175c3c250fb8976178287cc2db051d43de101828aa1eb144c3c750f38976179a878c54b0abe0362877c7610f0543b608e8186a1d71d943c250e98b02160c01850e78f0a1d1c19a50e585da1cda871c31707760e32870c20305ae093a86fc2ed053d437629985391b11) (ReplayFast.packedGroup 6 0x3d62990c29704f54c7e02b813ea6371a5c12752f98356042c0bd52db85a60faa964c08b05b20362962c6dd22694aee08d916a936b016c01849af83ee0a6c13d49a38cb61dec3ae480f85760bc4407827a932f0aec0fb829704f9232e29188ca930707041d282d907d50de63b883790f1125d613a86e9210124a61e49150915714b488348898c9219a20a1c10f030904f60a18019027921a64448081010a01fc0cd81cd115621a44cb86450a5e154496d4869810201fc444819d024221a44da808512524bbc4ba9315130524a6444808100fe4aec0ce92c9125125862bf85a292a70b6c89c48cb88521212455c8ab2636268a455c95325f226bc9628789068e232c4b088aaa58b4be43b789ae91574b1445552c78b8e167a4b0c07f010611b610a82a288c7118c00e846c92a7254c97f897512c24b1c4cb531ba5f21ae44d752c7a5f226bc96386b913454b1e2e3843d0b2e4b1c4445319861e0cd24b0d2f9135e254c97f8975010a0204959898326324c6c4b052c982624b2298ec7590ced4c6e3b785850c164a3c2dd84cd0992121298cc08500fe10e427753178bfa18d298ac57f0b494c4e268928ea6231d2c333530f8afe16a296bc07f01064b5a986c6e50f1d4c2e3be85c4a6131df41b753078afa169a982c4570b554c0e2ae8644a6030c3c1e18358a5ff15f42d252fd863a0d3297dc45b0ced4be643490ef13694bde37486cea5eb194c36d52f389a217ba978c4330b454bbe2fe85e4a5db1d843c052eb85b20fc2974c5990e8a1e02973c1dd0c714b963a18666a5c710cc33352e18cae195401852df8afe17ba96ec5850be14b160408083075e0ed496252b98c2619024d5c1cd0c7d21a6040808510d215c44d585e7130526ae2c2886892131c4406c48699212265c309863d135624244cb86130eea1e7c38787110f4621a403e856301b207042f892b913054b6e2768960a5b3073432052d785da0a82969c2e10e4926ae95c8983135624244cb860f0eea1e7c37292d2a5ab04c40ce52d3a5961cc2968c5210c794b3e21984faa59714bc31e43a387464b0e08d8184a57324244cb8081010a4acc2f285e712ea17e42b887750b7618f488085a2850b0a1436e490992124ae449449098102020c965890907624b0a965d2cb13061dd41e892cd8c3a1e8a965c8890102021496385e6a5930ec446552c78102020c3a68393257624241d58928a58b2424961c8cb25830c441c952bf83fa0a3295ec08501064ad295dc08100fe4ada95cc08100fe222495bc1d903354ad632586d0a56715cc2f352b18eea1e9a957c065106646b48c191af001608f2956c08701e60362955c055014d4aa61c483cca54f136c26f84230a05495e0809256a54b1f2441652a388e647ee8fd8072a543196436d529f8092029a94ec2d50e7a1484392529b822a45ea94cc01f030d186e30d92978b0a17ba94ac1bf022a061288bd28f222d43b62f590eca5271dd43d0473b8e760c2a948c1bf02a54a3e2c2860b0bdd4a36087928b836e0612944c0e3008213a404e5287830a062408e85eea50b035c2b452158cc2485234ac6910d2a1d72941c6630eb94a0606981e6a4ff104c07f81e6a4fb0b4c185527b8eee1e7a93cc6130c7910ae216842b0eb949de41a8470a31b020c162918ca373020c1628389237146168c2823ca4eb109423252738a3a1212938c57d0b4549be387879ea4db1284242526b8a162152934c0f52335499e03581c501b149963ba86130f45498e0e38152a4c31c643cf525f8e0e1b7a918c2c303f2020c03291af0fb646dc40a9230a4bb0bf4400520b80d6482a92dc6490cd549662ed817ea4af18ec0f6525583920faa88ec1c92239494e32c86e0a4a315f48b2524f8c6214f2926c41b08e1492e38480d8a4370714035921aa4931094234524786ca1d7288ec2e12239491632986e0a48713a404d52418a3a159a91fc317071d48f60178466a477001c23851ed90aa47b291cc02b046d48de1fa83ab07e5488e91183eaa46b1b843298661046d48ce0fc9195101a48c611d8281069e0e1c1f5522f840208da916c7c100e548ae295922988421212913c1bb0816079a912c3ed07d61dd4911c2e10f3d488620d8472a43f1dd43cf5205838a461a8fbc83f0a79469602991a4a3e70ee41fe51e98cea11a2212c427084a1d728f2c1af10a947863ba86130f3d1ffe10d87ff1021469e15e912981c200fc14e91a6900f04042b34149900e44a40a443738efa0db21b5c36b0eaa0dca8d8c10b0291469e03f91a6a35701fc902517f80ca45fa11fc065047d15ee06f91b08af315e42bd512780de449a3d5c0670f5516f62de85bea33f03a48fb48638a16467a430c08523c9217e28c91e890bb01fc8f9485b858646aa039c06100e505ee040817a8477019411d409d80fe027213ec08304f905f6040817c82ff02040bf447580ce11d2239c06708e5026603f809889870214261447180ce11c223bc06708ed090603282408293018c0a444c1810a1302262c0850989026e03f809a813f01fc04f48598a6a13aa140c0830501131e04284c684ff020c13f47af90be1eba3ffc85f0ffd215643091e09047208c42e485390462152424c823109120a6411882890a3214c42d482790b221423fbc8590fed1eb643187ac8ffb218c41347b990c61ff2009c7b900251ece3d980128f5f)) (q (ReplayFast.packedGroup 6 0x97c90e856b0956024412f80cb0192031c04588b5112a1cf49c589bd0f0a263c4638ee311720fd44e18727114a26da3c2c8b5112a0c5c0ba87851e4626da3c2d38b011a021c045924509fe1b842a886590d891cf60468087011602244b380970e7a09d44db92451f461e144c74fa3934e259c06480c7010e00a400b88c71dc625f423583f5138610fc1e48f028e7b021c0458eee8ad70244049825f09560c5c2b5873d118e263c45a889512ce021c04480970f0b05d476d473d918e263c45a80cb017a023404380170116009c3c289b7248a1b7c4d3850109fe11442b683b10e7a225446c823702ea08547ee4785916a09d4463898f072605d444a456b8122024c45a84ab062e097c4be856b1f9e1e1483a89b704ea222c9a989c3077242144d887730f421b94366864b134e26f44cf80cb017a3e8c350856c9f470234043808b09fa3e8c229853912b942163b590838c9e1d3a83ac08d01161b8432386590e9e1dac4d847858122024c2b5808d010e13fc2a98784a0a31dcc8b44ffd8ebe3f861dc87a09f9f023404485710ae617d44c7488b862e0f249a94785916a0324046808b004e1ce436f89b704ea222c4ae897d019600a400b808b0d521ad44d88485134e11a421e9085210619ec828456b8122024c12f80cb017a1e147e786c10ad53f5614e8eee9f9f097c0488093116a1e144cf8fcf0d8226f27e7c96712fa02340148017011614d47d189b7248a269c235843f213d3e8e13a90748f0b259c4be899f019602f401480170f0a25727cdc43f0cd93c2629987309d9f19243a748eb883e462a474c5390e61239639c856c90e714d431948658872165a3c2c56708ca14c421c909e8957024447d809384be4872048c25f271202342558785270221cc4758f0901224a3c474409191ce021c04481750ae64acc2f1809111ca025c767819d02aa066a048c51102ea2194043807d011602249c588f7117223cc13a84bf1db23e6c1c98091012606cc3a5831b06321b343d686ed0fa93c2646388e902ea3c227cec29b03393c260468087002e022c0448fed1db609d414d88f31fc20ec491a4ed38afa184c3ba85be9cbf154432248b9811a022c92280870052005c78448a5879225d2450c43f0ccd222e354824e8f0b4e0c12f886d0f0a239c46388e902ea18a406380bd0112222a44dc5f922b121b62e487868957226c25588a110d9228e79b8f2703223af2450c7651146226445488b902ea4d6244cc5c90f0112ae12f9389118e22940468087011221b40ba8edb1ffa3e742be85a3200217640af889f1cbe459425588a109ca3ffa445c1e903aa3f5a12fc25f11160ecc44d837f11320c5c76988a31e5f04bc19b4ed39da64bfa45cc317238a0e3c45c8f1f87724992784c50109fe15442344935926a3ca41c48f089dbb0c3c4434ed5861e0cda769c025002e0dfc09c425f84be222e44588de930f1de4904488b86fe22ec1878877110f04ac19b44b990a21f6a12fc41106fe4e24046808b04be21c425c8275111649144438981842a46ea25cc025002e04e404584b91e663c440ae8f608973022c25c8fa302b2406225cc15502c63eca12fc025002e0dfc09c9389010e022449a84b91dba097c76781551da5232610a8ed489730dfc0ba936f119205d40128017027224d413a8295011a021c0458027130e491409582371302085479781911d6912d625a84b92315097e14c829b032a3f5412f8fce9dbb021c0448eb105320a6c792825f1e3d3b5e7678ed706a63b72784c08701123c2479448ef8eca1d8c477538b811a021c2ab84fea0fb09d449a4ee3811a022430785f2926b022c49a8ee30322064c7994ee3926a021c0458eb9031e3b8a4c3c9871115414e2e492e89f33172c9b048c7811a02247cc4881910204b409588c6910321c409788809f6309d425d907d1f620d4c82953878c9609d425d86d09fbf15cc2e5812f0b313f76043808b01123b547ee82991fbd3e662bf85f49e134e1c1a98f091f3206547675389818e00940a95387810e02247e88f21032a3b5a7e9c52f0e613c8e13a8392926b021c04580891db23f4c0ca8f2291fb09d47e948e1926a23f41e088e0926b0eec1e48934a70b19443ae538390e64e063b28782a6ff193c13a86cc930f05d44c3537d811a02242c2861d0bed4d6604688a5251e22a27fdc08d0116497a7ecc64b0cd13bde77b8ffa9e53021c0448ee79dce3ca279ccf8303263c12773d3591e72064c7734f299e523f629bdc17522a54de618b937782ea0e3a9bac56d09fd4dce2fe85e2a6e3400c81481911e094dbe046808910394db618b8336a6d717e49b4c3c122b14d9e1dd83fca6cb1b9436f5363811a021c27f53618ae616629afc6130c7d4d7677f819120494d6e38387409e533ca40ca8edca6b3063c0c88ebea6af064c77445df8bbe191c3a749038bfa240a77bcef7032240729aac6f522dd4d4e13a838ca6a30824105875ca69f020c15d87daa4db1084936534d8a26107c33d8476a6974b7426f5349810a144442a53478c56181a9a2c1c1074a06129a1c0ff268306ec06c533f81fe4cf60de80d8a67707f41455339809a01ea99bc6ef1ae14cd623c8030a65301ac99453338c9619aa998c4e509c63b02997c2ed07f54cb63b38792a6573b240af8eaea65301bc2e153278a561e7a992c10101e63b1a991c2bd0582) (q (ReplayFast.packedGroup 6 0x38a424380d1017e20ec2b6806b1f92033405f815b03d240da41dc81909261234714848721b6008c00a86a9135a20ec45686b508d239749e889c10ebe1e3a456d0d511ca435a41dc4930cf64ef473c48198baa01bc40c93bd20612066037806b02b63f1a0f8c97901cb1de49e8402181a202fc2b384e10ada1cfc39688e500da03947a98f8b1ece145c45680211f0e13d41d58ec100fe07c440c829d04ce3d1a010c06d1ea619ec165851701a202fc2b384e10ada1cb40678021083e20ec36386c927523d7a456c06d1ea63e2c33d82cb0a2e138439680cf004222b47c3841f10761b1c36482931ebd22b60368f530e7e3d9c0738f8b0596138439680cf004213d4760807f1e320a2c7af82992366474442e40e589c21cfc39684f309f203944568f9101ca02142878f19277a3c4278cc0cd017e017c00f8295076606140f688191e6a3aec7b58f25006a0b2c2bd481980d6017c07382bd22ee0bcc40c87c910ba3c3e75981a51d5d22b606680bf00da01ac02f801f1e9a3c3c7aa8eb701ce4c8c2878035115a0a541d991ab030a07b40d581a51fa122b60368f591eaa033c010828b0dbe3d2c14c86c91159039606680bf00da01ac02f83af075607b47888f311e9a3c3c7aa8eb701ca069499180850a1e00d48d5857b05323c841cf8f4a9e2301ac7888f1d02b63cfa788c06b1e223cec0ad8f189e2319ec1658517019e01ac010841f10761b1c364828d1e22056c79953e7891a427a8f4c023002a47a29ecc6b508cd38a6714849b277a4f629f2c15b1e354f8e3b0878ea7c3191c33353df89a21b6a714c5d51c5201a40378ea29c5314e4714848f21b61e1c4dd53b183ea4ec2714c4890922123c0348e291d394a6620f84c09d57033494c4e29804600542438e290d6a11a2714c491091e01a47558e8b1c5239763ba93d09c530344066801f002a189c90993149c4f389c71481931cb9389e0ca818f1c4d4f7610a866ca7b74f4c74352a38022001495153d38922125c84d53cd8f7a20ac23852a5a54a026a9dbc12f0b3d436e9e693d3276e48741c193da9d5701bc0348eab0922436a9edc0cd017e07bc361806f00d2008c00a86b927b23a8c2448e9d27aa11a29ecc06f00d612447e393d782b640c29dbc6c3279a033405f806b00d2007c00a921d07060e040f793b71f4e39a40ab876f1e7a4f4409f53cd8d861dbc9e653d58ede4f429e9c76f2796034406680bf00d601a40f786c30d7e15b49e68ea91f92056c81b53cda7a24f3273cc06d00d601a473c8faf02b640529e8c06f00d64f3e2be85c0a79b4f342e785cb12914f364b685d5127d4f2e1c1921ca7931d9c377878ea7874f0c0358069278f3a2c0ae8e52a78b055472953c380d2398a9e0c01f002a04ea9dfd3bf02b6058478953bf9e6e055c7d2414982920902813c15b204d4ef606680bf03d14eee49383c313654ee61e19150a76f25240ee891ca7670c941ba48e581a202fc47253b1857a45fa3d5c7ab04794eb614993a9875e0a329d1c41b091611c29bbc1f5248f0b2c11e522d8b4604fa8fcc53d245a210a8d8c04901e201ea661d123090932a6295848499370b748fc4c5f8846135a540c7770f4117ae2f5916a9077130c37e88511075262e2ee817e92c706ac8d8490f80c606cc3ed490d81e6029247bc58708621d7247ac4c90c3512e625c86fc90cb1d8c3b2875f24ca478430983b905c2258c4c58ed311ea330c487890d17de31fc654871d07d203644bb8c930b9a21949238c9a90cb1d1443248f58eca1d8c93291e112c6184c4c583e105c223dc1f288f518be1c7406c8c0307722a0461392478ab237ae3208a87839a0ff2540d1e1275a1b943a193a92745262e9c683d117dd25de31e932921e1258e3b18963150249943b18963276237941dc874726ed258e93291e112c64ec41dc87470e2637ac9bb8a8692c74ec41c3926523c20b8437286130ec61d944b18c5f11ee23d4621871d2752309c4bb81bb0c7d25de1f580d912cb07942ac864092c7478430992d10ebe3b4c93286c72762478417086e50c261d14392924712c6021c4c589772752259431e85010aa210cc4ac85cd0b2d258e932861323c20b849d883e9276618f493291e105c21b944b180d90c262626080863e92c7258c9d48988a76b074c1fe53b38c7a156499480d8a48f137c89a865b0b0e491c2e253b1a4ca0ee43098747275f4e9496e53ad98be1c4c63253ab8a4e1b4c21884d89da7184c8f0926525fe4d7c769863d242e0d942be85bb0b464404348875ca7531d0c9d3c4bb0d954e960b5838ea74747843728c5f18861c4c9478c6509661b2a981d303025604bc529530393d604b45cf48c58046005432293030aae119a43fc8c510de04bc43f48c5825a04ac46253a18e1a4e7e3b9879ea73b15f49cdc77d0eb94e663b8837d0f114e5e3a58338a72b10f49c9c64b0ccd4e463be85bea71f1d142cc538d8eee0f5c3d153838b0a17bc46585c4a6b310ec33353118cd2494e3a18782a41f1d1c3c152098afe18ec2f8928d262946160dd92c892a7194c92289530db545a62688500a10b19243335075812e13c27eec77d0b753f3e98883369f4717f42f048df8dce193c36548a58032483a3c2c3c307f91cf602a80aa8ad7023404592528127037401a91aa8123024404989152702237a255d18500e5097e2fc86368123) (ReplayFast.packedGroup 6 0xcb4a15c5890eb950a60ec8634a3db03bc8f654278a9250962938740a42711f49444d6ba42635aaa11c52f0e8150862298676a83f155422a8502a83b04c42cc541b82623b52a0cc45f046619da7bccf6d1ef61e347bc5417951604c46e554158dde45baa09c131066d5046098833aa81f0084460540d8b8e172451f540b8b8e17246af54098b8e17246b65407804221ea49fc021127d50160ec94038a7218e2a00c1d903314ffe10182d705254ff63b687a2a7f7076468d53f98d824a8a9fbc5990e9a0cda9fac2db0e4d4fce3b08765168d4fc62e385c9170d47e607491f8a7df175c3c3518d835a46328dcc1ad23713f1e2938fc69cfb1d9c73e53ed887642129a3c50b268d4aa616292a88fcb00fc3f2498b835e262a921c0e324854d0e169934290c703b443148618a26218242fc1b510bd130628384c0855703d41554f31807a3cc2769c7751da5326e0e28c9aa6370b7c98d5291822a4a4292bc1bd24ad217606e885c8bd7070c2f54f5985b23d62876c1c321d943de16b90f6a7d7014c11b53e98d521b0424253d98cf61eaa9ebc7490bcd4f0e040808325814f0632786d0a77b0c941b653b387a21e829d4c3d715014dde2159272a6af039c3d5532381ee02a2951c52705b61b5c39247aba5461eaa94fc52d03921e7431352898eea161430e85baa4f7187496e5247887e4cca79ccf3920053d367a693571fb548b69098d690dce35ba909c6ef0dd2358a8f4cb7f1a6604c451b51d19b8610fc6ca45eb823a17aa8d9c1f5059208ea8d4c0f1253d44560259114a1af272c4e8843f139942a62bf85f0a137070c0a1502b81c614348d54fd18eba10947e5c65d0061130620e84e309813f263448ca89f8f1b5c9a54fc581fa46a2412c20310493f0e3ba85ba9f5f0fc493d83ea9f1704548de4f878cbe133c36d4f47803a108c47b831d24591c8e086835b02a507ee0fd824e8e431c8406b87229e671ee440142ab8556395602a80a49c6b1254274804101c6142420d93a3105a46b43fe8843088a172c29e496d8836142494487cb235a11c2472c04f095a01ea208c7630f0500de33d92468043034405f806d00d6121c0108e551e8e10444b68493006e12342488faf1f8a3f24799826b1da23edc06e8e350ace23942708fcd0cf6099c7d587e523a24dda71ac06b08223954010896d092612447e48e351f9618ec72bc1611f4d25b60358069024239642478e5712da4ca403580691cb218ec7b5c1631c953d9e09092fe9ebf17b40c34f59872e44e27aac27b102a4d3a7a9c5730b2d3d360ca818f1dc110462088157004110460108159082125b697f90db12da171c2e6899c882300847a3806902aa39a42088069004205547348f4b819a02fc0f34f47804201a47a3815702b23a2a7a3ce5500d601a472984931f793cfe11b82709e770eac0c24f33817e005427c80a69cab395479980209e6b0bb42004f3380de01ac0b281571f8d395672a80209e63065406f809a9cab01bc0348ea300d201bc03581591ca925b64b685d312f13c96066801f07320612790c7570b511f9614e809c8f6f214c3f245418f6e150278ec7dd10a6180278bc1f504753aae13a90e29cfb1bbc33e4e478dde0f0c8b74e439c723dc42488f749c7b38f47438499213538f6249848b1d0938de0ec86388043008471ac5f926512316208863e81cb126c852405f803e00541da8138804338f446284930922008402f8e372161017e010805f1c7a2314249848d00d638d4072902d02b63f12720c1f922fd38d631d8e37216d0396720805f0aae38d42438023002a03942344e3f842a0cea71ac02108b64f02462c0211c7a01bc4628e35093638dc8524e3580de38dc8534e29858646ca462ce3d00d601bc4628fc700be0084721863b27ad231602f80211c7a121c0378499118a426c9e08e3f0aae38d2462ce3d0932017c0108e430c7638a4462863b00de391a462c6b5118938a671e849900be0084721863b00de38a4723d02b00de01ac0ad8fc29c5302fc24380d10ad2121c01083471c51390e0378e37215138f60108e3d1c6e01bc0348e871d16123c7444e3d80be4ca431d8e3d278538fe05f8e3e9c8302fc2438e3f81a215a4011801527b138f60108e37803e00549094e299c5238d622d80e581ca4f543624e29803e00540a04819853639f202fc05f1032436c4ce896d134317343c348ad8efa4eca2bdc747066d017e40c90db133a397487789a080430084034806f1c7e01ac78b815f1f19008602f8493091a2064243857b115a034405f806d0ada23940108f7b1e9e19ec3548994915b124c2488f928af7017c24984911f2a3e4c035863b1e36056c79e405f80d238e4723857b21b63914247848b1c52390c02f8e3c8af720640348e4700d238e471a848f0916390c71e8e2900be17644ce405f80d2121c02f8023002a182c97f88ad046a47a42328e311c8238cc27084f91d5602142878e250af638ba71ac0691c8938a6034806d1c6a0af41358e36915b18ec722848f1c8520660348629103238a4722862911593c661d881389c5318a486d80d1019a01bc03585d30b8e25e42e18e5d0c4e4c54456ce29115a18da2bdc03f0af53c463ab87510b8122b640c90db00d2007c00a8139068e0ec474585d3115927062e98786915b22440ec892c907702042bd48199032124c3c388190926)))) (q (q (ReplayFast.packedGroup 6 0x2b3a686c3ab1a195356a2c81310d7e52d46ff54c78ba24ba2a51c3af0d9e1ffc09884b32946531ca6a8e3f0262533476a8ab928461a9455854d5a98e04c42598ed518b2316ca1186a518a5534e2ab8640a98f04c425994c70756534c71f86bf15a1534e19294c90d7e533658c86a7272a2b8aa63d4c707561afc68854c7864a12cca6394c982620cec19b874b0da209cc14d829725aa0fec0b583b90751531e35f8b1ca96b529ca0054a3875e1b3c3ff8a9d826250e23ffc7ff17b22a7435f8bd6953b2a74a2f86a717052a765e785d122b91ffe25987ff153a531c25994a3230252d41d594cca96b536435e83ab296a5322a51c4b32302528c353939507562d82a51d4cb0b92528aa65d15d21d62cfaa63c4b3153a0eac5b5545f8b9a4bb254ed4c7256a460413986e529962a742ab86410e8207341728fd9272a0ffca6983b90536066c0b585f10eb60ea254ed4d5153a517c0ec94d90d7a532437a8b3f17020f0c21e83ff052e4ccaa6ccbdf0dea2f42a65d0d70d4e532ca2c8b7d29b22ceaa63cbcd167a0f0c9aa8bc50d4e2dfca6394d98b9a43aa8ffc30723fd535e3bc847d0b7553363528b728fff12cc3ff94cd29a34604a6894d58d4e4e543528b86a9a72a8c35e8a92a9a3534437a8bd10d7a4e545c054d18d7e2f7a54eca9d154953368c090d70ef6532ca2c939516fa11f42c285baa997526c35394c9a72a2e2286bd0d729475164a2fcbc30dea2eea86bc5c92936517a3ffc4b3179a508c5e294c70efe51643ff4f9b83b24adc14c83fe8fff2f343ff8bca9b6f1db43cf4db5a3021b943cf876d187229dc57e4d8d8dca1e7c529c75f0f05272e3b587828d9f1b3ca4c92888d9f0ebc36789cb14ba279452b89cd0966508c52a8d8d0d3a294a6c6ca4714ad272e36789cb1b92363435890ef1b8d36361d786cf13962bec6bd80971b9212cc6db84ef087634dc87786bd1b8d272e35a86cf075e12cc4e58d8d149a12cca118f9b148e36ec3528db49f372bf43528af89b1b2ea45cf8ba723021bd43528ba09397272c8778a4d95fe36f4523c2151fb1272e5c58ba9173e192c8c086f517424d643538b788d9f0ebc3678d8d139629244ea8f9b0d6a29e2522c66b0c921a9453f49cb8d6a272a4e8ca8514ea1d8c44c49cb875e1b3c6c694990966272c4e884b3148a2a7c53e8a7b28465322522c4b314962934a1186a5148d27464e890d72725272e52289ca94ef085498c4a45948a2a7c53e9423294629da522ca45042a38fc3c385952665272e4e58a9b13a1363625989f5138a27bc6c6869d284627b26c6c4b313de278c4f58a9f887e4ad4277829b248d1b3e35a83af0d9e2a7ca4c813115da534458dce3f1b192bb60988aed163610fc76a8ab30b3a364e2b88fdc953f12cc5c98a9f012e530427784390d662e0a367c6b50d9d2c66596942316452bae6ce94231b291b3e36783af15d52bc60b585f095d7532c575813109662bc404b8a9b25aa13b40cf816b0a5e07342f886410ae2166431886bf1bf12bc62598d93284638fc6c886a51b152bae2598aeb15362c7c58e94230d4a2c62575c4b315e22bbca1186a515d5532ea6584b3299e1d84a6694d1812e529c96a54cd826253343c0833b0b9a085431e855d1a49533e0988d93012e13bc276819f087e14bc0e68641296237ea6c9ce3f1b25533609894b1067608546c254cba1de52be58f8a9b15e11b3e35a86cea847193c37a86ca953710fc9c949af8c9622845cc8b970d4a52ba04ac09525691ffea4d8bb88d9f0ebc1d584b30d9e0e1c54d9423012b10fc8c082c709de491c04b809503ee1ffc4d75423953612cc5cc94af171f1a9c9ca8b76953712cc5b58b8f1536025c276852f294e4adc0cd92d917711b3e95a86cf171e2a6c3728097054213b41729422a9931a9453b4f9b842a3e6aa63c6a5179553163bd93bca987025c15154c1953e2f1c5c994bf887e52f604b84eea97707643c254b98dca487aa5bc51b0c7952d637a8b6ca9670cdc3a6859ca96304c482954af971e2e4437a9180a95b10c433154ab841e0cd2a54d42509b1529e0b592dca84b146ca1254a58b1a060c2f854a38b0a5132a50c3e1293f1ddc3d1549d82624ba2a4dc5c925d950f6a1e8bd8a93310a429184d8a92f432c8638489218152565e592b517ad524e0b585e4a9232e6c5b28b37173a2e9c5d485fd291f0f0c8ac548d8dca4602a45c2e10e81522604792b6a90f2dd49768b72a90b1ce43cf548389e6146c2d185810afe137aa40c7750eb951fe8e58337061e2faaa3ec4df0a36140aa3dc1d50c7151e60ea8a24a8ef175c2ec8d4ca8eb03541f9520d811a168c2d28423241951ce1bd836aa8e3043c09c546fa51a18faa36c5d325d951ae010895a923b008448e495580422552a34c1752581519e26f946581aa054aa31c1c107e1518609091caa8bf45745e9545d8aaa0362a28c02328a1516e2c38030a8b3155c31e54579be617343538d4ca39b04bc8e654558ed20f0c3c8545388664e4aa28c0d109bd513e21884dea89b1de42dd544b8ef21a6aa24c1312395511629382db28894f5e9eb86d0a88f1dcc34d5445852600bc26f54438b9217346a854418eae1d442dd543f837e04540c3543d87862d02a1dc1010ad950e62bd8782a86f149ca1ac8f709bd50ce2b9859ca8631ba437a8d64a85f15cc7d1542d8062) (q (ReplayFast.packedGroup 6 0x51642bf85f102d637740ce940106760cdc587874b05361b42a43c095075e29142bf85f10046521ca2f8a6b0bae439e976878121ce29f43b193a10f75521e1d784b3012a15fc2f8816b0046521ca298ce328a22b32a43c09528be15fc2f8816b0966515c6c29451161d291604a857f148a514c4f54a91a5e2199a522c3af012a15fc2f884b3152252448b28b61148a51645b44a4596d646043728a450ba6521aa49c0510a055246a2b94a328bf15fca29d4530b45515e2bf85f102d64e12548c16b0966008ca2b938516c651445484023a96e13640178023003a4832a2bca99171a514604b84ef033a50be21981210b5121ee010916510f54e166ee9400a0a70c3c19b812126293f0e62d8ed51bbb04842d24dc993d652ec59e439d8afe016c02b85a8812b1afc04a839d1b8e43bc6e493a129424e126dac3c307f50e7635f83ab07392c6e9c08bf8873b1ad41ce8b1b012a0ebca5084b31b6a52849d0938120a52c6e35a8b1b012a37746e684b323021bd47e14ddd812a377258dc0951635435e19283a89f871aa46e14ddd8d5210448778dc4963736f48778dba873b0e7458d8095174e37749d084111741377604a8ba91bba12cc34e94231741377604a8b9d073a2e6c5d485fd174e1d842598b9f0f264ad4a4883b904e60c94a4983a8812b0e7404a913515da137c2178fc298ab137c2119451011a1e941f183e501b2156c3a080f50a052bb63ba926e812b1afc04a4129887e10f46944095812a0e7458d4095825202541ce83af0d6a12cc5768c55285e29ba576ce0f17b22ca47108aed1c0131566f6949b1ba52e3e21f859682531afc1ce8129163718f454fc51b153d2c364eb8a4714f52c1e5238ad0952b29f452389d88fdf137c953801d1219164e02d846886671bd43b3878e82531ad409442c7849a5312094c3af012a0e742598129058e164c199942f14e50cce2b98761285e1fbc325943906664bb23f7ca9525d9164e25985931616291c5c745938ec21fbc325943925da164c199c74f0b2a0ccc99947efa936373a163c2c7285e27a2163cbab29362ed2094c4b313ea2c1c54685730e5a0e1c53e9181256a50e416381290bc24acc28c81af02f61fbc42884110e012c1e6ec8df11bc62c34576c5c9042a439a575c12f25d1025635a8094953f155c26d4095812a0e741d78aeb026237742598aed1636155c5838a9e9637377458d863d160f38fc583942f16252c6e31e8a9e95db04c489a84b309ba2bb458d8ed5297e3154192877d11ed37767078e3f16512bae2598bb117b25304a17945917792a7e6ee942f1be926be04b819e812b1ad454f89af075e02541ce8aeb28b204c425990d723021bd471f84b3299a1a94588942f1609435e2598b8f28461a946ed942f1be52e3e6fc942f1bc12bae54f83af012a2bac7ec9395042a2b9435e8b2c95d71afc70a4a9f953a025254ad42328ad26be04a83af0d6a12cc35f86a9135e2bac54d8e15284638224d7d0ef299e52ba04ac39d012a26bc2598a9529a252d254ac4b30d7e1a745ef942317a126be2598a950cca26ba54ac6b50d7e2f2a04ac4b328be02549ca8a95153e526c353945916f92a7e3538b88952b435c8c040958cca0e1c25983af012a460454a8b8f153d517e1ce84b328be1ad4a5acbad179a50bca51d4591771517e89a84b309ba10bc35a8bcd284651345e253859b7e30d44e58dc69b6b36d46dd51f3a97246028abc55d0c852a7e8ab86f517222a7c5e2515797322a7c5e6505398721044619439d873a1dd493d8b3f87321e8a57cc1cd23e529163d2879f0ea60e642f847ff8ec62cfa367c5c917750e76367839d148a1ffc3598a3114ba1ac452d946d28b22942522c6cf28b21ffc35887ff07560e743598a4519d633cc67a946d19a529163ff839d075e1acc2598a4515f243bc6e394230d3a370a4e8c40113a20a9257dc3b922ad2be66e48aff1b66373469e81d90ba6459c3a18401149b1b4414b90e6948b1ffc1ce86b317522e745d3946d16f11ffe36794590d7e1ffa4e8c19506751ffe25983af073a1ffc5228a4d13a236b42eb8dc693a329344e890ef20a5274657b8afb15fa2bd48c085d30dea2b5c4e88af8949b29349768dc6949b29349769053948e36ea526d2ed15f929165d18b9f173a2e9c8c086f517424bb42e98b7913a31614a6b47ff975229346e4439d8d9e51643ff86b10ffe1acc1ce89d1148a4bb42e685c9146929162598a8928461a7454149d1951a1a744e8439d8d9e51641ce49d58ef60dc21cec7ff07560e744ea8a4509661ac468c94230d3a3452522c6b11a3927564ea8131073a1ffc35990530d623b545228c4ea0a704c4a5a4a45864a29124eac39d0ffe275482986b117ad414e25994230d621a745e849d58d622f7a1cec7ff0d660eac4ea8131073a4e14829945f19ad4e168298d08873b275409883af0ffe1acc25994b125d21734a218adb29920e7496e49d58ffe1acc4ea949b28be2df253cc5851fb929162c28fdd0efa4e1446549d5978617248ae869d17a5274e3be93848fff34343ff83af13a629e44f789d515120854522843d0d7a28ea4e9cd0d0ffe0ebca5184b329b2291c4eb89d923021bd435289d2a9b327cc4fa91810dea1a944f654a38d7e29ea686c5d10f0d1ffe36783af0ffe528c54e8d0ca9ab0854a084d0d826253546868e3f0756) (ReplayFast.packedGroup 6 0x1e043a18668aa3f188c3cf551d9fb21ccc14b94fcaa3717e437287a69eab0aec7aa551981de1cbc1609176aa2f10fc21e8d22aa2b3d9c19b51eb811a47aaa89c5c722c554463a285e2aa1f14d431c550d8b9604bc9fb550b87724cbaa84c6c319a5541e3618cd4aa0b10cc33555038af61e4aa80c21529ff0cd43a58668952b0bb499783b9152a45126c9c5391b2553f632586cca8bb188c23d85c28a8b1514a2e54fb88f61c92a7cc215066953de219927089d712ec27554f5825e3b52a79c5d51a7553c606a8566a9df173c5be54ed8dca17e46db54eb8b964b9aa74c2ed29be0fec37283b92289539e2c39480a2db12cc8b654e58a4a136aa71c5870eb95386a578780a9bf0bb439a54dd83ba18d2a6dc4390b8e3d4aa6cc5f907724ff2a68c5311b25533e3738954a99b17e49fe54cb8a4a1362a64c53521c95316372879e95d7174457554c18bf21e8aa5fc7751f8552e62fc93a0a96b006c0178464a7af12ec9eb54af8e8a165a9b9c57326e5483e9078334a94b1d943b18c32a94744d42dd549b8b96173c6aa54959b66174c69e5491989e171c60c5487a42e440aa32d46519d551f63b18bd2a7e34fc45c38bc10b8e2e9a9f8d47d27e2174c5bc547d96fa17345ce54658ba6334aa2fcc2f0b9a303a9bac087011a02f40659374a8af1d843b2876318c5514e32b82230ced514629a853916ed4e1629285271b6d483632786e70d9947ce2be9480a2cf0cac1968030a2cb44d426d94650b893f46a3e85009f870f443d14e0f88b6380621184d89beb1ba49f14dc98656195c3ae4d938baa4b9a6c6c2630ced361e29a87309a171ae46f74ce58d3e3742661c6570ca2330a634c6ef0e6131569c08c3a967f0a5c3994b298dd21b2c3a18790963f04c4a004b198d561c92589c2ed0fdd2c3629a809709d92bb63778732959f0ee41fd4a958dca1cca53fc6ef12ab0bb439947ef83b21002277c29d0675025621184dc8047008c3f78094872b17f43c94095812a008c58f409589de025435f839517ae2ef49288b830ba645749768bcf27422f621cac02312aa1dd4937839492ab0ebc35a84ef012a008c35f913512aa383c5948215263229fc6344955a26a25545938e0d042a4c646338a7f8afa3f724aac57d12aa175c9764955a26a2c4c6fa821526323f746254023812a25542bf85f128b2008a529c1d50331255635f83ab075e0254277857f0be205ac4aa84b314fe294c6cc8a891a322c3c5934a5389660254277857f0be205ac4aa8a7f29324c540908a95289a294a54ad401033a339404b8ace94ff361c53794511625255604a857f0be225543ba8b3e94a7104453f495589de02541d5857f22ca255426694a5011a1ad45298a9508ba00c419583af15da2f645eb946d17052bb621989550afe17c40b5808d15da2c3498a812116321de47e84b1996322a24a008d189633174c2088d62961b4bb470693dd164d2bb671089c11add2a564b0809494a738048778dfe949b0be413844ef8d7e13bc3f784ef152a136c5768a4d0966294c5ef94230d522f4254aca4d09662a5458686b523e62f2a586ca4d152a2f0427783ab16e62ed45ef85fd226a12cc9dc85e11b262d1254ac4ef149a0eac52983af0d6a12cc9d094a1152a0e1c8c086e518aa1e94a1283b905ca2c345239113162a07641ff4a9594f62c746fc8d111c1231640ec864f0da2100414b931895231dec32e875c94a7293452983af0966291c3548b1894a70eac52684ef226a12cc35a8de11c2a37e468885fd27723e8c6c98c58949b13bc52684db1522294c9374a4d949a13bc04a84b30fde2a449d094a10d6a2a546c69180952b2ee4a6585d324a22dfa548c4b3012a0eac52684ef0fde44d435a8a91175a2f345b58bb91f46364c6e44a4d875613bc58f8d0b1f86342c52683af0cca43bc54a4d0b949a0ebc04a86b524a2342a3f7c3af0fdd293604a8a9114993f0e25991f29523192c2be8a90949b13bc5268b1f89ba108c21785a3012929361d78095226a12cc3f78a4d0d6a2c7a1cac4df0f460e5447b4b1f963e11442a98503100212c258fd3a1163e487c37286cb0e86193c8b38d58963f10446f94a4d812a1fbc25986b521de293254fc325273929366898b1f149a37ea3f7ca9f0c8252dc3f74a4d83b210042be92511f863584192939d0ba6191c52644ef875613ba873c339285e19aa6eec57f0b464c542118d9780b2119a583c57b0f0121ee3c0876315091eee3b087631b2d13be35a8095075e15fc2f887bb1bba439c2778b0d160e15fc2f8945902d64e1458a82150afe21ea277c095075e15fc2f887bb1bba2c3404a857f075e1eec259920d19ce13bc568520d812a15fc2f88023075e1eec2599457162a3624277c09725e213ba873c095075e15fc2f887bb163a439ca2c8d1114f615fc2f8816b270a37e2873cd1114f605ac0118d91161e37e26eec16b09662a8c6ee945913e62f2c5b98bc1292a07640cc819b02420a6c2d48433266537764f98b7302d6008c5cb8bc1161f025c95b4a458ef21d7243dd333285e0cea3ddc3af012a2914a438b0f012a15fc2f89165096621ec68592b5082209cc2d1843308ba4ccc906820f0f760cac123c2470cba0832685ca3721ce174ca41863d14d52c3e2bf9165161e517c66c8d0b28b2340a685c5d322ba342c9d092ed1a252c3e2bf84b328a6))) (q (ReplayFast.packedGroup 6 0x3c62b37d351051559b62928c5e85e30a6415d82f0acd719d4b245669a6a244fab33c467005a04e2b32c1cd25fe18fc02c965b0756426c1d8819102720434724d66502ce057472456659cc2056c7d05663818203542b44e018a363802b2fc0192cbd59860e181848ce719ccb2440bb858202ea407c1f7052e203ab2fc02d08cd59760aa8ebcacb70734b2cd0fd0c89595e9578473001b0034b2ac01122fd594eb298d0903aa28b2b29c1dd03a629d2927c48f249d594621194caac9f14642868632ac9b13442fa564b8c1e17c2a5bc60d296e17bab24c05b046d591e3ab85f10bea10c4a6556458a4a135ab21c75b0eaa16fab20cafd0b962c52b1fc5d70ba22bd2b1ec30f295558ee87485a2ac7315b42658500ac6f1c2436e563587aa105ab19c6c3146958c62c485c0a2f303bc2859178a9474484a51562f80b63bcab16c61d252d4d5e15e9356a3fb03bc8fe518983764622b15c5b30b5a4d428f3c06123cd58a6347926ca74714549d156278a124e8ab12c08b05ae0362b11c50f083e11c2b10c28f0516082c36d53f58dae4fd2b0fc0f70a3613d4053801d09ad587632986dc95f72bec3a0561b8e0e1b727d5c15b1f5558668308353212d53061dc94c0a74b039c03942858cb20a12813c3bb23813efe2f8831727493a367df90271d1946ce36b84d8a1b70854444499d8ba645724cac1310b3d252686d899d129210444ca494980421abc4a447b583ea1ed48d952a9835a4aa2a22c6d728891f9607087e49e8f10bc7a344b5810a12d239dc2d50e7548ce1619232ac2f0ab489c95c5046e0b6c97a44ef89de1002b0ac059227604eab09c12b23955846025807aac1f208c381560d8ee61c7c3d048f191e24d7a17dc2fb0e81582e02c8464ac13138c81b5607820246fa478c7750c261e8c0dd88f103ce040431e48f18eea184c47887a2a5a30794aff490985da0ffa479c70f121123c63ba88f111e60794aff861725a21e7ab02c5732c0704b42cc560185aa4cfaaffc3db07b20362afec60b2887510c69b85d31b5957ee7bb8e8b02ae3ef2afcc5fd22a157de06180c50e4d57d636e90f70d3557ce043808d0a0157c6044808d0be957be465927309f557b60a78f10abd7053c2e095e9ab6616faaf3c14f06e157961b7825106e9565eac49596abc71d6c98455e18fd646844b155df8bae17644a555dd8cae088c12283270419576e3ac875106dd57661b8836f04920fc2a48c1c907e1517ea2f9490abaf016409f55d5865245aaad7d5af1a39538e3be94e2ab83562c3a0542b84ea4b029e2c60b25b94efe9df8e63278a38e2839c4bb284541c614b83faa087113c2c085a8a0831c1436e503f8e8e1e4a7eac77928553bd68388fd5207d3bce04695c09dd73bac8398ef50536410a775ceeb052e0a747794eeb9dd60a648204aa787860f0455355d387820e3aae8d5892735573e1dd8b46ab9b0b3c147539b8b0a4e6aae5c8210be5572616782d50db9571e167828aa9e30304a7852438082490aae2c1fd0521570e0e0916aab83108c01855a3ab46322c2e68ca2ab471724ad155bf89ca20ea9f2ce571cb33cf49f28e449caf56f472b8e58ab7b05540ab8e68ab770b6414955b9ab362a8aadbc42f09ad569e3ab8676a8bf517c2e995a6ab6b0b8439555b38a521212accd599165956c63b49300ab5f333c1dd8c6cab5b0f041fe55ab863a4e6a85bd097216e1e3485c55a9a99617d2ad3cc0b181e172460c55758ef656243ae54f3aaea53caad2c3c117c5568e2e98c86ab4333cc1e08caaab3f0dc408c875cab3b030c06083f0ab372d7413a8bd6ab33388413a8cceab2f1df4a1555958dc21c2c145559395b6172456b559186420c8c018558fa8ae1e02ac4c3272b11559603680cf2ac956365718b150b8e2bf2ac5c0c3018a1caaac4c3290061159e28f8566ab0f17442eb8d30aafb1e3c3ca8767198a0f0468a54f399020f24602549ba93653cc6d854db8efa1624194875ca92b536c6834d57aafa355ca4a55858f2a45bc6f385fd1bf9560e7ee95818efa1d6c1b65491a92230e2abfc5c917cd5196a328cdf19e6171c6835465a8ca17342e48cd6aafb35d46e685c71c09355e2e685c91aad55ee84b908907f24092abcc05908ca04fc18e8424aaef31cc1e48bf8aaeb0f0c1e08bf0a6170544985557399fe17f468355718222044c3ae556f86220c3c5f454db99ce33fc67994db19bd55b608b85c0aad707e48dc556987825052ab3c5330e6d557e298955eaacb01ac06683f106d5558e30a81510b8951f63c190ef28f955865ca85311709557e21c85c721a955762e78d4aaab71ba43c75559a1de2f62aabc215262155562ec8b78aaa717442ec8ad6aaa317442ec8d36aa9f173c6ba554d8b82498c2dd554b82420ceaaa4c0c301820fcaaa3cb23042a2f42aa2c3e120a1550e1f09264aa831b948f05539887e54e2a9fc613274154f61e89264a91b52348f0553b87864cbaa9cc43d1a5954d621f9534aa6f0f8c38887a0aa6b10f469055338dce5472a98c5590a8e0362623d381188d54be32786ccaa5b20f426154e5842a4cca8b2d4e522c945368a685a4aa571de43ae8fcb8cb63f2aa94c44b0b51549e2be9505842a5412a62c5f92989541619d833502421d2ca8285a8aa4b088411680308907120c34d49a38b0e268aa91c20f1fb1474e8e9853caa43) (q (ReplayFast.packedGroup 6 0x3894b75c4931d915ba6b748eb322f6045475881af035a3b2c75f840b244e552430981eaadd3068c9488eb0adaf00dc76152f984de3af242bc2cd0a1a12142da86791d963b243c681b50e024d1c4138856a3bf258c8ef92f89d5312847e44e9d9d523a7424890d49d5312242468ea8a937526cac3c5d92b0d228e45196d70d2e0b7c29588cb090a00bc216824f0dc20fa439556e7814a140aac2c7910ec25612680ccf51a02581451655af8ba2175c6d44e6d9a06172467648a38a5611e49f443498692228a689d6e718c61044ad74c639cda331c1dd8c629983316c68983bb19815b9ea79841115852fb65f68bff079231e25f6c3c307822faa561ce6d07860f045f64aa7954e2ae41dd8ac2adcb16b42d982049f4b4094731815f1f495b8ea7995aeaaff53ccb7183c117d20f0cabf56e3aaee1724b70cbfd079231dab6fccf51a12172468e4f0b82be05940b38f0aadaf5b5c214852b27d159066798a2b02622dcab1fd63f2c815b762dc875c952f562498449cd82a24e424e2ca97139a04bc4e24a97825604b454b56d9adb25b6e1a48f36adb30fe41a48f629f1f5b647c784e71d8d5b6627484e31d895b5e34b82df0a563eac39586e1085a4fa2b6ad1d11c115b4e2848631091e150ab68c1c1023d5b3e2118468ad9b56dc26b969d0eb95b2e52a812f13d95b26097812d13e95b1e2b985e097d30f041e18be8ad8b03f4b084e2782ca389aad2c3c32b495b0e61d8cad077633d2b60c3b102795afe09894b2ad7b07648ad56bb8afa2912b5cc433260d3d3604b8131033d3bc60e98198921709d404680870116022404b8ef11db212ec0ba890a8f9b3d343e656b782562c1ab5ac45b2be55ace2fc938c88af115c93855cb8196031c04680892b955ac613a94fc9e870a6c14c8f42ad5f0f5c93248eba03a056c7dc41718a1e23aa0b6c16d02e2462ab56c0c9018e02441f556ab84ea3bd2b54c08b01120f8486b56a7811a022c37056a5906a3932b51c3ab2d1d5a862c285f6ad3f232c93984fead3b00bc016832e9e43116c79092faad3700b42c596618bea59842f75699945228b4a0a8a26ad2f022c0469244844b195c11292faad2b187490f4125862a049419b568bad162e9ab49c5f925e55a4612686c4ad1f0ecc048568d83764c22b45c43f172d581e27a80f70a3615a2955d26523c249e49af83d907b6581a698cd31026228d227cc4f925554a96071962309ca4a92b44c24f04e15a1e27291f8ad0b185431f5683826228fab40c8f323c149be311926eacff29cc0988db0acfb36eca058df8acf31734b3c567b9a9a502c69956798ba636a2b35c61112ed59962eb8daaacb7296c09789f2817703bc05d56178ed20f243c856018cb21b72acbc6590e261b72217c42f0bd2137aa88d57100614f662fa909b0bdd4f1e9a8828c9fc31b947f0523d8dca1cc28dcc01b247944a602880aaa0831c4c9d44fd781f207a27dbc45b0b453ed6acb80309f6714b4b004fb18e2636da7d5c7750c4a1e8a78cc5852b6d3b9618983369db718bc0f04c7d80c2039c15d87d883b70e2428986c92372076c63e4e818afa4bfc2d18059226539fe97f80590b4539be1e4831707191f0e32c9040869339bc1a487c28c9b0a74008800710061f243dc87e5043a193421a86669ce7043c08985f09ce3155c27d47058e0a4a82737c1950f8539b668b8c7b07923002728c51727b1393e06e80729c9b069c07687dc9c931c84392852d0f45262616d829292a717f4a88878e920357fc3d14819931218f23fcc37b082d1fd6480813111751f367648f2b03223cf23e1cee5031e3b6a1a4c1931fad0bc64d388b5042a23620bdc3b32cb63c641a2817b05e239321a2ce71278d05ee31480df2cb6599478c8345007e05ec1a4815b02ba103c74543498692103c729434987ee059c7de840900e63f043e181a70ff10d1678c96652cb60fdc31486731cda4bfc02c83b1027200acb3542f182f64bfc78c85a100b259941a481390056043cb24837b04a2116c22b89fb145e39bc4e483ab2c2e17d45088953080628cc7d88a3a82f7073406f965b25fe3c64322863f0a3e1684b3283f70c52121c737817b05e2108489686730f9a06940f088190fea0d143e488091c991f363148487084244b43e68e53068a39348d396291c9d1f360b3815b1f7a1f341a28e4c8ce719cc0b3815b1f6d19ce7398e50868b0d241a282010ce61d7240cc3f701be07843fa87c9039a016420b8e7107620eac09c9669005655c440c86731c9905ee02c80df07ee103c20283b1075604e484d802b020e39240d181e10fea1fa40bd8e712b8e39fc1c48e829cdf073406f965b25fe3c6431f864500b259941fb8629046a176c2f68e4903460ec40f081390fea041c3f4817c85e33a040e6863f0c520bc2736c7cd1c9b39340b38faa8f9b037c40491290f9a02e43fcc7f703c10bc6243805901be0fdc1d583b1213604e4724802b005a068c0f087f50ff21fcc3e4881b101239bc1788e6c9d033ed40ad8e7382ba3a02737c28b0522585c15c82db1cde4bd404d84e108cd39b6736816702b63eca726ce7302ba3932736d66b1cd939c60b3815b1f7939be03f8001006a2154737850f1ce159de0158138aceb0c4419c4fb59f6e39442498fb4ace700a42335671aae204e278ccf1925fd206601f88091032026278cc10d00b2) (ReplayFast.packedGroup 6 0x20405b80650fba20f48d791ad0fb6214436392f506aa177476585290a3e3b0c763867b083e1bf4239853309850d56282802d0032131c262841f083a13847618ec10a5214742338ecb1d8e128c63e8e2485871414083802b0a5614b42938ec31d963b142ee898b083e0b0a1a8c2551d6e019408a8eb1010202dc083802b035a0d741cb869323320d44282852b0a5a149c3ee8ec31d963b1441e85dd1316107c1c48685098d0d46349919906ba0e5c08a8eb104aa3adc08c811700560d4433c86951d86177c1aa8eb88bbf06b405b8107005a07e41c48e411c5205fc28788030bb63b148da84df0d8e0a021aad3ad0daa29121a8c025003e5c4c06c869323320d741cb81151d6206b412a8eb70232045c083802d00561fac8c483511d8a217c9d691211d72176c37b4351805a0d748c48397022a3ac40d682551d6e045c08c8025003e5c4c06c87eb0d26207c8cc8107005620c49d6872b1d721e2c3cb838925521d740bf835506a2177a418c0650d8e16dc3ae86d5106146261ae8397022a3ac404080b7035a095475b8065005a045c08c8025003e5c4c06c87eb0fba20f43499199020e00ac76591891d8a17744c583891d724eb436a86c70eba131c20f85b91d854626758885f1f1717c426f485f80ca1b1c36b8831aad63ae23f5c7eb1d9614542888ec31d8a20967c596dc8fd716d476185091d8e1fac2878ec48fd71fac2ad93ab0b6e1d72349c35d072e045475881ad04aa3adc0328081016e007c01297130fb2141406c86931d96209428485b51d8520961ae81151d6206b404080b704aa3adc03283970fb2009400f97130a0a5c3406c47eb8e4a1ca436986998f2e1d72349c50b2e190e5e00f80252e26036cb8f80d90a423b1a1aec1151d62095475b801f004a5c4c766835d01b65c7c06c8ec70a3a147c28d8ec31d963b142ee83968d0b1b1c9d68eb8872f4d34418885e86bb3b3408a8eb1035a095475b8065010202dc1ae83010fb246bc41391ad072e3b0c33d8409acaa11da1cbc1151d6206b4016801f004a5c4c2da8ecb1d921e3442f93470bb617747638ec524e61514882435d8ef219e476681151d6206b412a8eb70232045c05b802b0eba19649d68eb91c820c0608b81150a32145c76591371d8509561b0825485971a4c34c875c8587131c1c3970484ab046408b802b049e1de4342875c816f0ae41618ecd005602dc12a868b049d095605b82551d760afc1ae42c3816e0b048f642a7875e20941d440b79d6e0b241618ebf1d720e5c75b82bd1d765c4c01282b9016e0b2475f801f01b20b0c75c82cb1d9a00ac149913f0daa0c04a6d83ea816f3adc1618eb9057a3aec1648ebf05963b3415c802b2e2602dc15383f523120fc414983291d66102436a959f06d2597475742a785863ae416483971d7d02de1658ecd0a4e3b142958ec3083e14b476582c31d720af475d82c91d7e02dc05982b9020e00ac38c828d05260a9c1c383a51d6a3ac40fa898b0fd61ebc01c9714a44f1e6436a875c9f8f1e7c3a886da9f17149c369934a98fb018428585f92e3e5c4c764932b02ce3e2c75e8eb31d620d7c20591bd010200b40839227018603fcaa483eb1d761e2c1c39347109a209c3f487d918fa262c1608eb91d8a3f1c766519f890e18ac285971f1092214c29e84e1220a176c30081b3035e06d47578eb11f163afa7c7c0610c56142cb8f8855107e467c7c784e1220a176c78e510983524422b90c50d059a46ba7c7d71f0a5e3b147c785070a7946fe16a91beae3f03a4b8a571da4da3b02b8dc48924995c4eb899714ae334d4414952598526137c1c39258ae2f039cb8a435d86ba3afab8ad2f91c4920c64138830ae273b24995816703723aca12ac2551d795c4607491e6abfb03fc90552c58a0e107426151ed84ae3aea886cebb10af09ac75e46f7871205fa25ccecd0e5e143407786790572035c23e86f71d5e018c0d881491d6e0b5c3498eb9269e214437e87010d921e347628ecb09724b120a4c1b100c60d4c00491af0f6246dc00782408013002400581488def120442b44b9890209cc37b8ecd0cf2020c15c80c30b6a182c2f68eaf1d62018c0d595fd1d7644342b394cb1d8e1b1c39780ef0971443633c85ed1d6257f475d93151d92020c15c80c309c247b4763910d0d4a526aafec2b905a20b4c75b8ebf0fc707e41a987e2a3db06ac031872f01de47b42ea85408fc709043f18962a3db1cbc8f646f79d9a030c28685170a32144c7638ec31d963b14764960108fa44d497f860b0c3a44343528d570dee57f46b68dff0b8e371ab87c1531d5d44262859108ae1b3b1c99280fd1d665c2e712970982ce3b22b83c72f05e5094675e82511d695c16363829284cb099475a49b5884a26d294dc1f5057a142403380ef0a5a149c7658ec5010a4a6c75981a92e0746bc8d696ff2c454a6e042850900ce5bfcb118833235a460c8d7823b036606bc1a78eaf25363ac2b80c0e900e55bfe2478ec886c30d8475e442f8a4a10ba1aec35d1d7939060418e40adf345fcb7c56fd8cf6145c8d691b708e65bee0088036a2ff03bc16584911ca138062798e009eb30af48bf93b103f23ad47ac8eb8adf33894132c2651d79211e4288846adef3abcb7ac5b51d953e2e7c58ebcade75ba475e56f184b63af2b77c1c502a60064764848f09263b1c7e28e24addb))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc99591bd1d791a1615e80af2e261f048db82552656177e1a781528a2f1084b8b85430e5e3aa476645118f8a232c8cf8ecb0b6a4caa23bc49309323b0c8808ec088e7194c33b44098d1249b47e486c506c710b433b403390ae3aec75e80331d6609bcb8540339d920404b8b87390a4211cc0198eb90f7a203423b8eb705be1022019d2f91c4a1484057851100e64cac019803b007245ec7608eb506c60d6c254867525fe4922288c49909263b04761868924d911de0579713232a38a48fa8679069e45ec75783531d7e0b8420587250d8e48ca239d2f91c4a0404290808b05b6482c9954409ae2601b4345962504a61c9475c8eb50d8e265a1cbc4211d510d768b58eb086ab06a49a44301820646fa16bc68b0e510b0e36b8988801b4abc006847684cb3afc9648eb8800b00140394255a74a0016002823a815f4be471280af2655094629485231d96177476240b785be1a5c127834f12c502be05b8107005a045408b81191d62020412a80af04a23b3416a82e105b60b7c75d8ebf1d723adcb8b838900ca099476185b51d962094762898b0a22463a132c25504a23b3416f8eb704ca0b6c75c80c305aa3aec1708ebf23ea3af41a781151d620e24b8b811707525c4c1338eb5056e0a5c4078aa707ee0fe493281ef1d65099612a82511d9a0b7c75b8065022a3ac41708ebf05b63ae41c481f905aa3aecb8b80af01ae020405b8107005a200c8db91b50fd246bc140817f0a1e1b1c132425184aa094475d82cf05a23ae475b82c310060b5c33c8e2885af0b0c401825504a23aec1688eb7059e3ae40fc96d704aa094475d82d11d6e019405781151d62020405b82c306021f54b8f8ec701ae00b4252848485870454758825504a23aec1698ebf059e3ae41c482d11d6e07e405780d7016e041c01691b50fd20a040bf86c70d9209962ed84df1d8909461328eb7022a3ac412a82dd1d7e0b5c75c838901865c4c12883f707f2079c7594251ae2e203c1284265ae2e02bc12a80d7022a3ac4040802d05863b2c28c83551c4a0d7476182650cf2129c2424265ae2e09921aed7170cf609969d8826486ab02bc03281151d62020405b91af235a1f6c8c183551d8619ec1cb803686ab02bc08a8eb1010202dc12a80d70232045c0168351090e449a1a8c7d323ce19e401d971c85870c04b8b9715015e019408a8eb1010202dc8d785b51d865bacb7e40af84aa030c08a8eb1016e007c01280af035e06b47658ebf223a4be416e8ecd1c4a3adc2da8ec32dd6394212ac1151d6210247618255035e5bd212ac025003e5c4c16180d906ba3acc99283551d9a57f475d850d01b60d4475f82551d6e045475880810a2e3d621aec3551d9a0c0408a8eb10346145c1ae8ec506aa3b34012801f2e260b0c06c80db04aa3adc0328081016e041c016802b0fb21f6c8cc885108e639043818eb90d8e496228bc4091d860b0c08a8eb10102045c05b802d0cf2121489b848724da12942538ec91d963b047638f8f1c4911ce08a8eb10346020405b8025003e5c4c16180d901b6095475b80650fba21242048ec306aa3b3408b802d0f1611cc33c86ef090a44dc24384a51d96218c763447384aa3adc03281151d62020405b8025003e5c4c16180d901b61f648cc84091d860d7476283511d7e046408b8107005a08fc720834f1d720fd41c3817f0bb6137c36c96dc88130d547668025003e5c4c16180d901b6095475b81151d62020405b867b0a2e11cc75981a3255e10221cbc01108ed0d761aa8ecd004a007cb8982c301b2036c1a88ebf04aa3adc08a8eb1016e144c1ae8ec30cf611cc75981a3072d11ce06d92f9264a5bfc7288e2486bb11cc3c583551d9a144c012801f2e260b0c06c80db04aa3adc03281151d62020408b80b7226e3b2c0d7835c88e70d547668513004a007cb8982c301b2036c1a88ebf04aa3adc03281151d62020408b80b7020e11cc761814f226e0fd47658387035e463c4c5447386aa3b3412a8eb70cf611ca1aad71306a23afc1aa814f246d11ce012801f2e260b0c06c80db06a23afc12a8eb7022a3ac405b850f072e068c75992f9264a5bfc3d58e24872f020411f9657069e5bba1aac025003e5c4c16180d901b60d4475f82551d6e019408a8eb10102046408b80b7005a1e2c3cc879d0eba3b2c0d783551d8a14441aec5dd0fb2209c30443558da63e2a161c2551d6e0d741618eb903f214141a88ebf00ca04547588081023202dc0839713072e3b0c29485230a563b2c2fb8ec51d9a06bc2ee86c90fb60d543f69231230647d41d8936d17610e5e2398ec704aa3adc1ae82c31d72141403281151d62020405b83971d9a14b42938ecb1d8a06bcb81439783f2141408a8eb1016e00dc33d880b1c8220d40d783971d96107c2928ec488e70d741618eb90a0a03141a88ebf04aa3adc08a8eb1016e009428e921b0a3e3b0c7668ecb0cf606bc720435da5f23894073910c85870d4475f82c31d7a0d7cb7442c38a0a095475b8065022a3ac404080b70fb21f6c8d787dd2332460c8d6883d05863b341ae85230a363b0c763867b2df60e5e28296ff08e50d7608a8eb1010202dc28282551d6e01943ec91990fba20f41618ecd235e46b406283511d7e041c00c802b1d8a0d54149838713163b2c294851f1d863b1c33d841f23de11cc712848700f50d567628ecd0a0a) (q (ReplayFast.packedGroup 6 0xfec3b1874705da2c141da8a6328262eba37fc8651ba91bf6016801d02711bde096812f13d11a4e349812d025e27c2349ca5902562e92342c685149e04ac5cd4685825a04bc4f3460796562c5429a8aee89b7146c27a84da8adf1744b324517811a149499e45118aa2140a263c1c322d5131619295d4898757ec2618f1302ca394a261c15f02b238e225cce9d092e3a8a255c6590ca61b12179c7c70f7a205c42e8e4f0a660bca1a2c3451f4912a61888215285609d42368193067111de2be8fb688eb23d42c282d5220e1c9430e92f287e71b9c398436188a216aa1aec6e52c390d4601c84aa85eb13443704281814a030c07b856f0519099627d82558a02094607b80a4847f1d643a8836c83f3142c0da885482930b849a0409589ee025205dc10f030d02be1a987b4811303b493540338e421ca429386e0800f526c7bb4005a5f23894995800525f2389400380ff2e123aca007c62f0c0d001e76492f91c4a001c24d800f1d8d001e0038ec30b6a3b2c76492f91c4a3aec0198eb7000a036c3428843001e3b1c285862b0a7a150c28b93310e5e3b047628ecd028e1a24288400f9d924be471280050202059c75940079d7600cc75b82bd000e1ef44159195001e0224263823d002211d2044c0070f7a20ac0078ebb00663adc15e92f9000a46540578ec7020a1424238801104760d3c8bd400fa5f25bb2003c0af2e26054c97c8e251d7600cc75b800501b602fc05e80af069e1df40038ecb0b5e3b2424986f700e63ad401d87d3040226d47604007857a4be471280050a2a003c0d48eb3264a5bfc2ef8255000e49dc405400f800a036c97c8e2500c200342638ec70922003a019c0af2e260d840a9400f8fae000c2ef4005800a3afc97c86931c49001600780050fd63b0a007c0331d8e02240028ec300de4434b788eb7057a4be47129717015e5c4c05d8eb9001e3b0401d8497028e479c3de808500164654762823b0a460d3c964880d1d7d003e05d8eb9011600cc7638089000a3b0c037910d2de23adc15e92f91c4a5c5c03097130842003c8d780851d8a148c96480d91d7e0b6c25c80051d860214762852324d9003e05d8eb9011600cc76380051d8601bc88697130292003c24292c901b23afc16d84b8801f46dc97c8e2500c24434b8b80892de23adc15e80051d86148c76280850faa1fa42948ecb2692205c0198ec70a563b3439782f507ee035c05d8eb92e2608fc75f81f90f160fcc975834f070e0e9411d8eb1001e09440bf41f9a21a5bc475b82bd2e2e4be471280610112001476185231d8a02143ee885300663b1c29481f91d9508fe88696f11d6e0af4b8b92f91c4a018404480051d86148c76280850fba214c2948ecb00663b1c2958ecd0f1a07e69a38ec8817700cc7638089000a3b0c88696f11d6e0af497c8e252e2e0184b89808303f239049a791af0cf2205442887c1028e3b042108149119632a42428ec51d9a035c364872f01760a0437f83f7078248c475f4149a5f2389488696f11d6e121c34241478076125cb80403380660014761851d00de5bc475b9713047e1fb49648eb9029220e48db814723e9052625480051d8614741328679090a10640a48ec51d9a5c4c037823f0fda4b2475c86c9011202bc43084c30bb6138492083511d9606bc0c38eb086a316d431d8f0e84cb05247628ecd000a3b0c28e971300de12a411f87ed25923ae436496f11d6e07e4044910d057a02bc7148803101646d441b882305021bf41c3872d0ad2138426285db02ee0d7211fc1491d8a02140028ec30a3a0224037910d2de23adc15e97172e260d44720823f04c90d4688696f11d6e0af4b8b81491d8a021497c8e2501120014761851d06a219e423b8ec8847f022488696f11d6e0af4b8b80af2e2608fc1a7880d86a65c3a3f6cebf0fd706c40da96f6895300142528ec28293001476187ab000a3b0c33c847d09523afc0028ec301124434b8b96f11d6e0af40a48eaf0b6210a428e91270fa702bcb89815306b63af2254c0051d86147403792f91c4a4434b788eb72e264b2475c84a5119619e42548e291d82465401d87bd274a126476447ab894a232a044d2f91c4a4cac0028ec30b6a3b2c285851901123b1a0a3c34f015e5c4c0a3970e898f19ec0444005a5f23894b7580051d8e4434b788eb7057a4be471297171ca202260198ecc800b11bc88696f11d6e0af497c8e252e2e5c4c8bf80050922142476687ab0cf2022475c808b05b603640358eaf098e1fac042886727f23b12263c1b1101a3afa044d6f11d6e4be4712910d057a1424b8b84910f5619e48bf8ecd08de00140fc87d31d7e0b843f6880d1d5e499c044808d1d623b140d7841f1d961e74ada86850d8e204441c828102ee131a406c2e12e2606ac75880891e4a03623f6d6f11d6e020c28492f91c4a124488682bd2e2e1fae03087d68fa75bc475b81f90106142497c8e250922443415e971700c21f5c28492f91c4a124488696f11d6e0af43e9823b101646543de93a5000e49da3e9c1b11d5e0d3cb7944a989521f0c70044a989521c0e27985688bbf1244b8045058a12122491040059d863adc0028eb525363b348bf9714800b0af4033971f0a0a5be476685270a5a3b147658085083e5bfc8c880af2e2606cc75792f91c4a588c419883523061f142ef80048def00e406d80728d27) (ReplayFast.packedGroup 6 0x48de284971a9c9f00d472752338a4e4fd2918c77524dd06fe2be8e7e831b06fc0c644f981ee13e2911d13b2af13d1e3be8f46a31f4f8cabe496d891225b28aac50d2a3144860ac95bca1b31df4ab14cc38caa330a548c3271521434e050941ea1a3015c8aa50a5a4c64ac2750c139027a01644b04e9d80ae00c498f8237089e58ea74dc055084613dc23347038a361c0a74cc5ed22412f6616d86d7257d12e625c8e9d0926123c2458e9a897312e45ec8499092a3a825ecd0d109363a6225cc4b921a52f5e9ed90a4893f108424f4bd58f061d0c3a38667285e0cda42fc5c910bd2ef62eb916097631e043a1935890bf15cc7a9885f0bc12e8ea5788988de70ba4379873297271874944949925bd2e0e2e99402919f233c5eb90d927de2ef25b7c723243927be2cb87490ccd233e35f8bd513de233c5b790d9177a2e4c71b853917052e4e86c8bbd0baa2e0e3618b8296b314e45a0c731298a18ca58cc7750f46535c2dd83d929f5233e46790d9177a4f2c2eb8bd6919f27bc86c8bbd16b22f544678bd90eea2e4c8c78ba3119e2f643ba90d9177a2d645ea92230bf24e343cf87a316820f648758bd703aa18e4b02853917622e0c47a8b18a44743648b08bbca31f2d645ea90d9177a463c9288b83232314e4a3d518f919e2f643ba90d9177a2d645ea8b93972614d431985f90f3e2be63728d86919f43645de81d50f162d645ea86390a7214d45c18b9324a22e8c09e812d119e2d643558af8979f08fc33b4b59979e488c5c186bd17ae463c5ac870d23212d668c789ef25264ea4b4a83b907a22d045ac8bb0a31f2f3c9118b830d7a55645eb4bcf8d7e2f5c8c7915d179e1c349d490eb1681463e35f918f17ad488e86c85d51779141641a8504a4431b949f1521b83ba172c31a50d9a1b22f5c90d838316de0df45a086a50bf2184c5ec943d22a1486e86c921d17ad47ee124824d0e4947d61b6836f287e0a9a8f7c1750bc5436686c86a4a3db194497d51bf83a656b28dbc24d28e5233623e87790afa16ea352c8cd17b21a948778bd68d4b1ab496588cd179e1a945ea8c6917b12be65ec8bd5179e1c843778f96919f4bb45eb48cd919a233c57c92ab16dd2be631e852f0d4a2be48db41498a42052257ccaf90c7d46de5ea923d0f492d669bc8b58a33f49940a491e0a32310445e75185811e067a352d1850d4a233446788190c7e49940dd9680978f4bfc2be8ec90b451a9635291b717ae2f3c358919f172646445c193ed178d46de8c891b717051a968c88b830d4a2f5c8dbc5d9231d467e8c29458a32315748c2863ca31f4bb45ec5189886641d28c2c6bf17ae43663099558897312e486c5169903215a431e514d82620662886c46308d2015427f5033a066441e7b391caa0670c444438a5c91d723ac70d86f51c3d23ae37486ef1c2d202670e8e230dce38823d6c8eb1d0519360fa8065053a00fc03f88030c9a1f243dc87ad1012049410d50098ef217027d2c37302a53e3e67a813114593d6604b82a49e4b196432e82929e27045c1974f0f856e0ebc4c44f0789a24f642c6813b00b201448b44ecd8dc21b6c16d87289d970ddc09e4ec98c7a521c31f4ec78b820434aa64ec5a35a4932761c28904193b068098fad02b639da16ec2dd049d3afe1dd914e9d7b074c8ad4ebb8c922282391c57d25fe168c02c8467005a109c21085bb0b82071c0a9872327393ae61dc923e9d6f0ee43d34eb5a5261b743e3c3b90f8d3ace30e8eb18b0a4bca757d15925da18b41fe4ea985ea1d5cb264ea386224532729c769061e0cdc98081552b59394621994e49c8348543704e2b82b605747154e29825604bc50f4e258dfa198c8a0801b02710a0632982f508e645a40fe8053055e0a026e9d5ff1f5623ca6e8c7730c2e1c7638e879e9b034e447ee814f26691fa629287e899f7006c015813a99c30b7492a4caf81864a0263ec05924913106b65812d02562e82553c0f30151291602a924893431c1c9d4498b81f246124c2c7730f4525fe91187a292ef476c7d5815290cf0eec1e48ce0901f03ac1fc8389101d218628d84d690bf138c3194853891a214a42bc5df0a124f32429d1fb2c4505c6042817083db02f406381ec8aef09d490645758226516a0e8c5c70a7210f4474866d0b2e18e439b964f042608642ba857703be0744174918a90a310ec278483da06640240c88f069067043c0db81869063594c0f5902490571c1c9494825a9e631b2411c02f05160a4416d8f86903f198417a48178e0e1e823f6c70b24951f7622e85a88dff1e1c37f87631ba21abc2ec8d3e8f8f09cc1c646ff8f8e478437f87c78ec21ed46a587610ec61abc6f447b58bb21e1a37fc6e50f6a1f1c38f871d0e1a1bfc3e98dd30fba34fc3f6897f0eca30f44a483e907ae036467b873305ca0bb458086a31b9e3c246c080a31fb2083c15b827329f91fb63e3871f0f6a1c3437f87d312fe252438e8fab01b21f7469f8dd30dca1fb467b87310e6614bc29982e505da360458080a30d46373ca91880d856e0ebca2284fe8fdb1d0c36683ab195e09d41d98b008fd7140c27f87e98846137a3eec6af0f8d1f5e29786428fa71b947e992788f8f1d8c6e887630eca3104309926507d20b847698da10f8e26846a147c7930a25da3dac7630eca1c4c3838de5188237443098ed324ca4e346d083b919f6))) (q (ReplayFast.packedGroup 6 0x277a36cc8190c7e06dc90846b7acb604b40958ba683af0ebc0eb93c5252a182c94785850b7e18f42e187790f550d6e94c92fe83af075c3be83b3075e0ed41ad875f0d6e0a543c186d88f2b573c5af46d9a6561b645468e051a3a333c4998c6c8db353cc36c8bc11976341c627956f277217e49d746d9a9e61af436c910722251b668a58a6c8d7b27cc8a58b728d6f075c3be87790ebe0d6c1d983af076a0a54412932b0f2a1b6435b8b0711ea1af2583ca2b14db28647298a0a8d7b1af42e4958e8d7b3abc50f46b7a6561adc47a87930bf24b740b586bd2382563c2e48c7291eb53ccabf958e8d6f452c66094f32afe1ada36cc8f50db2452ca79957f25d91b664f986d90b92279247acb7325da17245b2482587660ebc1da835b2656075c3af87790efa1e5441290ef178120960eb877d075e55bc4128a172826328a412c1d70efa0ebcab7835b0ef22094a098a73082229b2412c1d70efa0ecc1da835b075e4cac3af87790f2a33ac5f493410bf24b740b591c08f2b1e545e18a751b6655bca09479591ea1e545168b75296233d23cac795113229723cac1d92b1e0ff42e496c283af0d6c1d983af26560ed43ca81d711ea4cac4128b0714ea543452e4b0782562c1c54e8db2904b4cac5e18b5f1752172499241d78f2a16140eb85f106b60ecc1d783b5104a4cacb299315024217e458f8bc30bae18d258fcb07239632f2583c5d7160d24ce0ec936690f755bc19b4825a6562f7c4128cce8f2b16140eb85f10bf20d6c1d983af076a0a54877879510f624cc5f28b1e98e317e49dc4be5a62a1614750810d0b822f9450c8ea313e52f960ec8be51222244c2ea8637192a0ff423e83c7080245548c74be587823a8c2ea8b8708fa4cb45e84b1f997646fc53949338b0a17c42fc835b07660ebc1da829518e20f043c9874729ba2f044438a7290f7444c5b98825a8c24c523cac5850be20d6c1d983b5052a1e545f291128f2b0ed41d983af26560d6c2fc88251266296cad0887b0f2924ce1d783b506b617e490d882490f71b940ec863707fe14bc172872f0e824baa412cdb1178232eca248a7283af2c7c87783af104a426c1ad932b076a075c5af8cbd262a4cf20ebcb1f075e209430f8185020e17b484d85f9252a05ac1ad83b326560ed443d8b752582470416289331a1228b498a8cf52dbe3e3c8a690eb1e3618cc7c881a703ae4cc243dcb1f075e4cac412909b0bf20ed443d8bc313ea50a42e49315175121ee1d7932b163e46ec107816b23820ee496082730622209430f92c321364a542c285c1262a409c53a869f14ba1724165887aa04f504c9a3819b0802023c17282b6963f0ebc412909b02d60d6c1d9932b076a2c7c5468e0517be34740ec9315229a373258fc3af104a426c2fc816b06b60ecc1da8295262a2c7a638ccbb222650a450c4b1f98e232ec8898a1916ba2c7c6554c7197ca0f0481f95d297cb59048e58b7291eb2a345ef8ccf28923732412c585075e4c9a36cc9f325da27d235ec6bd17e220948e046bd8d7a47148138d1c8d7b333c88994bb14311ade97690eb17e51aae1dd923e8d3f0f041dd8a0c86b70ebc34f932b06b51a7e3b78585278a182c993435b875e0ed447a869f07661adc1ad8b4d13ba2d3c5a993cd0d862d2a1adc3b3075e0ed447a86b70d3e450c3558cad075e0ed434f83b318e6328c0ec876f0b0a10043c282e517ce04f40f58bf71e6e067c0cc83370676023c0b5830d041e0adc40e85f10eba1b641ad46ab8d3e1adc8a18be518e2320c63b93cd18de1af43558c7f26da1bbc6c34be58d3e1adc8a193990262504c187956f06765afc5f29401041e10cc21f816b269251fa8a1ca172a1a284a35bc69f22864e0c35b86c327b646fc5cc8b89279a2f0a9edcba919822e7235bcb6316d22d949e68b610d6e1aac5b58ebb16d94f3621c85310b8e167c31c819509e1450e8a1869f8ede161493892ff243a1a7c97c93d90e46148c23e926ca2871b0c18893cd2826450a9e6cf2f1486287c52894d114614c969c19325178646fc5b4532583aa04b48b0932503314e0e4fa89e9249a277a8a1d1cb0256297450f924d14a13cbe1888f2e91eb0ebc35688f48b7b16142de48f58d8623d4920876f0b0a12142e092952c9a450a9b6cc7b19de512451351438ede17049cc86b92a9a045c8a1534f9c06172c6e552eba5d6346c71195ad19990d6e3be94cb293223dc1ad85c0a69b10f44ca534b9bfa37fc1998e04a69319dc239964685970b2c1ba53479b66076452e53419b664ee4617533d943632b4a588ccea66b07740e98a1697ef04ac0978a128b7b16f42f74be598562fdc4fe8cc117c94cc628387b0a657161430e927b0eea4c9e94a85bea64b17e4a5353019eda40740aa8fb8a5f31dbc74085c085930b24162904ea5d7380c9fd8a8aa59728740ee8a348b7b161496e92950b794b26870824f05be587234fc4570b0a1dbc93892ff08c2113c9ec91330d3e16f4ad985c0a55f50246ff52a9831e56b294dd3c50c164a2c3204cc183b256b25f6cbed19814a669e2860b28dd4a262c2861d2d2a49ec3ba92df252a17149c1871329314a063839694a4ef0f048e0526f8eaa1d6cb8c526b8c464c9a92cc11b031505260808148a49b0774ad64977821a25da925c0ed2da54906266969aa3fb14348fe523d8a1e4a624c5c0691315) (q (ReplayFast.packedGroup 6 0x6fc09c8111021a009402f92710afa05cc3c582d103ae0ebc1d98295012632bc05b863d0bf21854308933f03ce0fc407c816d24da048c97c93cf0dca1df49f1838529e6425a0b6c57d2d761a0c80441238c7a184497f81bf0272043401592710afa49b497c93cf0efa0e1412790b11d16429c85c906122fe422205bd0ff1981024e97f81bf02720444086802524e215f431f86450c2a08d487e84f9016e16cc88095710ca2127c27095310572048c7d390351cd23ba403181ab17ca024a091c1911c563b4205bd2710c8a13e497f81bf027204342be92f9279e1df41c2935c815f05cc3c582d103ae0ed41d78295027a05fc30a8611031202bc03585b5016e3cac7c6808100ce048c32287cd1e7a587c15882b5056613e40d18f911ec23d247b48f890a1e107c15d81f7008e03ac0b68f548247019c1d781891e5601ac1d98295195e18ec908911f255a0fc47c980db01fe391479c80050a123da401a81ad057e076c8d582a91f2102de1d78189076a04f43c583b306021a140ba9007016e32bc956860307e23ce205bc067075e0ed4180868502ea22040c4813d0c8a1f34b0f82b1056a0acc07b80d905723f6c8058ff91fee3f94075804303ee073c0918170815f0ebc0eb817f0c2a06241da813d02e61e2c16883b3015e0fb4ace83f105a60d3c0f382b905c219143e6961f016e0c0434b81750d0902de79e8f2b1e363da47cb8f910102068c08580eb0a261ec2057c3af03ae05fc30a81890c220ed409e81730f160b441d98295015e191490880db01f203cc07f8f390c063cac78d8f691f26391400280b7057e00d47ab835312c61f7c179460386020f040958b672c0a2d9205bcf2b1e363da47c98e45000a06b403182bf006a076c7c882a9205646ac42e8f970a121f2c7c691a12dca02da154c4e109d2317c7c441db89ca2c1a057c3af03ae06241da813d076643fc3e680872c3e0ac415a82b309f203dc15480d9015e0b7c36f86031e7a3cac7c18f1b1f2e3d247c88f6100c607dc0ed46038d2e063c814901907120c02057c603015e1a5e7ed81551f4102be040818f02123e9c8149035202240b480a8063083a010c05746039e7a3cac7c18f491ec2203c7b442a9827a01a443f8e5882ff0ed40b982d103ae0ebc1d986d90c7e073409e817f1e5604ac09683012b5a2d920bfc63f110a06e42e181bb034218f409e817f02ea1a147c183c107922d9c5fd9399104905fe1808f831e360aa40858c7502fe0f0caf04301825604b45a742a99f2a3c6c3c685dd1f2e3e44a229105226a133cb0f8f610aa25a7c16286790d2e1f8c7ab417385a218a40eb83b5075e0ecc43781730db218f431f8885034206e40dd8fab0256330409e8d011e563e0c78d8f95055232d49b08cac85530eec0ba89630f6e180a0b9c17310de584c168417390ea19140eb83af0c2618540c4886f05a20ed41d982951906245c48c891b196a074c0958fdb1e7a05cc0b7813d0afa168c0df823521fa13e409c90351cd23ba408880dd006a2f945fb84bb19962d8c80d82a906021b7a5b1cb6305720afc1f8902897ef246c48c8917193e46ac15c953097cb143c289903120721a548804b639dca12d243ac1d7075e184c43782d12c2632d443a92ff2c0a32b2583c507235521d616883b3076a21bcb09812b195e04f42be85a3037e04e489981110766184c1d7861507e2184476a887517e5220e0ba812b033121d63be83752c524f3a437c2d103ae0ed41d783b310de184c5ba8bb716be074cb028ba910e34bfc090915a90df0b440eb83b5075e0ecc36c863f110a06e40dd8fab2c86446c5ba8bb716be58140ba8ba920064e743ca42d1876a0ebc1d982d110e221bc43a8b6313e921d697689f30ede21d409e857d0b4606fc294d2f91d0214a243ac875028a4e6444148859032079c31f488393ba277c1e089db062e1da41ac487593ba277c1e0878b10ea0fb47c18fc1212e055c7514875a5da4e644f942d187660ebc1da81d710ea1e2c16883ed25da220c97f9399160d220e442861507660ebc1da81d710ea1e2c16883f1019e03241f6877d0c2204f437e857d0b4606fcac481390eba3a84af642d1875e075c442861503120ecc1da88751ca619145f2857d0b4606fc97f90fd0242017c09c8025021a04448e58a0f05a240a47ed88831f4d0b461688e9702b63f02168c3f9078619cc4fb92070efa0b441ba4be5827a38a45fb813d17ca0f0484b8f8302c23a8e1378e969c5340a479e8bf7078238a2729c3af03ae22141d983b510ea07347518e5317ef28545098bf726c13a8e308857d0b4606fc97f8121027244cc0888ea325f24f3c3be91cb070a27dc50783c3212d3a8e2be85b31d421d72442c3b3075e0ed40eb88750db218f440c863f039a48440dc81bb198204f44428e53ab5a2f965108a1f1c524d82442ca0f17ee3c6c7c18f2b11070f0c8ef487591062f9443b8a1b10ea2d8a441c88511062d8c5344be58622394c3098be52a2a2972750c68324d9394e31e88190c7e079c0dc81bb1f562f9452e8cc18afa440c2d14be5ad924d825b1c775163f184c3cf81498f4649e40a4935e8a5316fc37e84a1027214a40889126960f299c35b936114b529b6b028df0926712ec5b14825904a33fc67986b726c1209641287aa91eb15cca0e48258256472c9748c728f57288450f8a2b239a) (ReplayFast.packedGroup 6 0x5fc0e783c311361a520e7cb5d039e28620b9c229076a01241d783b303ae024c0b98bf105620ebc8778bf282e70ac40b983c104b217e434f9369141631140ba92768d3f45645a24695950e18fa158c7750561024e02483b5075e0ecc3b7869501260ac40b98bf28563184c3d1935f055306ec4bf41738552048497f81728553472c5a340938d2a08a404981d7076a0ebc1d9869f0552185430981890562584c81986c30b9e2902158c9f5176e3af4096812105611a7e34a83b5075e1a7c3098b5f1dba286a34fc3b305511a561d986950bf20aa234ac0490ede0ed434a857d24e22f1c74085c10c221ab4936469584524ee4024822901260ebc34a83c117ce1b0c2e795a48d2b0ebc024822903ae0ed434a81ab0d3e2ce44ed937b166d1a7e188812f13fe30b434bc1752ba51a561d78049076a1a54a818b2e8d2b01241da86952a06276a34ad1bf0451180e1dd93788b6718544e645298ba2176451842b1a5fe0ac228ec1651d05144e337875c89f30574716449f87e20b4ca4542b185622ea21f7c51d07dd10ae309888485e705d46d281311769096612c863e857329742e68a4085673ca444a4259839a56b2024c0490efa08a404981d7076a0ecc9cc82b3027a0ae4179842b0c7a206431f9329110a073406380d502a206ec4e6919f0b86590c1ba85890b0e578c12c95e5048a0934018910100ba023c0cf91cb13e910ae309842b14ba1744546442b83a610ac2e88df1043e2f7a215d15b1b4d0bce1da82f30c260d4eb648a5d02562ea215cc3b5045201249cc82b305721adc9b582f38efa0ecc31f888502a206ecb2191c68573012411483c1076a0ecc0eb809327320acc09e877d057217e431f888502a206ecb2193091e2a0dd412c815f1c750ae61e082b922b22ed475e89f285730f04a8142b38efa15f40df92ff24e204e408694db279e0ae42df42b19b4e29740ba82b280934e6402442a9855218f2156c13d037e04e213fc1d31e1638c2024c3b5075e012443b8915117643bc48d87831da61d1c3fa8336809309fc308877d076a0ac4024412396ba540c6674049876a0ebc049827f0c26012432282f31956173c64a855102460ab435d843f197d0bce1d782f321de32b2179c5d1012504963ac8757029e047a091cc990ba23272024c12301e609fc30980db0452075c30880490efa024c1da8125056315f40df92ff24e23a042e08ea1085504961da81cd075e17e414a8ecb05e60ff41808199000a10040d682bf0562049419d83371dca00fc3a687470f0632cc4888ccf0bc212d487a91aa85632d3c2e88b5c855b32ac5ae96bf1431048e091921084ff048c1d98884824701243be8093076a0ebc066861502a218f431f93912c86170c66081cd037616242c3837502463b2c1798259048a093418080312202461402e4049809218540a8863f2c865a32024c77d076a0ebc1d988850c26559402481bf25fe1bf409c9589021a5762024c3b3012622143088613075e075c0c48229076a0a5409e82f306023c9c04080491c72018415886451eea4844074959d01e603fc7b680051ec606b415f803503b63dcc95386c706a60ab47ae827f236a1f5428484c30b6a3dc21a9cf6300c20a5415b944522aa3dea158c3af076a0bcc180813d0c76074c79b4049876a04f41d781d703120c0479382b106a6012400281911e6d0d4e7e2864485e7284c2e88a18856303e4908422985e60ac411483af07660d4c24f830d061e4e745f0449f84524bfc0908337056110aea6d813886a708a497f812123960ac2179c3530ca60bcc114927105620ecc1d7843325fe04848e58c79210a31ea1a9c2f3045249c421383b525fe06fc1a98e250ea24f442be845725c204342df841fab663c421a9c427004e19bc33142f3845249c432382b107660ebc21992ff0ca2048433391cb18f10ac61da83b304520ac45b98ed321de2dd215cc6111d410ac693892ff037e15f43b7852885531dbc15485c32c860d4a154c63f03722212114c3af076608a40eb8ce9143e0ed45b282b10c7e31cc0e688828453024c15893290c7e206431e81d7076a0ebc1d982a9027a1b6444280c701aa06e40dd919f0b86590c88d82f3083e08a42ae855108fa441415c4229845205d4096842b0efa538c1ba824d24e510ae1c28f26883f1dbc1a9c42b094a1ab493942f38b9e129463742d18e2e4a8215cc63f039a18f42978ecd05a20ae45168a2918d2289a15cc17505710b466418c7f18d231ea15cd14d256624cc35242a994420aa463a42b18126075c1da83af07660a542fc82b119d217442e7950719fd0ac61588c73056b2d94b098a1e856704ac90e819902ce09bc71742b18562173c3d586c314390ac69bd85d10b9e444c3618c6e855351245b342299456173450e421f82ea453205bc0c92b1202da0e7c131195506ae59789f702622f9a0bfcb5f143604c46564173968e05c65068131187505b605792028247087c1148030815f1a7c0578a2c816f1df48cb8a96815f0f244fc409383ae0ed41d783b3052a05cc3c580af037e4bfc938813900be1bf4012810d0222043c0498fa1024643f405b8e6102b63f6a091c06324e215f431e8645201a18543088caf03ce4ab41f8933f01b603e477090031ff2398415f81b1006a076c8058c5f09c249448d5902b0a12403c80386950909024e05792ff076a)))) (q (q (ReplayFast.packedGroup 6 0x171c79e42ff83ae01241d783b502460bcc0e880a307660bfc52f8d9f0d8634fc2e7934d0d7b1ae46e742ff85e60bfc50b8ca3026207ac09e81d31e6e0df443d42ffac26294409793610b9e58ca0e8c0a30246051402483b5075e0ecc0e88c771446341c179944919d507460eb83b30146048c0a283b503a233fc51082f319d20bfc67c95070b8e4d3217fc1d103ae0ecc0a286b919fd07460a283b30d7a1bdc68d86b50d7a05141d98d1102460ecc0a286bd0dee346c1da81cf03a20a54889817519e6048c1d981451a2a19242be80a3052a444c18892c121ce09cc333820f086616a417f8121056e1c8e047819c8def0ecc0a281cf0d7a33cc2be81231a2a1bdc68892f121091bde1d983b5028a048c0e781d1052a1af4889817519e63454051845719be14e4960873104e61b94373961d1a311af61d983af076a051409181cf03a2028c1798c7302561fba180c53907e5074651582f3143d073e7ef80a3824601240eb83b50766028c17981cf16ca2d9c4ef862d16d1073e1d783b50246028c17981d10092075c1d981cf06022efc5d9862d17490c060f586c3060118b62e59604860304f410c862d03a60c0479e4219843253bc5ce462d83a61af4a02862c8d7b21bc5bd42f38afa4bfc93892f905e61bf425095b28c5b2eac37b915a839f0ed409180a313da1b0c35c89e1039e27ac4f285ff887a4212179c76f045315f443a42198baa172c5bc41d18d7e028a0e7c76f0afa49c497c921d1d021c8c22595e88147048c0a283b517a2075c02483b316e60ebc5ae89f3178207645da81cf03a22f6c10c88cf0c9e236446a8637066614bc5ef8775246208a41dc87a11f561b9447993a7172e028c3f54229828a0ed41d983af03ae01240e781d117b6048c5e88b7316ba27cc5e081d9176a05d410c88cf06662f7c91886370a5e193c1ff82e50e821b949d38b9729121faa10ccbc104320ffc31b82e50a5e1d0437287072b0a2f7a10cc3b9078220ac5ef41d196ba27cc5da817516e62f040ec86370a7214d45c38b9724a2454c5d341cf876a0ecc02485f9028a075c5da8bc10bfa2f7c3ba87a307721af2091c1450092075c1da83b30ef20744356812317822dcc5da81d9039e17e42fd85ff0bfa2f7c3d193a10f3e0ee43728713119e0ffc1da8bdb075e2d740ba83b316e6076446b88d3052a0bbc17486a30faa2f2c3e4915b230212ec95b803d0139073e1da81450d5a0ebc09181d103ae0ecc0248b5d176a05d45b98bc103b2454c4388ba6824701240a281d70d5a07443bc83b3052a048c8898cff062205d40e78cf3071e0ee48a985f92ae61e8c68e41db8ae605d48a985990c5a456a0e7c3b3028a1ab414a8123222607440eb8cff02ea012468381cf1a3a0ecc14a9113258209cc4a992ef0dca1b24b008d18839f0ecc0a286ad052a048c88981d103ae33fc0ba83110092341c3bc838f077241443d187a11a3617e437287130bca346425d8ce724a223a466f4123828a1ab41d781cf05e6048c0b7ced517e1048e0eb83af0d5a051417981d1009232ec11481cf076a0a5443b8cb303b2333c2fe819902de24442be833b066e1d3418689d3197e048c10c83c50c6e067c07181db1f4521de3568145075e0bcc114857d152207440248cbb03b2073c3bc833b066e083c18696bb0cb2452c1dc819f08021e8404782e51e1d0bce0e791ca8453073c024814503ae1ab40e883af0ef2472c65d8cb3195607642e58259262e29b20e7c049028a075c35681d1076a0ebc090813110ee3d9c0e782f3045121de97f8db090eb3a042df486fac0a2de2412cd9f1d7e30b23faca132b5a29720e8c049028a07443568a7283a30ed40a281d10d5a27ca0e8c6ad075e051450c8311111e224c1d987f50d461abc3548a7b147e2a2c0e8880f866e3d9c52d47f58d5a28aa3efc775084249ac24246d98a6a1cda0a2c1450db250e20b9d5a5192d05a62088bba828b0ebc02483b50fbe2d4c2eb83b316924cd40eb8b510db21e040b48f9902e61d8c0a28b4f16ae15f44c347df8fbe01240eb83b507661b649f78b691d7a2eaa3f7c1d522b51f8e2e493608fbf01241da93ef13d11f1e25982cb8e264a8208ec18b023a00b416547b7a7e21e1a36cc3b500921b647b393ef0def1bdc5ce42cb8efa49640c4943f01aa070c98581c1059612123d8d589006219849ce47ab802e59ca3cac12b14391b6609586d884b3077412c914e8db31e1c2eb804902424bfc0978a508d3f1c4c54087c72c010966a60863484531fbc8dd92c105ca083c1399489056d05fe0958a1082e70ebc1da81d700922d4c4ee8b51169607640b9940316b505ce1da83af13ba05cc5ab8bbd0bf217f49d08b5e82e70ed41d7899d1695024e21984728093075c1da83af076608a4024809302e605fc12c938102424bfc158869f0d4a37340988a8c8d4b56b40e68c710c7d09660b9817f062e0ecc1d780490562024c0eb83b504b20cdc34fcbdf176a27cc34ac175238909669c0817282ff05cc1d783b300920ac40498229076a05fc35282590d3e4bfc2be92711d9217e4a474259876a0ebc114809307660124158817302fe1a9412c86948d4b3b545ae4695876a0ebc0bf83b300920ac40b986950bf2456434fced516bd1a5634a822884b30f0c3ca96c32836286a0bfc3af04520ecc02482b1012605cc1da812125fe) (q (ReplayFast.packedGroup 6 0x34ac56a8d2711f2334448ecd25111208541d88b76915b028c33988ad11da34e456b88f919a634d4483c889042a0ec45bc48f9a6ca2552476c43f11a9238e3b6914891ab23048428adf27ba2e02460c381222122b64568adc916753a429a8d4d2a822552456c76d0dbe1b948a48d5d12aa3362448d085170228e4098859c90ff421464746e38b361b14339c6590e261b8a2cdc59b0ce61db48a293510e36028c145467385961b122cdc2d901460a2cb108209244d0a062cd87530501166e26886530dc20e7cb26458d814213fa144c0ab0e7a014c2394281802a5a5c32982890501143e3ba81f085130bd422f82890736163220acd3b2a72357a1bfc9e1042a28da1b0c35d0eb90cb6196831f02710d7600a921483e300543078ee3029207c2142d6831a7509fe389828483e3183c3cf41ef802a0884a92865f0b19056632f964481a309cc1ae40a78e264e7a036d3a1191d01ae13982a080d31dcc4c2879f07721b941c6874b0d99017e20081d30b4628c2010c44b0b45007e1d28188802b017c00a8383243a005602f83b1002a007c09c92ff0042017c00a801f027201ac034887f098601b420a80a680db017c0358069098610549f2402181a2017c0358069003e0054010889111aa04e4261837b1dba23e2010c05f00da01a40ac820f04e200841bd81ef0f050566068801f002a056409c92fe82b3034400a801f028201ac034815904ce21fc7198f4902be3c320acc015003e05040ac41ef8eca1d8c35788ec8043017c010837b06fe238c4608edd280d05660358069098503461d8805e814f3c2c27c80a6819f05ac35540cda32a1ef49d240bf8bb6135a037c75b0b51017e01080d1017e017c0f880cf12a20334037856d0042033499483610c26143a067c05f0d861abc4d6891d265217e406789b31cba184c4a4856f29b9033e48e806d00d61e2c13f40cd8d5a1abc4ad406f924e008402f826b01a2033c06680bf00de01ac3bf81ef20124ca41b085850a1e24ac30991eb02b1143e357895e86c301bc03593291e2217e454341ef80422474037806d00d601a44a884b1265210cc2fc81ef136609fe8ac83b927760f0447688ad120d07be99480cd017e01bc03580690eea397430985c112e607bc2b785711cae166a0f8c05f00421aa4360895082b3033405f81ef1292017c010891d03ba05642eb85cb03e1056603780691cf239a481890352036143c9ab405f8822249c498893f0d8209ac4dd805f0ce622ca02fc411127e24c41b0805e814f01ac0348f0b1c960564718405f923a033405f806b00d2007c00a81e71122029c1d7818500be1f34713827e86c3247406680bf003e00540f3889106c2494409d436180d601a41b093e512f204b413f493f8d8624c62088927004251ac1c0837d11c624c49ea893e926353d4a074673923a01ac03482ed0ce63cd2496c3bb20e2438a493c06b00d23d2c1a24921ac323ef248ec9271262247499486c3125a1dd4309894927a221b4490492b80de01b432c8713288d249e495891d00de01ac9948f110bf2249c361892c924f2a1c9e48926950f01bc0369221289524ae49586c1123929b636d86e105b659ba527c2d924dd21ee43d8730945b3724a1647df8eea1f7c2e04a2787d23eaa511cdd32bfe4a4a50dc3e1102d285e272885c942721d4ac649f7812e00124f5c79f07e9277e03f80851dbd17a62f485252b6d0d563178354908f031c1d683f08e03258c423850d05821cbc38049dd8efa1704788875b1339273687485a8933b538c7da458d8eba162e2c6858b0061261e6358d1b077633324b1c50d0e5e150a4a9c0ff081a0c2a499c645037a18f248cc2d11d99245e98f95d70ced244606a84d691d7158c3a048bb848a09c244dc15f2071061e0c383a8911f43dc8be836c910f149c8d94507810247921aac50701da0d548fb43a383820e8a0b6cd271af210f46c540af82da02bc50d487b89c61b2a43bc02325bd107e20f911a90eb17342e48ada90e301a4025951090df0d9c16e480f9e860012404cdcd0b963812306c60d0be51fd604182bb235d1fbe47588088def13fc72a84fa83a31ddc30787a2828b3edc3ab92fa8247198410640a3875e01260a280a30246012450c831103a2203a17fc7070f3d07460918145076a163c35b81d085e7083c8dd41d7a2da1cc20e8c1450246012405183af039f472c50c40498092051409180a3075e073c65d9449220e36c20e7c14503ae048c0e780a3075e32cc188941303a1073e0e781d183a205140eb812301460ebc1798da50fea32aa179c0a3220e075c1d78123028a32cc2be81d1014604ac443830f17e21df417985d50b46325421984571f9e32fa179d14f07720764a1493170bf21e8c667412383a2028c0918049076a0ebc1d982f305fe1bdc3f781d903d604f40958f3706fa54343fa8ed517cd1fd609596bc8fdf1bdc17f83af076a048c179876f03a2028c3618fdf146217540ee82590fe91bde0e882ff03ae01241d783b502460bcc05183b30dee285452781eb027a0774097914f1e6e0eec1be8a008def0ebc1da812305e6074402481d70dee1fbc650482586fa3cda3f7d39910491bde051813105fe07440ec83af076a048c179804903ae0ecc36181eb027a1bdc644914f1e6e0eec1be8c0c8def0ed409182f3027a028c09882ff03a207641d9804903d6) (ReplayFast.packedGroup 6 0xb2c0078c8d1926325464893930866075c37283fe83af075c8c042cb859635242088d430e260c6c43686fe8637226449f42cb801e0c6c1c582cb0b361b246b387130bd51b262b986c919b61c4c37187b3a8ca1e1a364c5730d921b8c3c385c91a9e249c0ba8a348dc700547c3877711722a043cf83e707d217e4a9885e10966443427d46c98dca1c4c6b2895515be0ed45c08311282628e22cdc38b059615cc444820f082235c466f84430eee166a2f5c7770ae6166e3cf85f923de28fa221c6e512aa1cc43998ae30a5e0b944068a3f011e0ed40ba92d5170d0b2e2b984430596166c66f8cdb0eca1c4c3c091e128c9166e87182732702565c6b342cb98260b2c38984b30bc217e49cf44438ae6192422183172431110e60c876311320ac4607438b992a0e2c647871307ff23e43c3438b802a23fc3b189cb17c61ddc3c095a311aa23e218dcd410636356416584b30ae624742f0431b9aba357c3b1831b02ee1e0218dcd5f0ec61b9418cc8990e623534297927882830b64b10887f2cd1003e0a086bf001d056692f81592c35050600781411a3e348464286a91a5a15cc6928939126e349c324876307fe34a47ec93931d9e22b41c58047086e0c6c18c86e50026179c33e88352c450ffe6968d270ec61c1c456438d862e1d943a74277882234d20a0c00f028235046978d492a6a2244a9a870723c234fc2e48ba28283003c13b8141071a34dc69d84bb082234d49d085f90bc21d143c1438d871a2a6c9d085f91ada217ca9f8d50871b10fc54d90851ac50ade25d91808283050400782b71a76104469a93a10e0a41443e185f909660ee413985e10e9a0e3215bc00f0d5209dc0078707087e228484287431ace22648f08d4e84ef05040078d331abe15cc13b8d5b097643cc87d85f9274235643b1864f23c64f0213bcd5f0ae609dc6ac93a10e0a17e425985e084ef1d8c13b4177a81605da13bc70702f322640bbd1e11a9905060078c8d192a3224643843f0282324425d8f530bd646020a0cc89190e1c1c47c8f52801f050400781771a423214694817919a21ab46948d271a4a34aca9988ec82f3347c3568d2b1a4a24e449b8d270dce421437995331112237c90687310e6610dc2218ad5041e12f4139827905ca03bc15b8907011e454c1aa817882ef05040bb82771a5e54d4448427782ee003c13b8a9b1a7212ec8c086e70d5a34d213bc1770282003c69b8129210a1ab46b14177828205dc2cd8d3282ef32446468a9b190d003e0a086e31a4234b46428d2b1a52347c692800f19a21044693817702ea28ba0bbd1530bf24e344c28eb91811003e007817704ee1b9436488ad0e8e0e4a13bc17722a6003c49b8fd9041e5474a7e87310e662b54139827706aa0b9415b808f02f3066c5174177801e12f49c98443086e24e449b817702f20ffc37291e110da545a1ffd4fd0e621ccc13c827701de462a1c5c64b115a1d3c372838b29f9003e2b99393088610dc49c89370f16460495a92b30bc21bac376827902ee05e41c489070f660bbc4138737001e0ffa371c1410dc634bc64389411a6e34e449e8d33097622cc69a877311c6334c95a827507662b5a471c4bb27264ad48c08435088209e413b86e50dd6238c48390f30bca1d342fc8eb7071d241e0bb81792315238e29b82ef0e6d22ce46f8d3891234e4c6a246e382821b8c2cd843f272622446b6459b9ab635042b9859b21e51b8e6488a9b191917ae37288f88b3705d451b4141828224c42f586e30b3634ac68f8d251a4e19244718cd1116623b61d98ad491c734840b591530bf236dc9fe86e5077225548e08ad5076a2dda2cdc931028217ac2cd88e319a634cc69a80a3120e2b5a471c59b1a66050449885eb1a6a34e469786e302d6028c56b86ab11da2554605874d0dca24ac540459b9262238c2cd843f0dc6050449885eb02d625248428cda929310fc84286ab2732304a2cdc6e3126235042cd88e319b124ae1dc838e8dc7050449885eb0dc632122f5c76d1f6219642f581c3125524c60a089310d8924fe8f08d3e92631c4c32c87730f3e1e840e485eb12574aec3ae4927a2a624762fc80a69123494c4504141828221fc165814110fe1d5c4488d211a4e32144938cd10766247456a49279a561b6c37086e504e6255456a83b516ee51a45174891924e05042b888911a5e34e46998d3501462b5c47688e319a523b684294e909c610c2448c927028215c4495843f112223b2495c6e31a8224ac2cd8cd89257238c49346e3991a1b8c643492782821b1438982cb0eae1d4cadb91050bd2035c06a94470f4e09344f548f9a3c2568a46ac6130291232604b819c90ff1d4cadb85e924c11b8e21f887e8b3728dc0ba812d1de105062cd84b30dc61db49c286ad028234846958d1f1a4a349c2b98649124e2b542188cd111670ec45bb82150cd110c64aa94ed0bc105069c284d70862007401788f9028234bc6438d3901462b5c69986dd0dca255466983b1146202ac5bc8237012e05d44644141828235046a19535210905060a0843f0ae62354448c3b5112105069c284d7003a00b43b68d5d124e2b744598cd915ba0ec451b91e9028202ac4fb492789ae10c41da93992d9923e69c284d7005e1b5c8a280a3227d22b644c91e11a451b8e2cd91050d8a565c32c8713288e028c87b459b8b3619cc37180a3115a))) (q (ReplayFast.packedGroup 6 0x14bc0b58ed51025217e20a82850b3d209e3078177001e43ac8ae88270bf2217ca1489fb2a8a28e242fcc0f2a8a353a413d3a12942304a0bbc1770fc71afc30741778c1e003c0bb8cd919be28743f18015075a155c3ba92310c2649948f0953729a60f9438392ad004613fa3f1ccd1087e1744096859e87ff098c3a041778c1e05dc1ff87e3082a28fc09681d30b3a06642b8857302d6592c6a447e38ba253843c0843f0e8a075c51743ff801e357c2e8861329420ffa307c60f19a6003c69c8a3103a63cd41d78ad68e9f04aca1c460f8e9e183c66b8a1d03aa04b42e596030c6a15c42b985f919aa2bc40cc460f8e9e183c48f87228e9f1ecc3a787e30c1d204e0cf808f0c6a167c2cc93610bf210cc2b894a109fa303426884c9099a3e2a406c63729da1cc23f1c1eb027a1f8c0e9812d0332067c0b5808f101a54342e58f9922c2580c5bd85f90ae217c2406c1d316fa3b54607837d2db51f8e4f0950d14691ece1d6800e8e9f183c3a789590e451d3e309926523c20ee437283fd0e6207343eb4723802a1db458f469f8cbe539a307c60f0d3e1ecc66f469f8c1e003c34f8d711aaa28fc386c1d91e6a1b261d78ae28d3f0b2c307c0150eea184c8f0860f123e0522307c0150bd6003c93283e507c60ee430991e10eea183c4ae95311bd5183e00a86e5001e528430789590291183e4aa9381075e2aa22f5d1e10c2649e429091688bc30764a87400fa656003a29dc2d9102d12f638388130f3e1d4c3a887770be2260cb0d43ffa1d630421c8cf9b07210de694385f284270bb41da8ada83e3183c0f891690ea652da0bcc0150ee63744480404587662aea007c00f0d7e0112007c015001e01140bc821306f2321c4a18d3315ae48c4511855b06121d0437287072d6234da1bcc015042605e4007804506f212f450983ff246217842e4940d1a9225740ba8a230ab60c243a087070a7635b22f0c015097a48c469f894b146a288c0ba855b06121d043838d510a773c8c1d8831127e112f600a938b25550ffead18c9486f305e402283791a9245746a1870d275243ac606437982f2084c1ff83b1097a01140bc821307fe0ec42b9853b06f227244c089e086f343ac1bc44bf8eaa1d641908817227e586a1bcc37923de1c1c2fc915d097d12f66af8ae3097a2e1a29dd1e926c10ffe6448a1111ea0ec45a5437986f20e36b5991ee86f347bc2fc915d2742304c6b1864b0719084e1d98179808a05e46978c871a7628c413b8175274241442fc83b922bd05e6022800f02f2084ca4d83791a92335469f83ff146512fe9d0879f0eee304a221d40b1a9910c62d6966e87ff076431a85f922ba4e846a143798ae60de466f8a3f1aaa05d471b8f530a5e10cc2f38443256d0de61bc8a1d02ea454c1c7c5f92742457466d43798ae63d4c219915d06f214bc1c791ef1c6e17e49d08d4e871f28d451c94b90c650de61bc817523de179c2fc84b3274213f4a448d4e86f328e43868afb20a10d5632c95f4843f17e496c4179801e01140bc8c948427003c0bb804483af1744b01417982ee21b4645406d8c6a17e48ae806c82ef155c93c4045808a44440228383008a003c27081771a5e321c69c8d3302f22de45188311127a25040ba838f07724ff435685f91a6a47bc8428889008e084c2bc4179876a2b5c54a8cd282ef0114007817703ae05e45bd9449146505e60eb817919ba2e1410f8a3c82f3075c2b9835502f253d44f0435589c20de40ba857323de17e49598db727fa1b941dc87310e6647041c882bb16c222fc1aa83fc86f34e644fd421f83a6087a0ebc3b503ae351c66a8ad906f230341dd932e83af075c1ff8cdd06f2305c1dd937914790ffe25f857302f212fc2b98317139228744aa843107fe438c37284b3147609cc36f44bf8ae612fc0ba91ef256617e42598db727fa1b941dc8731071e14bc3a592cf0ccd12fe1bc89fa83af357466c8a9515b905e60ba91ef29b248fa0bbcc9318de05dc5a58179026228420bcced517c60df48884177876a2a5455d404582ee01146998d3b07622de41d9955715ad01160bb804502f2075c1d88b8707662b8c25ec215050a59d21ffc64b2a3a4d4c3a786e51ff9075e0bb804502f20ec40eb96af05950c6602a890c8597526c3c341d787664e045548b33042a4f74a9085952ce905e664a81790eca2f8c1eb92652b461e1a0bcc01511fe22649558c8a808b05dc6a08c8d1abe35742b9894f129a075c6ad81790e861d94608938d2752184c2fc86e51a9a454c2f087310e661b342e487e30a7612fc25e82bb04f23d4c022890682f30c64372817883af4e0460893a90dca1c4c18c87631ab105de00781771a5e34e46698c871a66075c69b93930866028c2f58ad683af34cc69d938118161ddc0eb8ad712aa4394372852f0596083c1ff821516f10ffe18e837725fa28c40908c7d02ea1c8c28142cba1be19a413986470db9075e69d938118160ed45bc831108221a7c69a4177801e0b2c0eb81771a82351c6a48cd51a8a0ffc9c98b7b08660ed456c85eb85da09d487282a1256a14bc221c08f096613f20bbc00f0596075c0bb8d0d1ae235b47ec820f19be1b2460c84430bd51b8e2ca83368d930c5c1dd93530b37028c57143ff86360e2e9728782863750e42ca878682ef357466c831b1abe1b940bb8786863725540518adc83af) (q (ReplayFast.packedGroup 6 0xf3e1e7837b058d28761ea80d8942323544bc49cb85da47524e4c5f90fad219e2c3894a8f67043c09d474d8a6a41d2352c1d30f0912a632c96ba8547003c0bb8d751832325406786a51aaa0a8c25483c92bf10a8e0bb8c19192a033c51f83b1170e0a8c69d46a5947e32540078d750d4a1a541ad8d4882f74bfc938812102f51a9651f8d3b0762506c5c340cf82ee1a946aa800f1aea337c64a8c1907921da41ca87931a9217e406792dc8d4b05dc0078d75192a337c3528c188bcb17e45e3417b833205ec0ce45798aae1912254cd49079245442fc923f02d642a2153d0ef18350a8e18b941282ef43bc0079381183505ce38a871701b105060a08bf50282219c637414182e60eecad28c1a80db4d44148405f864a071c0e182a706e901163838141102d003e02f86bf071e0eac0228d5f071e017c0078a23076205dc03682a31fb235b2151c95d04f31c1c30781598612451a036cc95147e2b8c696806d1ada05649958d4882b3176c0ac406d812e09d41514045871e0eac50e838f00be1ecc022827913424e341d983b10af201b42f2861d16f612a46a245e5a71a187456c457980be0e3c1eb905114721d8c516878084f3011450e838f001e0ecc508857904f229dc9958b7a8af330345998aa90afe5412036cc8b0bae075403642799526414c56c4045943a0e3c02f8045139626841eb938d275241442fc86e5076627241d8817523de1d342f28393010a09e479188cf21b6358a13cc749113a2b8456f8279274e42142bc80470cd1272602f838f07664ea437289a113925ac451d49cb808a287402f8a11144628bc0ba8a35247e0ee482889cb170229dc56f4a35966626045544a2fa70227ea511c3b3071d056638387750afa20ac3cf966902b1011650e838f00be288c4d08c9107622d2c523804494474e045f14a1d94222dfc3d98a3710265ada508c3b1071d26168dd8c9492870924171470d88660e460909306871f1c341c8838f19be074c1d68b8702560ebc57186ab89de067a1c8c70d071e3254511870d0f660e3c6aa8cdf03a607ac02f83b515c64cac9188c9512ba35240ba915b0d564adc0908c19011e289c1bb818912a25b641c8438f8e1a1ecc02f894319ae07542eb838f0c69250e02f870d0f66074c3ba83fd0772104482887a31a9e17e45de42138eea4b320a0c14102b1017e02f93cb04250e360ba8be286ff4e0460b421386fe017c007870d04260e345c3812b06760ecc0bb438d8f061d0c3a287650cce10cc4b08985071a0eac4a1438d871a28ba4c2c74f16f5250e3ca8b4a918339243d0470d801e28fc7698a2d0f0d0dfe51b8d5f04261d3c5bf42138762017e02f8213222228745088b6106fa3b745fa421380be336466f800f1422250a02fc2132222017c1a8ca3d07022e1476e837d182d017e109805f222226141bf835106fa0ebc0e98f350e190dfe46089e129fe0dfc1d789c8930b28dc1c0837d16fe24ae76e8c108e1b2a4c76e8aa886a32304109c7b30426003c02f87b306a22614508870d0afa24ac5c394ff075e05da508c3ad00bd0d460f58a3d259628b481286c504ce096c135826f0cf2404480a901b1cd20af40fa82ef06a1250e5b087958afa2f5202fc05f18de250c5b087952395250e460805f001e337c76993ef19ad05fe2be894a80bf017c888837d146a1ecc0bf8a11128627ea51ac8c100bd05fe0bf8a2f07764ed2517d613166505fe5a58be302fe3b5213bc8270b4905260a4879e80bf1ecc02f82139ae24fbc6a9405f8f66003c13b857d102628b402f8c9503a63cd457183b51445017e2c787830e86199c219892b0bae084c02f4a2d947e175c51a48139abe175c6a6427784ee28b40e983b5102528b63c38c951447584c5c348138f0e204a509c17521e51c363c3870d1aa9250e4a183bb06220ff419b92cb031e47024fbc0c3250927763d281bb1f5d273606280d503cd26ee31180d8936b40b4b04903489cf139c4da84e509c63be24dad09d09d23bea273cefd215a139c84f49b387ae5ab449349ad8c321e8a38ec7750c461c724ced5c31f5645aa4c2cd5f27de35324a1cb7d1d7e2cca495c5d717aa2df2409cf3515c51f8e7b3943882ef05dc5c347b39da6003a0bbc21515c5003e00783ab02ed183e918894288870c0c495428583ca191213bc787147d05de30786bf02ee183c69d86a904ed05de3f18177050a335c66f87b316c252c450e42858c1e1afc0bb800f0f660a1422193f1102628fca6a83af1425005600a89cc930700544ee458b802a162a0a4c015029125e600a899c92e7005451647b1802a1ec24afc01521a102de00a80b692b7005474e4951802a47fa4a7c0151c81145e00a85168aeb00542ba494d802a3f2a4a5c0152a55252600a8d808fdb00543f64943802a288a4a0c015234524fe00a89b4927b0054b174939802a55d249bc01525c124c600a942c925700549004901802a2402493c0152bfd247e00a92d085f7005417d48f3802a23ca48ec0151f6523e600a8ef291eb0054ae848ed802a5642471c0152a61235600a95888a8b00542a248bf802a5492459c01522cd22b600a933e913300549a14891802a4ab243fc0152239089e00a822681b3005406c485f802a43c2018c0150061209e00a90e8902717246989438850b1ecc0bb800f104e35545c3885f147e0a140ec8e372802) (ReplayFast.packedGroup 6 0x3cae32c8fd510ce00c2794c8cb19524bd278dcc5f1d993c56aa985cf15f93c3e06a91869e1b00b42344e879d0e2c9a77dcd711a5a14d46aa4ef9818a1bda74ace9309123a52779c68b04e13bc6b1b84d69dc338845448cc90d2a37b2742cee11ced35ae7428d6a9dd341840af8fac9c7b38f465240ddae22479c06e8efc9dcb11cc47c92449dc743746cd8dcb2abe380a770d05b0922417a4abc0330db9251616d828a92771b7436f808d06b923fe02c8c84913f0164234487d92ae24ec47f889f10fa242c4a24edf9b8e10e46cc4edb805a007409d4ebf8186034c0f44e8795fa4e5458e4e85a45a3afa5ebcbd71d0a4f9c74440e581ca3a242478e8681cb124c0724e8b8baa380a652ce8b21412bde652827515ed3b4652d91911b613b2e70281d515193afea188d729d7309d457e4eb78a62366a742d3d309123a123f0c0d70fc13abe16a87249d173a2c24690a69d4723a4a6295129adf10f44f74d6b9ad635ba750c937044b23549ce40f79e425ad422d90431fa2014c00a8225014a031407b84df0f512896512817519f1239e2bf88e7084617d274ec00f17113a0e93b92a923953a063518e79a8ae1e0a730c5cd2939397616f87a08d2f2fe44ff8be7185a1a5c61d4e598f060fc4a2b42339e42116c11282330029395e19183210cee113422f80309cab25443a04c5d8dd23c22607c45b261d239e2bf95a921510a9e3c382a7270217642e88c15186a34942088c5c854f1e1c2e89381054e1864473814921de30ea153c787270217642eb8e55181e115c76982a6981f115c6074e558f0e4e042ec85d71caa49c4769843321de4e4c62d4e55981e34942088c48844f5ad40a28fb708b6089c2d54e538ca25aea71bc1d31365338e22788ec9193289456688c919c536fe01688669af70afc8bc4d37a2825202681cdbf1af64fb469b4b6396c604ea650d1e11a9a14844e692b893771de42be8ca08c4b18944dd49e1825a04bc4f04bf3801e34f2538d3ad075127a60e989e894d74becb5a8bf31e4126ce51481dd14e1107e53581d328f2340a1efc651083d017e1ef805e82931dd40a4496387a226ca077c0ef12c500260598008996b03b471b4bfd81da2ff25eacbd519692fde2d08bf6803f070400f4e4b8aae140a4a9c2d312a535860078d6093bf02044ef4a4f8742293a724c5812a512dbe0168f468a571dbc5b744098a56102242bc49110ad214e01d88529c8316149ec400981620022044c1a9011138de284924e97fb06a476d487590ea563210ecf33043929ae51281dd14d527e64fc81d517f927a60ee89e89c6714cc8724e2f80a23f4243ad59310ea174c57a417f826e05fa5a8cb1f09b203540a18b509c5b1094715c05908d50fc635183f09c531d7421285a12c15389e3bf8deba702517a2c1c75b0b06160445f834c9ba75b0cabb83c317d249345f34dc98d5e05da6dbc5d90d5e003a423c0c9108d0fc66db8d650d5e0ec41f8494ba6de16144a543f1875a0c743bd8377049a0db41b881c523ae56741f880c91b92268e18e877b06ee09341b8814f134622fa6e4c37725fa58441384db78d5e363e3da81768fd344d43f485c48fa71f4c8f04d638eb654a46b14d818efe0b2a240c4811a41359635787b5001d358e1908a2f0fba23b20ebd2ed0f021d143b28c3b03ae2832154c2a90f45356e9498623124d089e09a8581044d35462e88c368817184c932840b0c8534ce2c2860b29ad18662eb8d328abf0bb47ac454b9676172459b41798a96157c49381790c32583442f4d4da4ca4b4c8f04d41977e17245d245619f72057c741454d8a9a15842be8d40838f1d5c3ac8751023e071c0e287a29a8f189490f4d458eca1d8c6294c63830217d22f9c0230be52b0e5618c629a8335043ba80d924ce18942df4d419f5623cc9494d3f862e3c8a3ffc7650ffd34ce2e88c2e9a6317446de4d2b8ba23712367c6cf174134a662485c91865349e2b98a129a4b1de423e857d1d8e4bfa691c5f9252d34863ad83232a991c0607787009a3f015c0184c9f812e327a680d4e1294933763058bc699af10cca5e4bf59552305c9978bf48bcb17946fa4cd5963e4c52668d2ff0dfa2b52665c6510ef215f40df9271089e25ca65ac615178d328697f8ad509023b1a64fc12d0009326609e8004992349943098965124d323621c8d8e898b13141ba4c8bac3a491438c84d6990b55c409d4c8387ce1c445404ae1889e2b8263fc5810b0631c263dc2db267531de2e885d71b5d31ce5ca88cf09762eca638c231044600c2637c5470c812fde08995d697e7195432b8a2e95c319442308ae097cb14b45f1c9cd0c812f86209864097ab15f42d94bbd8ca6536a5d5c77d2bd52e8e7458f7702c2409220fc655083d2df629286f696ef156c2a480d896c74504ab849ad8eee0fa44d64b5f8dca2a025add14129b5228e451930a96a342a42928b1e9697588436f4b1f8afe4f620e5c15103952c1e06080c50c4d2bee73f803095e3012c2d44ae1904e24e256ec54d0ac2036256dc3dd07be0362517c137145d291627d8a4509fd2b560df846724e12aee25992de944715fc5114a978392036254ac781025a4e3a543c85f050a03620c5c10f031529e69c6852d275128ee46a95e70271260e0a789828293184c0a44a358c1629e2517c135006128b60f2837b0606105a511c39d245d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57244904ed197ea1b12745cbf500da29ac88e4c8dac72140a5fac3b1075a1ab435180cf02420fb423f90eb0cb52bdea4d8d6f1da11b56934830b0206140a32dd49b212d11fe1a184a908fd0acea4b82b3217e123c85d42b389161254862414186ba1b54045893a80db48741d883ad07da0ed40a0834d0eb61d5415982a700da5b8c32d86a3019e16944a6caf71f1119763518473259240fc7d3804f0b7b572413842b3875a0ed40a0834d0eaa1d6c19182b3085a5532159c3ad076a05041a687590eaa1d6c53684b30aca0ec41f686a3019e0acc2d284630b7a426c85f90dd0c0e2a2ca5e8d9a8b7b1a8c1d883ad02820d343ad80cf056616941f68c8c8567033cb718bed0b4a439c159414187620eb41f68141054e5b8c2de865b854e159439087ef219a3bec86e8d1b1c46515463545bd87620eb415396e30aca0fb41da86a3019e11fc2318f892136437485f447f854e0d0c1da83ad2d7604dc09a865d129a196c89180c90e4d05061d683b520e20504362865308e6016423294b508463e5a216c8cb201610b423f8ecc828341c40a0856507620eb41f683b5026e04d40f580ab0d8a194c2399697089e28bc5fa85bd00f609b412e80c10286406c84a8efb21ba3a2a5fac6c508e6194c05581eb07da16f403d826d04ba03040a1901b0bb24e045fa45bd87da427478d85bd24c6158284ec0d7018a255c185820304e141c60a0834307620eb41f686a30952033c646909c82830d0c09083ad0762050483896e302821764ac750718d4612a4875501fa0e23272731d09b2121240e7318903203d447690e86c4a23741ec824829b1e053fde6ac82d51fee0b7c1384975ad8a1912393c72712e9444e06b947492eb022c1f689b7116a24544e189bd2dc625d2838cce718522bbc7558d98911733145918e171c3a222c6304f859b8e370c37a8dcc9f03430c8408f7f887a3ae27b2d0852726385a75ccdc71d7232aa7a8c43d1b8d38ee7b28f811c763d447bf917f1f0934261178472997b32fc70a8c5920e22c72411c65f099f208c2674c51997a34241dd8c509f2f3b3406b8fa69ab3030c06287288dab1c841ae86d501923e5a69ac65f20050b5616a830a99b359ecb3c967c982335646ae8d611822391c66c416d8cda222421f816c99a734d469c8bf319a6391c605510d9b62372c29a8d7ca2075b8c0a090e72b1d43d65f690d1028217fc56150f19b961ba46e650eb97da4344873843d0b3d427623180cf0aca43ac84dd09b213a36ea875cee3217d414e15396e320a543a630585bc9a0732fc7088d111c2a55a470446979eda1a5c3ddd38118b51a5e9c08c53282a315a094cfd90cda04a468145918cda19a444487430e9647443c086970b2210fc3dd8ecf23a24e0461147bb8f7647443b58c28a1cf5b8c2e690d1ad86432eabb83c107862f9a863cda502ea296a34bd3810d2d42863a89002a0a732fc62c8e0d062e414a83fd09b1dbf22249998e169b0b09a474a4af788c6159486e90bf20fe3b7c84d909d15ed32362b284631bd6430486582b3191a14e46c249458dc2251436d509d887210f46c8509b887610f46be5099a8ae37ac3c0507191163832829ccbf26a62c7280ad01515f9410e86e8efaa07f11cc47c8a6c85672ec46b792ed1afd07b60f682b29d1b0a9c3908e8c8ac3158484b5035995e442c13886af049d40ce2e8856f0bae31dca0a8db2a05707540e98d0693f33e544049415269d2486490957b13f240a26e9d6e31ba6174405796e3152a374a810c3ed03d64082583d0270c4e2c1c06b8ff6a04f034c0608ff6a04b1d5cb538826a043107c80e501baaf6412c7829069211e4dc48d348e187da231c47050159b8e4d4c655500f8e423eae15396e31d1b1fbc84c491b89ce24167d58a4a81cb03948658e970922431a481c48d204123869c480cb018e07ac31387ad1d1a23844828903123540366ee8b1e89031d54240483187da425ca7988309f5732746c18ebd19cd3d1e7a38e96863f0c7c47688231f55402e2428ca91196035c5a55009ad8a3292803c5d90baa37f46fc93ed1b11400eaca86da9ffb00b47d14ff981a6030418547c39d2e1234863473b81a6030414587c30dba093c39d82709fef0c2cb444fe58d161b7216bc0d301aa0a2c18586dd05ae09c27edd0f704e134fe0ba8d3e9f973f644448e169f7b1c643d24fb589aa2c7a7d9c7750e32547a7d8c8ed29013eae3ac84cf11d93e9e14589569f471354b304fa198d62a2c6f7937919993e6e13484b09f335a9c4bc4f978cbe24ec8918728899f133c3704ecb9d962cb27cacdc30b9637f230dc4d30c353e4e5418dc32c0a379a7c8ce1b1bde388c701876707293e3e6cd8e111c363aec6e54ecb951a3b2c4d78d9c9edb3db470a4f8d9516372c6f7862d1c053e265958e1f199a31ac4458e2290a735ac84590ab1d1e428c85780e710a532366468db89b0b36a421c8d8495cf10ec21e8ae69aef10ec21e8d7695ab49c42128ad49eeb18443214f738ad63caa7b6ca7b1bc232fc34a8c588d1f1a3c1384ee19dc2319a7b0cf6114d61b122e2d1870b893c3e78785be9ec308bc36248578076215a7aac51f0ad13d2e8b2802d09b9327e51f8d2d1a76327c5714f47a196125c8604f43884244b274acf431d2a123424b90c49e8742fc748849121753ce68f085211a993cce2e785d914b5) (ReplayFast.packedGroup 6 0x34aa204c3b1076a01c41a584090036409c0f591870689102693883b103d604ec1adc10d06890b5686896e305aa1724abf8c50863f050464642d5a1a24ba4b71416d8cc20502038c6af00650176ae4830a806748740b683b1075a01c402e83b5019e08bc01982a71ada35ac6b38ae326fe32520b6d21d02d9080e1a68759064232320b6c3b1075a01c402e83b5019e08bc23982a71ad6337c57189551ae101c6038822f00ba4472065c0cb02da1f0a038d21d00e1032e85d8e9109264302038c05d07620eb41f680710066403a036c46119c500ce1da83ad063e194c019834d0eb61d5419083230cb900ce18f865300ba01b41da83ad076200cc97a92451d9a356416a90f70a4214b4138912b0c8100ce02c8343063e032c02e806d076a0eb41d8842308ca13cc019912b0c8900ce329835b00661b74101828704e2442c3224033a46600cc121820c86b7194c96485bd1f4d0c7e02e86c48197017403683b5075a0ec425586c52d4e116c230844f11da0d341258a2f019342741ad8f1a80e301741d883ad07da0ed40648071054e1c843f796e321861b1433b94530caa0a448408eb92b3210e406590c92bde36546738d9b1c8e30a2065c48b219d032602e83b1075a0ed40378137026a01c406486c5126e19da038c05d1a121b1202ec3ad07621ab402e86a3019d01761d88071054e1ab41da83ad00ba083c117822d063e1024065843308d249042168ee081970ec41d683b50d5a01c402e820f045e0c7c204822d01960992204c2a7213619b482940cb80ba0ec41d683b500da1ab4038820f045e0c7c25980cb06821de447b90e881970a9c7708f6d01963dfc95a431f80ba07b61a592fe81970a9cb71866d1c1a38445948e1481930a9c06480cb0e4d017603686ad075a01c415386a303da0174219831f08120d343ad83232cc211fe77093931ed910261a18059113e00a46df431f9c02108c44f8469069a00643ad87552536528a16bc4231c024a6ca3387e880bb1a8c35681ed07620eb403882a72dc60ed402e82d7069a1d6c18683232cc2102216bc05d0d4601b435681ed07620eb403882a72dc60ed41f682d7100244ac280909b217a3c0c80f84e5217e03f47aa863e85af1ab41da83ad0d4633ec148831f00a2140484d82d6863f04ec086856085af446c743405d80ba0ec41d683b500da1ab403886a303da200416b834d061a0c7c07e851b00f6007426f8323054e5b8c1f693c5252a4a2c980431f854e5b8c1f685032136526485d90bf20a640542478d6e85af0174125806c80bb023403686ad07620eb403882a72dc60fb416b834d06460c7cb03805d090223b2204cee11eda4e5480a431f9d2a4a6c89a42d783da0ec403686ad075a01c415396e307da0ed416b851b1db64a6426f42d79d2a526434792690a05092e895897480df01bc1a640718ad601c4110822d06823caa0b6c49909163a4a038c6a303da0ec41d6806d0d5a19642b583b502da0d343ad875506420c8c536824b063e134492c8659081211fc06780af0cb20fb4038804f04e23fe4ae4910b02a61eb2038c0cf015e19642b586c70cf20fb416b906700e2200438a850305160b6c297849c8813033c05786590ad60fb421982d700e2200403a840921ee1b7498d954c881310cc281852f019e02bc2b583ed0812127632c86dd0d360a2c2378caf1dce3ccc24e440982e61854204944c84970eb435181ed07621ab4125447fa1ee3f92125c463019e0fb40eb9091015f02bc868812d21d505b635181ed07620eb432c83b508fe133c44f8659160e05b412590f70daa24820b6cb070b7a05b238ad11b10b641ea23fc6a303da0ed41d883ad0d5a033c09090eb068619641f68cfb1db61de423f875d21ee1b8436e87151e3111fe32c856b07621de443882711ff2572488591870f59075e84d85d903ad07b60f692fe85a31964168933b0dc107b61d886ad08fd05b636a8b0704e101b690e83b500da08bc0f683ad07620a9c10780cf02da32f43368fd91ea105b6036822102da4dd4116834b04ed171665f8275163910b6999905283db01b42e2822f223905b6036822f02da0d2c110822d068244741da83ad05220ec415383ed0d5a033cb71894d03da0054233965f10cd05b61da806d045e159411682210696083c1d883ad07da17143c4888b21ea10b46c28c1102da334a445d0250b511e26233965f11f2197c7cb45c5868208b41108f7280db01b49ba85c5069a1d6472b888b0b8a0d34186806d26ea358c63e87550f121b1263ec3ad07620a9c1da86ad0d46033c65e96e3202a4e549578d6e911717141a683210eb201b49ba83b5075a0ec418f8c7d111632367fb8fa70dba57247ed488b876a01b49ba85c5069a358c1d687550eb61d6419083230cba0ec4356888a98fb200402780751919222e067888b17eb0fb432d49219de61b7216bc4d109960174050961f05ae3a5406c95c90d1d222eb7190e70f0d17165fa834300da0ed41d683b11d16222c35c876f18fa3b6c67d85c50cc61d7464285851c5d17165838edb2bde33ec78389210b892c1e40096c50a0517168138b070b8924869ba87570aea3e9c02880c31919222e5fa83b1075a0ed449082a70fde3e24b71888b22de1ccc68e82ed165924867458bf500da0ec41d683b51da211cc22f91030ca60fb40f5949b19f604ec7d392c9021a)) (q (ReplayFast.packedGroup 6 0x11ae9b0859f087e360a232c51b0db511662ec881288a315f40108a2f25fd0fbe8158a2a849735b469684bb1a9102be1d8803307020eb405783ef1a36388c66695ad03a62a2a057c3b1075a00cc1c083ef2dc602bc68e932f076a2cb2057c3b100660e041d683ef015e1a8c22896e3076a4cbc591824b13ad1146b7194151a290fbe74080ae8497391c55b81d31e69075e68c953315a102be05783b100660e041d683ef076a092c0eb8e2284975b8c0eb824b16590d0658e89551a21075eb7181d7068250545958d1b18d63334216c92d11110fbe0578e788683345470d8c612a762c8a18fcdfd1a2a386c6ca853529d50c667ca8f9285af345475d8ce685ab025c15042b394324ed4640424ba65e347211ec449145d02be3578033070202bc362421b919648ac36d40af806609bc05741d7963a075c6888c59078638520ebce11265e3442065cdbb1bc2581453d40af8066096c133826b03ae0ec41c082b325fe0eb406783ed015e086c23180cb0d1208f4153909b1efa43040b28e90847b0eb406780af07da118c06592a1220a1354874421b867a0eb41f680cf015e0ed410d82a70496032c11e8291051e58ac0698884849710cc23f924121d108f606586830d121a343ae858504963db210dc3ed019e02bc33c8659099e086c95089450d0e3f2400d92490195086e06780af07da08f479985d9043508f6834908f20960af40fa823d0c9a3c1427a8e9b1e8d0ace1a3803284973b849ca90f11f01086e2e78dcd18721a9467941d780660e04362803304de075a103c41f07fa34420ebc67900660e041d8826b04ce096c07283ad29360cc406783ed03d602bc834908f2052412c74b82bd03ea00e411e88030c9a1ee4782821b02c20a547c1815b22e6461c7e040e5868e4bfa064cee321364352038c72b0e810176465900b005e34d2019c0330d8200cc35f820700661ad40eb80e5076a03242ab805d1002013cb6784fe80bb00cc02e86b503ae03242ab938b07620eb41da8071040e03942bc8caf139a0c6427f842308d2006c00c822d049e0d34138875b0eaa1d644a8873b05ad03261d883ad00e2081c01986b5019e03245fa420780ba4bfa0ebc0330d82075a0fdc93f0699075e02e80e500661ad423187ab0b061692072c0330d8200cc35a86bf01ca01c401983b1075a0fb41da80cf03f603240eb85571ce2232c15941d7819e03240fd82071002033c1f6826904da075c8608f032092423414e8f1483af075c0674207819e03241f680cb11960fbc242802f1a6a0a9c73141fb87da374c32d40e58b56017601986c100661afc02e80330d6a080c072824b006601c402e86b501ca0eb41d8843303f60fb45ea91870ac1039602e80e504073b6c44f40e580ba01640388033075a04d407290fd00f6030406283070286461c93687412b16170c410862711f21b5c40f900c81cb0ec41d683b500e2017421980cf069600cc10191b901ca1ce439f84f304e22c7c87082070dba0a9c7b28f6c81cb10cc06781fb01ca232c77c926c81cb0fb4072420391c204d402c8a2f11f2112c69a82a7200e20c20fdcac3210a2fb202ec0330d8200cc35f805d24e23b6c01986b500e20ec41d683ed019e07ec89596c50c8256cc06490952122122484941fb87620eb401986b5019e0174938807107da03242b0810d242e498c31f40c9958643442ff8bec80bb49c401986b500e20ec41d683b50d823b6c1f686bf1ba6033c02e900b01965b1415940718d5200ca02ec2a72dc62fd2019c03307620eb41f686c300e2403c0648071076200cc02e82d5085a1b0c1da83ad0d76080c1a58221045a0d0418f88a50aa210246ac863d1266344c1f68e5f262632bc93f8189226e07ec71d851d212d0c7e49e816d1f2d080e01986bb019201c41d8805d05aa10b41da820300b23b6c67d846b206a397a064c071076200cc36183ad07da403c02e803308b203241a58221204a1692064c05d00661164228807107620b5421683b5075a080c09a816d01920c7a216c07921fa102216ad21d05aa01c41d883ad07da374c84b903313f1080e02e8033095a080a16ac07107620eb41f68d131d1a4bfc1d883ad00ba01c401984511a2611640f5813505aa017401983b1075a0fb425687ac85ab4a449c4918724c642a41ae80d51e35017690e807100ba1c841d883ad07da3eaa02ec3b1075a0ed401986bb00ba01c416a834b00de10b428891a51cbd10b61078d13085a129423293c50c164a542e144658b221a5a216cf9b0c7a191420484790c1659146578d5926761b7a16ac07100ba00cc1d882d5085a080a16ac05d076200cc16a842d80f212bc204c93303ce191216ac07100ba00cc1da83ad076249c467d9035191a19143ab8751094a3b1a02ec3b1075a0fb4038900f00ba0b541348033069a1d542538d2085ab0ec40f5834500e201741d883ad00661aec101820f1a260b54323866920410b5694883b1075a0ed4019807100ba01bc1018d1307da07ac1a0822d04423e9c06180d32b9202940a98ee70b121d742dc85b71f364b7429796992af658fc81990e51f21080e1da83ad0762080a037c06f0b520884116902480bb00cc9388409222a01742538f1080bb00cc204807724e21ecc88a807907620eb41da807102420b541a583ed190a01743af81eb1002129c12e85c3203617e43c988090822) (q (ReplayFast.packedGroup 6 0x11fa094c0cf063a07b42158128893f054424f47158afa1d74938864725c510ae3be86c115a904a6043842b0e2a083c0f686c10f0e04a48778d3091470b8c905442b819e07b43608a270efe0ec43c3842b29351c5638a80cf067e4bf4090831d010e07b43bf83b10d821df434d82450492227c76d86632b56160ca4d8857292216bc984489fa73652b47204867908e162c26a4715819e0cfc97e808703da0ec499581210d82003c38a87b1a3c2184c39c863c8e2b1dfc313944319b2174c6bb93928c4f1e043a287630e290fc612986d2810f021c1f880cf067e189c369c22d04420c741d8877d1f320dc41b6865f029e211c45f462784a6021a15cc4672cbe23e469a408787e207b4067831d067e4bf415c877d093a04dc09a873b0f62022c043808d12761ce427f449d8efa0c741d692fd19f61a6c31086270e7233ec3be849d011a1b4c4bc88ff2925189e12486dd0dbe47c42ad85531282017430dc1511e21127627f84fb00a21b0492442b9819e0cfc97e831d03da0ae409b857d273a197c2d186c108cd0ae6067877d063a0cfc1d692fd07e207b41d88cfb1db6188434d849d0c361ed439c87090dca1d5c1248edb1c5633ec310912902421dfc3f49309222a05440a7813b002e1fb44a881050d824fa40e68627288212e42fc918f0572325c8ad8d4a8fd3127ca4888a28f6b1b7c43091f08c3756ac80186dd0e123c6224eccfb0c4244a49cd8e410c361b4c24e469b863a0dc48ee8866893b4dbc2c2877f049247c426a9309252a05442f893c512a22b7492b849d1dd655ec5668ac717622b12143d2fd026a04dc1ae831d075a0ec42bf8ffd145e0914106828709aa0dca313c1210b0511a6014808d017a57cc37b855308d1133e1ae84cf0061188687b913f2b8e1ed41b544d5a8c652442f844bd8d365a9a216c03109aa253a1f8c1ed019e0eb43bb8c830e0e3fec40b83e907e20ffc5bb804487e307b47fd833f019e0eb418e92fd07e204dc09a872687e31ddc40b83e90e0e1e7c7fd8c830efe33ec76d828b24be149406c895111d61b043a093e92936080c804800e819f0eb415381ed015e1c1c1f883ff045a08847fd842d019e209c1a58775252616a4b34823524bd033e19f81ed07620a9c1f880af0e0e0ffc116877f097a3e1c36085570ab611a4067805d2672526c65244bd808a02ba1f8c1ed015e0ec41538ffb0e0e0cfc1d684bf069a189c09b813512760d7487b86db097a0fc436084cb09a6351c4a843f1a1ee1c1c36084d305f2571c01783f089a71d04b628270897b1c1c7fd8137026a0d7436d893b075a0ec47da84bd09a628bc310828712a203643a080fd04e1189e15387070eea4a4c6a380450f3e33841f586c1149a080c58344518e0e114430c87410ea2571cb0d44518c32218485043f1ac8a135c3d280d51f5d07b61f886270fd211443bf833f03da08fa445c029110b198c9ce416d826a04dc18e816d273908fe2be85a5026a04dc18e83b1075a4e742d1816d084e198c122823f0d8a12b413844518c4e0cfc3f48787063a0ec43bb8ed3273a191c44f820f044208b44458451110a2e4c5ad83ad127e005412981210cd20db420f83b91149222e76986691115227e3f48627063a4e74323857d07621dfc769833f10621ddc3c392fd075a048409b81352656168c219889f0f561c9c46083b90cce107c452c3fd18f22894464489f8cce222e2eb8992910b0c743938827026a16923f4c3f10fd1219e18e836d07624bf41d691d70f711fa63c387e91041216e92086632735215e442863f02a25a3211fcff92b9a475c11f820c90631ddc1f3824906d9208620890ef1a55204e01280190226053c5d58949261202dca4848098442162c7d188be8fd31e1c31383b10f8626b421547c3882215ba3dcc3710f6b445413847ad8e76198c018875d0b4257ca2c1c78125da1d8c5428cc71bd23af468b41fb8b0600543ae914103f51eae92886c48e77112c47b82648e4f0d749ce47158b3229546d08cef194e5af46d5469b8eae57c2313c3ad076202bc15886268d2f35143c1468fa7021e0c3a18763294a199c21f8c228d07106c42b46278d061dfc35786271bd61e1a341c6270cbb1e1c32dc7830ec61d94694462787621dfc1d686271a4a1ed406746278f0e1e0c9c087630bae31222dec3ad265602ba216d281015d0cfe1bb85bd0f0e02bc19f85d91b910cfe153842d25fe15f419f442d91de1e0a19fce7f067e04d421640458e0e1dd494080448c331c1c022c0450f3d16f62de86190efe1b0416545bd86ee0a9c05785bd0c330ddc1d880af0c321e1c31393811aa1189e15387830ec61d9430991e1014e1b946008955156118661bb85c98b921e1a2ffceb3054d17269c086188b7b1c1c8f045918e264782216c35d290102be05786b5085915e60ee81d314e510b61d88033075a10b41c08e592dc510b61da842c8a3b553c6e6442d8a3a00cc1c08e59085a4ed4505442d8a3a00cc1d68e59015e0e043548579276a275c53d842d150515e69da8a188a3b14741d88033070228ac68883ad1902347460280af0d52345434a8cff062e1da43c98ecf0bf215c47df451d876243bc9c08c068a3731445f496e08a231b04a4d44f5980a453c627449da936377466a4499a0560fbc0ee8a7289171614b4944819c1a36447048e1520e6378223fd58b11d5) (ReplayFast.packedGroup 6 0x25266c88e0d197e29ec6f085c502ea4f5a49fcd111c1a32fc62c8eab163917162e28e0c9277149c3cf49359ace2b8ca678d6c925b25f44d889671d76269a490cb5111ee2c7a485c9b7112a245445a89671216263a488c895122a24bc75e898e91f337846dd82a926c121f62bc840090a734446738cf319fe341c21f85730b96165a3e6c5891a6d11461fe8451130d1ece27a8f8c8c97081c00743df95fa35f404b8a5a868f30e46e38afd1d5632aa19ec24f05ba3972063c347018d0aa66dd85cb1bf1081e80f935927da192c70b414d829a346a0ebc6070c722c520a6cd1103ae3452063c377015e053435a80c7067a0aa43ba8207038e0c8c69b42a987020ec4360826f055207ac1ef42a986ee02bc1d687750762184c15487b2867b0ddc057814d018e1ad4360833d0f99071e93181c68f9b15f43ba94810b5246e421286628f6752143204583a1f245f43d0414d876a05321efd49b27c905361d680c706ee02bc1c0808707621ecc99592ff1f1a1dd40e085830eea07ac137826b04ce1aec2b2949b0e7a19dc3ab865507be1f340a6801912fe02acad984b9193d1f363ba954d237a32a4852473d8e7a52d43e682911dd6275a3d9cd4d24ca184c06a9224818f0ed406346db8af2067a316ca2b19fe33cc3168d06825304a4568462795de189c591468195de189e57e8ebb163916f639889550c0d160e27a82d79a220b5c67944f58af2114208fca8b199a047c68d445187fa3cd456083bb156d04a65158ce707de26ba08fcebd1bdd031e12d838106ee021c1d883ad068e047c05e80c727125ab444a891511f6079c49a411f868e0eb41bb80af0702021c1d8811f265604a21a0c0c1030904a600e801b08a204a41a0879f0f42591489f86de86831b94159865325fe05247c687310c0e44341a0895505ad0b664c38fa0825300743a8812905663f1c36e86270f490ace00e801b0e361c6414584d70dc1047e1d68377015e011408f83770b79047e34083ad06ee02bc1d8811f0f3e1e840e483eb01ae0b640e1c6dd0dbe197c26b411f86ee02bc1d6868103820e0404380ab068e0cf4137826b07621b9438d8719023e1a7c26b820714da070c97f814901b207ac7c68fd30209081e2c485af038f46f43d1411f86ee02bc38c83ad0d0207041a3833d0d3e135c0e386e10eae047c1ae41c786ee02bc38d86e507020eb4043868101560d1c19e826f04b60ec4b3785710afa071c1dc85830292081c18c82b309ea1dac18b8ece8b07342435d9274838f15f40e0926503d63e342c1963f27c9070e0e3835c838306240e081c30f451a061bb8775015d189e89f82d907d600bc488458392aa339c5158c05190233fc04b86da810f0ed40434513806215d408685be86e349543cf42cb8efe1b12043c0870d46021c117877f07620b2c1bb831d25fa0eb449083710d7629ac28985830d6a19dca2995f30eae1d4432a856f05224f6434d84c90492095c26a836f252a043449b80510a064f14a1d949b1dd655ec9768ad28b07021c3378087045e0b2c1bb92fd11f20dc2289c087045e0dc453586bb12420b2c18e837725fa0ec43bb88310a261ad433b94530daa23043dc886f07bd15be7e8805104a2029427d80c5289d144e04382cb06e208bc1bb92fd0eee29ac33788fe86e3021c11782cb06ee0eb4490856f28a619dc32a87510eae1aec35a837125fa0c7409083b10a261a6c124825704ba160cb2384d5252a0dba2c1c77f09ba160ca4d88572b66176439088528a27195409b813516a2144a2b7c087045e0b2c1bb92fd0ade1aecb0a456f810e0b2c18e866f27390dc64908087045e0b2c1bb83ad06e24bf43bb831d10621ad446083e902864d24a2986770d7604843bf83b10ade0f7c1b387b90616442c08192b92936189a2d0c757175515be32a8137026a144e5178cc3224602f443e807b0ad22f5a1b8c2cb063a021c3bb822f06ee4bf402c8921075a04841d88513190a04ec3d98025021a591c1b882390292189c323856f2bda1d8c23786808a2716842894921810e08bc165837725fa342432988c911f329ac3be88fe91930c74117837725fa342435d86531c521ddc02c86b52d2e0ec4b0a8287089e28bc78d80c500f64272165c3ad0595177e01c85de8db705d476b42cb810e0ec436d822f14d61aec057877f05620b2a36dc3ad010e0a9c32986bb1a12086cb4b80af111652d489d88c90eea1b7436d828b2a9a035c78c48c9a27652d43ba871b0e320a2c9228f192a99222e03691f290b7203c7a0433f80b2194cb4b94b5227615d481f41ed8eea0d343ad932b14da3ecc62f41298f2e591436d40cf89ae59b47de408783da1aa41d68087019e0c740f6833f0252216c464802711152326928877d063a232409b813512425b1447c88a5806222fc12288a49243232409a813711761df418e849f11f300bc3d6449f8efa0c741d88031048a0db424f83709193392447548bb8efa0c746419231144e4cac5ad943501b225445bb84ff09f62004050844b006222fc45d485b83da04a404380cf067e238436088c90efa0c741d8885b25fa23ac47c822d11ee109412a485b9db633ec101885b10263f44028813a91f31df418e88eb11ee2912475d2fd16b622fa470c77d063a320c9188a27265650d43608a4516ee232600b84688f5b04dc09a87ac914b1cfc138447f860e)))) (q (q (ReplayFast.packedGroup 6 0x7ec090831d0b0a1df404383b11c8223dc0a188c9047a08fc12484d526124a549e292dd025217e43608ecb0af2075c18f93c91f1d050e9ec84d9299603540a185f080df031c0368033273201ba11ec0330afe231c7fe8135117e0a1a037c21f018e01b4019806f03f608f415c82d7863a33ec44f42b980660c749cd85850efa0ec4117869b0492591c26a9295261108f6063806d00660ed410f81fb0242021c03785850efa0ec4464830108c60d1c16c805d278a43640a141fb80660c749cd858525fa088411781ef16b652b4b3041ef80664dbc97e822d04421df418e83b10da607bc124814f10ce4c22037c0c700da00cc3be821f063a231c0378135026e08f4490406f818e00cc03781fa847b231c0198809050d087e10f86c3018e01b4019877d047a0ae411f824919f60b5c1908edb0cc638ac04383b51216048410f83b1063a56ac43882e102521b0423542e190ae18542d6885f09610b5e063806d00660ed43be823d057208fc76d83210242087c04383b10d8243dc124892d03da0b5c3ab846b05c216cc42f43218d76087a15cc087018e01b401983b5063a4bf41078221045e08b415c890b090225e432386688573031c036803307e24bf211fc03306961a6a10fc0c700da00cc9cc808700da087c11e8463068e0ae436283b1018e00cc1da890b0efa08fc76d8321041e1a6c12482d908fe0c8c939854f01b218540a885c2864711fc20442d986460b6215cc0c700da00cc1f8806d0762031c01983b50efa08f410f823f0242021c1808edb19f60c7434d86210f6a1ce467d8edb0c420ae432387570e121b941248239225204843be87e906de04340a891150276005c3f68951020a073419f84791c290c0604380c700660ed41a383b10602083c34d8d0327c207b211fc0c700da00cc9cc80c700da00cc97e823d043e021c1f88414843f031c03680330efa08f4117869b04720ed418e834d0242021c35c88c9111e0ec491186b50cee1fbc323823f0e6214bc10f85bd292908fe7118d1b1516074c19f421f8fde1c8411f833f043e463a19fc59d0ece19fa11fcd9d2b3235d47118533210d08f6063806d010e0ec42be833f0d861694090891124e21aec019857d0b4a1b0c1da823d04421b0411f433f818e48742a680c700da00cc1da831d010e242c19f842b0d8916766628a8322b6379a24fc033093e5b14452433f8afa0cfcad541fb863a4bf4110822f045a07ea2a6c0c700da00cc3be83b5063a232456a44799b3a35d49f68e1c882b083c1908347a1361052190cedf09010c06681894d0b390b8617086df09ae59145f142e197ca1ca215ccef12005081e7d380d71e3507b612282491f4d01be0638033076a232497e8221045a01bc15c878880db0ed4995806d0d8201b404380450d7e07b418e87750642081c35a8e2d07620c044a4800f21360b84191c1eb293615e48164321810e01b402286bf040e1ad44a480c703da4bf410786c120fe003a180c06d0d7e021c022890b0291081e0368087008a1afc48586b52462031c1d88ed325fe44a40f581ed063a20c4513895101b2081c007854d00f20412103c1ed063a4e7432383b11da64bfc043806d0d7e011409086b51292081c170cd1527da339a103d3591b12292c64e96bd1b0507b61d8808700da1afc02286b51292081c08fc6c1001d01b6063911103da0b841d880c7010e01b408f894f029a083c18092fd02421a02180c08703da047c1d8806d0b8a05341a3901f087e4cac8428602823f1aec08f41d79afa296c4d78afc823f1b1403681ed05c21dd406380870762047c18e8831265623041dc82d91f1a526c2bc890903ad047e995811f0762021c17081ed00da0b642b2812103d6526c76d961509ba15e44da8904823f0ec404382e100da0b64995811e85b328ac6738d0719e64f3466f411f818e08bc1a68759076207b4190811f04da19dc92c83230eb60b8403680870fbe45ec39e82d910ea24d417690dd0e6d047e3ba833d204e09c44bf86231d5e4b6c3d0406d810e07b417083b10eea4cac03686bb1292053497f8121023e0c7438a411f89ea047a036c08703da4cac48582e1018e01b418e939d0c8e0cfc4a4800f26b2366c6c48d950602366219fc22f0caa195c51792fc80db0b842b2932b010e07b41d880c700da192c4a4406d810e242c2be83b1045e01b409a8137126e222c89481210eea3d2c48d406d869a01b42d441ed83da232419f86c305c2021c23c862702420ec40948681a65611ae7c688f906321a0432490e508d644342e588a11b11189e18e869f018e20c43ba808725fa0884116913926563ecc0e084d7125a1b84092803088f30cfc36181ed063a1a7c04383b1273a4cac97f866108f10cfe06381ed11920cfa23cc121122228ba235c46b0c4e443487241ed818e11e40f687490d860b841d8808726561ecc4294749818e11e40f6833fa2221b120f6c775045e1aec3298d09067e07b223cc775018e021c1d8857d26561d2488886c525fe048409a81371d8e24441ae84791f611d263298d092d2e222a170c3b10c260b846a68f3917c50b8604380c7243a1d244648ed3135a3ecc93291e105c2184c496881901b11d2693296ad02910dc63838371102d180e6628a831bce180c630459d8cd61d24324859d1b85253e2e28edf129b2224b6a45c59c1a384470485c52419) (q (ReplayFast.packedGroup 6 0x44eca5a86532a7a075c09d41f59da6337422786531e3607d497a82352c8a18f20fac5210a5a18f20f7c4d127be0bd414180310b1617d4979811b0d31062e051818a838316240e041d7865e00ca0e0c7752ada52020c5c6a30d6a39e40c58029054e11ccb4b81c1089a117c45983b68383070473c82a70316194c23984612d2e113c45992fb2656072e3ad87550ca629b464584d701ae59ba0c5ce790f0e062c15396970292196a0e0c7870efe1aec6f582a708e6194c10d913b03e204ec932861307ca054c2e1413b88e6194ca5a913b02761c6c159828b1dc900de0fa864d006d0626259818883170a9c32991f283131b9497a417f8bb2174469e416d8ba22a520a6c5d114b9052e69289ba828335f404b8afc8277587497a828b01ae317a09bc7c30f0d04d63098f3903f6190a094c7132c390416b4b8104815702ac0548019068104961009282820b1c6c38c80d88207189448040f78aca42c2072c3d92c19032e13984b32489032642f8644818f303c07b40af812e360a043c55110c100a61d6802880db36c421f8d88805300a435680290ef20ec40578377063a09341b680c7010e01b49be8846810f02bc1bb831d005209344ea818d018e05443bc836d076a021c1d8806d0116023405e8847112a22d448a892f131e19cc0f381d302ea23f44db406d80520c741d8877906ee09344ea814f0d460ed404389a302fe1a6c3bc824d0f7227540a888310e3a1abc35480d90406442c08186d5257201b2063c3b1005202bc18e8377049a27540a883b5010e4bf4110822d13463dcc05e8895116a24544db81e720f902be057932b076a0ec4065808700521aa406483b5019600a404383b1018e349415c82a281970b6405740c78d4600a60148381243900a61d6802880671614a404029806600a405783b5063a031c06580e50d6a0494110822d16b611a40824125815e1df418e837700664bf434d8245113e2d8c76d813a81cb00a4057877d0196031c1bb83b5006604a41f8849c8197031c01492ff019604dc09a8033015e1df411383b524a20c741bb87ad0e76009c24f40cba5fe04dc09a8033005202bc06383b1063a0ddc0438727047a4e2c4e189b1122a24bc4c7899f0ece0f041ca40c7876200a404380c70196083c1178fcb1a05032e09280e5005202bc3be80c700663b6c0658b6305ae04ee02c8e2e819700a409280af06ee03943be869b048a092404383b5018e0c743f78721076200cc35d80cb0b0a13549849295278a07aca4d8257207255ec1f740cb9db6032c02c82b0824b00a404380c70fde02bc18e8377076a00cc97e8221045e08b45ad8105116a269c4de951d136d039601992511ec1031e01480af076a00cc1bb80c70efa05b411f81ed049204a418e83b101ca005c02c80510a061b14252861b0a89039667d80cb9db6204c09d40c7815e1df418e837725fa07bc110822d1f321d5c0a081250312052cb6895e480530ed401980e5018e032c18e88310052289c9188143029a238435a80e4829b00cc18e8831144e48c40a18777273a04dc1a5873b14d6198c01388ba82871c1c7fd8b771ca900a606380cb063a20c401980e525fa1ad4110822d144e050c5ad81050052221423441438e0e3fec5bb83fe8197031c07283b12656032c0a6818b010e1ad40a1414d87621dd4383882b06e21b043cf8ce105f20d2c26941438d8224fc0a681c1001d032e07286c10762021c01980e503ae1ad40c580cb001e050c0a681c1887a3d920a1c3b101ca1dd410f80c7097e586c1a686470285062e07292310eea00cc2be92ff026a04dc1a1873b27d255320a6ccab187233cc75c90e281cb0ed40724143841e19a2082c9790062133ca56842704c90396063803302860aa407281051d6649049b782d711d5041607282a902861ddc18e8033010e0ec4082820f044208b40a68ca1038222e4267834b024a25e2082c08701ca0aa40638143063a20c43bb83b100664bf40c58edb19f60a2c1708f8d0632032c84284332be61b5418081051c5e2d8a082c1eb024220c47d981cb0aaa434c03c8105063e023c51583ef033d072e06c862507d2072a18fccfb02421ddc2ba813b021a0dbc2df83e90bf2189494f8545020a1b7c04784b30db6299cb638a5a86032bdc00742e18c26215a072c0e50553050c3bb80c7006608bc35d8a6b02524bf49958edb05520ac62b7867685533b6c3bb845f11fe168409d414d8196222418c4143a656050c04383b105620322065c2a90195050e07283b10066021c11786bb14d6050a094c22f14d634243299697089a117c642834d0eb223b422f8676818f0ed406340e58f5600ca063c26726560ec40198377029a075c07280870c5a0ec4043803306ee03940a681d7018e1dd410f85790a2207ac0949011052e406210fc5830a760dc2094c87d0251031eb1f80c683af478493286130e220fac0dd94d2829b075c07283770066021c1d882e101923acc10f814c81931ecc5158c8107de33fc064915a85c30ddc16cc3b1056107ee4e681fa8573087c5158d071a360a1e2ea9190843f114427a8e3683f732bc39289dc83af00cc53586bb06ee021c1d886b502874cac158949b0f6604a65158cf32c0a33fa064ca2b025a33ca063c9d715fa5814585406f817a01ea036c463001e1594a4d80c880670eb4063806d00660ed410f806f0d86) (ReplayFast.packedGroup 6 0x196449c438d871650e421981210b560b5e8778352856b087c0a582b5071a0ac416b877f07161e0c219843b071e3b4c35789610ec627b45dd8baf260e0484b5e42d78efe0e2c21d838f0f061d8c3578b5685631e2c1c5878305621d8c35782d6871b43bc1c5843b28fa1abc74e42e1a1de0b841c542b5856a052c1c58783086610ec3b1838d072250e21c6c38d16c10ad60a583cb071610fc15a43cb96921d3c507438d8d5e2db219fc3cb067e00a41c69381183e27f4a58838b28721c3460e43cba702087c1c5843b02ee10fc21983cb2872048420886af260e30ca1e5c0290d5e0b2a1c6d38116690cfe1c5843324e20cfc1c682a70f061d942c88170871b00a415387830b224fca19fc68f067e1e0a17cc5d3188d052e10f838d1aca052c10f83cb071a1dfc1e893a90dca1e1c22c86c108220be21e8c21f0d2e0f2e3c383cb043e36dc1c643cb87661e1c2eb814b0796555c2088b108797052c0148168876b175c5dc4395a9ee42121c6d0ef02961e1c01485d714ea1d3c5e143818d5e1b3a1bfc6490dde19fa1b7d0ef06dd0c06014830086971744aaa42b9a51e232c51a414b82965abc1a5814b06f60ec410f82b9016e33421a5c34b02960dec1d8837f016f1df49388bd5037e4bfc2248139005600940868513016e1844543437f86960ec410f8cd086ef21c4027930e8697052cb57834b02960dec1d8813d0d5e43bc1a988211eed0d2e0a5837b07620eccb57834a869b5a44138434b86960c0215cd0ef05710d2e10f8463027a43bc1a9817f1e8a3dbc974821515ce2b5a180d0ef0695070683a89f48297087c0e0814b0052087c1a6837100520c04aab802928720ecc4e243018c52233c87787830696143c3b286ff2a7a0c044ed8b371a4e2cd21b8d3032872531c5cf434d83821644877834d00520dbe1a99438869b00a40e090ef0b220d2e6868ba8867f3b4ca2b42cb8ffe1e0a0e0c3b31cf20cfc10f82cb0c264994a9e83d907b6024442f8643123e11eca2e94410382054a1a1c0fd0ad10d0603d965900964c3a19fc6a9076639e419f87390e1e184c932953d2d5a247c320433fa3c239e2191c5a51cfe599c2d142b18cca0ac2010c58100410c860408906863f00a4917431981da4422185d0ef0f750c065a78b5515362d3217ccdf31c0e361c6c542e1887e2ea216cc6e910f50b5e5c8843f17410ae653e8bcd1b7a34c4a4e42b38dde3c22158c43f08762fca154d6a508e10996b4e88f6847b3b4caef422f918e15fc4b08a9115c1087e35181348317569c2d14135845e04d40c587870d763b4c01495df04ca4c1c09094390f061d8c10f422f826a062c01481d1260a0484a1c947c83a300a410141cbad2e11cc329846103a104ee1228ec2826b028c09d823d0052062c0e58137045e550c09a41cb826e04ec014818b0d661e1caa99551045e1e0c93295430e8e1d8c1dc935303962bac653422f8f061d843b18a8517a62a746e2413b8d7604ec6c0421b87c20eda09dc6bb0275081e4e68f74827708f4014813b076e1ad40c583dd07c20c9423994b50ca6086cb4b939b12f23c6c02780c50c220c2c2e1835f045d04ee329847303161ad4154813b227652d47d3820701a606149e242a9831608f435a84730ca6550c192939b05073c6c4e686450a42119211fc18d098908f635d877f03161e1c11f949b005208f211fc18b2d5e062c014823d047d09962be844f175611842278ea0847f089c3c3423d8d46080a117c36704e108b629785f90c79089e877817e844b55c448b4221a00241dc1e5909680e33afc897880700e1080e97f81bf0afa1bf45d5813883a3113c112413b83a204ea081c0e50e3a040a0f8c3d11055075e0f287ec839717445d0418b83160ecc35a81ca82e343bc0b8943883971aec0eb877f0f0e37ac3c381d7039607c42e6837e83e34e0461b41cb8f0e072c0eb818b040607c41109381183630544fd8c0918162aa43748f4d1bea1cc40e689c8844317349c08c3b183a317461a41f183e208849c08c1d0b9a3022110c221270223c46068c0b13f615cc87983ab0719088629995410e61080e01485eb03eb4fcc3c141d78d6a1e1c35d81f503ae4e0462685d3182d07ee5df85d31709075e01481f50f0e1aec0e5818b044e075c9c08c2683af07ec9c08c6514122ad460b8c4303ae025c25d849509d907ee4f88aa118e6335c93841f58f0e1aec0e581f50442080c3c386bb0316072c0fa822103f64c544b0844f07562d42110c221045a4e042f28c2a845b4e0461242278afe4c54a5b89611c1e0eac58f4221844e4e0411085e51835088629993810e621ba450682211571089e9c08c150a664e045598a070443462493841f58f0e1aec0e58ed303ea07ec101c2030ba64e046044203a702307a0fac18b0d7607d20fdc1fb040612ec46f86a3270231242e98c12843f2e042e98bba84074e0461e85d3181907ee9c08c4b0ba630520ebd4bd09763b7462141cb8efe1aec0eb81cb1bd600a40c586530d7611cc0e594b522761a8c0eb81fb2b1e1dd430e80331f860cba0fdc18b0efe42641d5813a83971aec0e5818b1d0207d61d59288839711cc22784611d0215f432996970eea47cc4b981ca83af1a8c35d86b508e6062c0fa913b03ae4f141d5929b2cc63cea0ebc02903161aec23986b50d4607d40eb94b50ca60eac10341d788e6))) (q (ReplayFast.packedGroup 6 0x51ccaf185c10492148c06c407786f60eac94a93c5029e05440f183b3004e050401480b7027a5abc90e8a2d03da09241b99581064e01dc11a90ff1fba10a48828087090257bc38b822701561adc7bc851c844f04f485b83531eed02ae09e817f2aa60d2c7bc9557260501de0a7837b02a2078c1d58a2d076602dc0138141082607b41248373064e4a549e2921d0c7a16d40558227099e01dc1b74227805204f4b3680a91f3612c40a586b7000a3d3c23d8f6281570eac1bd83b30efa0acc013838f016e5abc90e802905e21b1411380aa85e30dec01483b3004e0e3c90e86c50f0e02aa0f6c517128218f20a8c37b0766009c1c781412d5e28b420b82f703da05444a080d90a4a2f820f6c37b075651ccaed91b703d9009e014802706f60eccb4b8017046e009490e80b7110204e445c8f4502960bc20a0c77d07660eac0a0875b0eb229b20a0c37b07660e3c3be921d145a0eac984836d02a2093412490f7248a0504362458188d62a8a1a8ca3d0b020d446b8858b02961676107920e8b170d446b8858b0b4243bc2ce8d728b430d446b88d392962354c4ac90ef0b41162e1a88d7112b2162c69c94b121de354c2d0c1491ae5162e2c58d5d018e04841a894391ae116762c58d5d0ca64bec1079319182e16748dd8c928b3b1ddc3298959064a31fc3ae458b86a219940078d7121de35ca2c1c6ad2b650d461a8921c84b3172c12c458180522e122bcd3371acd0b1e1be82c68aeb0f843d0406f802e01ba2b4c8070c76231471e454d8f0643bc3b18d688a9723d40a9454591660ea229dc1ff1e25144e6b38d750dea35b2288c2bd1e2d11564d981d51c6e3412029c5530d6613e422a80530a0513e60fe8029046d135e10a84d689eb085492d44d780522d12070c0e10fe9135635c800e89a74f9478584d322423daa269cf0b09f238c2265c0191e1912367b88e39091a3dba262c6fd147512fe290872881ef0f7407b44a99e4204d223dc2bd069e09a47a2864d1e2d11460158019046d113603d88e515e1095612a8564882b113422f866f14210fbe3be841485671c5c1aa4141acd6036208ec65308f611ca057cd671646386c7198d9481571ad490e96af0d46080c35b813d023a0eac05782b9015502be51f8a8315162a341598a4a815702bc002828901561fbc390845107de3cb2057c141095215cc0578b0a895312fc04b84a91a5912fe57184a98b9e580a08ec6a3040604f490e86b72d5e0eac15c820d0fde1c8408e8f2d08a20fbc5418a1913e62a3452d8a890ece0c442b9908288a31fbc6f68de716164dfc65943ef82ea325465585cf26c108361d596af0ca62ef41f781ed10461204766845118e20c9ca29820d088609c41b984f313161912252c31104ea4d4c36683b916bd127e71095992a5e387224ec65312ad120e98692f48903208c0188c7108be11ca23fc65327bd11eea5a8fa688f32a240988dc688e3370c0988a8288d72bf409889d688cb2ddca1384fc88b30014407829d1eb511461ea815106d5112609589d6871f1aa436083ab00ba0c141c78a2d082e1fb41e88741049218ecac1442b82ea2ed2213c12f170d105619495e688131bf472443f18e522d2c26b802f0cbe3e9a1e8c0d90fda50945a5417382e6120a05bc029016e4bfc0df83d102710fbe06284cb0a8e1bda091c327048a08049a88122816f02dc10143eb8b9e4eda1e8c329021a0f421f4c53918d10946029825087bb410c7018eb71ae10f669c9866d210a233c10a8b2087a309344ea43cb80ae08da1dac32502750e3e0f1963486df1154258433f8e0e4d6c40b879f03922dda158d3970cd109fe28b893a83eb17442eb8b9c835705d49b941438052050a0b8c215053d050e9c081432aae05c40d581f5075e2a74aab8795155507d615389c704fe104450241ab856205c40a1833f054e1e54a1c8131035630b40ba8783258207d4a5242b182e217fc158433fa8720e2c3c381210b2a10cc2d589fe8287050c19f8171054e0ac45988b4306de2cbc1c78a8f04fe0b2a1c7c9db1e6a25540ec86e523c22cea1b7c9db1d662ce43c181750e8e1ffc1c981f584e6565a0b8d38103ea1e540b8414381460ac419f82a706de0edc383882b2462351c1f1814286df1e0c3b0876506de4fca1c6c5710b490cfe01483b3067d0dc67d98c90867f0cfca7b838a867f0cfc1b895570efe1e1c43a86af0cb90cfe1b89381067d0dc61d590ef01220dc4aab814915722bfca0d89d886e302440a481f486df555c55c433f8a961e1a0ebc1e303ad0c6e02b923902710ad68dc96488563052c1079310829700a415887e3056a052c10f83b50f0d0ad61588ed30fc6087c0a590ef17990ac610f814b06e105b605183b6829700a40a582b102da1e549f78b8c8563052c0b690ef0f2a3b4c5cc416d805205b40a5838b05621d3c5c5886d171905b60a582b502da1d3c52482b1272505b64f1816d17150ad60a590ef05690b863bb8a1a856b0e2c15882b5287204c46bf84110b2235e215acb99082216445c842b193c60c6c521414b80520e2c21992710562555c0a583af138a50e2158c2b1067e052c192821f056a1e54877838b086610ec74e87830e8a1d8c5e98961119a12a45db85f921f6233a15ac36f05c1052e1c682b5071610fc21d87950296087c3bf838f2872104409586af14a90e361c682b48723) (q (ReplayFast.packedGroup 6 0x3e480980f11dda0dbc82f84e9196a210c8d69626821f415481d836d23b21f92070c0db01823cc404d923d021d007e1b7905f20c6007c019c62b20c1007e831801f20b60fc47768033202603e403c842d20b901e607c8e77006a01e41b7905f0a160f548fc80ff20aa03e473b807f00ce0dbc82f850b07aa036c06280c1017a138427480ef27564164827842318be0aec26c86c701c220448da88150f821f54487836d035e3eb402d8fe9022a152a070c2990576019c13e899703e640ec49e847101c206bc0d98fe9022a3eb2019c07900fe019c1b7905f0a160f5406d80c5035200cc04487d5107e0d348da853d1cee138427284e901f6417482c9055009e12b41e8403380f20dbc82f850b07aa0d3473b80fb20aa0afc15d9057209e00cc4218841235a1f240fc962320b907e61b7905f01b6030c36b80ef0fca40ec0fe92bf05860a541d28397013d03be27084e9110e108c82c403387aa0dbc82f80db0a7a150c27084e50e5a00cc82e4079a0ca01e403f806706de417c28583d501b6031406082c10e5e03bc18c8843108220fc80987c10f9221540fc850701f20db40d990571fd239dc2168fad006a417408a832709c213a40a9905906d23c64100893c86db39dc2ef903a8067221c951868711ed007e1b7905f20c6142c23d801f20ba10a41b68eed01e203d473b905505820aec0199065209e210c44387c109ee12021b6d06308f6007c82e836f20be142c1b687d1109200cc03c436da0c611ec00f905d085202f41b68e7701f603e482a901305820aec832904f110e1b5c27091350fca3cc481d8f4f1ce607f468f436d803e41741b7905f0a16123c82a80ff06d9123e1ea8033108611c63e08e4e872f06447f4401f86de417c2858471108621043e088370f92007c03cd05501fe03ec03c42f1869a39da00fc3d506de417c15f82c10576415c832904f072e3bb427287e5207607f400f905900b6393c73b80f9091e0bc4809401f8982176c2ee801f1fd1123e06280bd0842128c0188485225a1a44ab8439781e239dc832836f20be0e5c240c14720b111c61ea836f20be036c29e84e509c63bb482c80f520aa0b04238447b80c63bb41f8c0f101e601e61b68e7680670f541b7905f01b614f4270910507aa0dbc82f80db0a8603bc39690650d124eac0198d5880c70dbc82f90630a160f5406d807f00f23eb403181b307e101e61b7905f20c6142c1ea80db018a030c05e8079202603e4afe8e7720aa00d403991f90f8a13a4424905901de11c61cb9064885b39dc01a836f20be142c1ea968680f3418c0d4807f06de417c28583d501b601e41f8c8551e3a20fc2ed853d09c213941f84079839a0f541b780611cee01e4321894687ab0dbc82f80c5090e418424d8495091e39dc82c905b01f603c407c8421072e4154776901320ca1cbc31882c108e2418c1ea81a9224e10b42d880631f5911c61b7905f20c2126c73b848f20b603e480984678b6a11660ae8fac821f3d3c087905c87ab0dbc82f9061092a416424d8e77009e123c82d8421017a235445980f9202618c4062926d0d1a0e5c07d864307aa105c82b92b10a3510b61b7905f0a1601fc06d85411e3a138427285db07e3441482e43d58182030c05e88b311aa27aa1e8c423110e1364233904f0d8e19d44cb903a871f0e5c82d43738b6a416a087c1911fd2043c7af436f81fa39dc080836da0260d360b39060864f027414c9345209d0bc67988f4e85af404c73b8ec102c2461c7a742d1a426526a159c029173d09164f08a3102562de20f6d41717b5072e3c68636802b09140148bd1164607b468a8a83002a11c43558a8303da074c68a401583da3454591801505da386c0e5802917a2551c19a833b0e960484057d6b90cd500560148bd1164607b468a8a83002a3824aa389d0802b02bc6ca802917a226c422d94530566083c118954b00290ace0578d9500522f4459181ed1a2a2a0c79081210493074c35540af80522c8c0f68d15150613847ac95471c121aec35a80ae848b092412242858ae2284a124ca830052584c5e84245875e331211ac7690bfa556a113c18308590836728927083db07b41d58cc50052472c5e841ed80522f4409092ff08e1072e35a8e0882e71b343a5833682a34c0c0a186b682831ac400741378ed61d9c63641358052233a091c5ed2c89047628f8a9681ef2da45df82ed153102de22c885a8157006cb3b4087810e02ac733848f1cd102ae2488493206d021e8178e65093640c203bc3b30d762ef4043837b2d2e00a45de877d0d72009c00d802f064e0914a2981231d420db45fb83d700ee001a043c3ab2d2e120435d86b9004e0dec35a86a3015631c435180868157072c09a949b01ed021e35c8bbd0ca65a5c3be802706f600a41d5802f003a161c1d9903f0cea256c2d48007026e1ada03bc2d70d6d009e03b8405004e01dc1e983d706f60eac05b80870156194c35d86a30766255c106933b023902ae1d980270efa01dc1ea83d3015603640a08659049a05ca0a0c37b00ee0f4c1ea8027010e02ac06c921d2cd61b12055c08706f6009c03b83d507a60f5c1d581e50c8a03143be921d0052238c42f80fd069a44e405592351e320c7a055c019003a06149e283f110c20b42043c3b3004e0eac03b83d507a60f442b1828480ef28b41bd877d004e05040a881e300ee) (ReplayFast.packedGroup 6 0x404c02081e3242101369088800808300f482d8067003e00d4809800103d207ac0d081b7037a06ec1fb8fe920c6415c04080411002497414a8d7b20a9010601a9013000207a40dc8fad03d6007c73b81571e9e0ecc8e1403d803e00f425391b0807b007c01a901300f23d3c05191c280673ba473b401f8066007c82c80011dd2239473b4033806a404c0dc801f20b200040268153230e00647a7803320c2059473b84a300f500ce7768035202606e402691871e9e00f49488fe9032601040a9802500a20064071852f0002416c033803320ba4a94243807b1d0900ce01a90130372461c7a7803d25223fa40c98153020e00ac000806120ae06b48c6904f059e00cc1d581e680c306e40a9802505a6103444c91130eea09fa026c01f20b201347a7800111ca01e2026c3ef006a404c0dc8041003e4164000805903ce04e4206831d1f49010600f90590002239400f9059005239dc138805b20c23ba40b291331e9d007e77680e3000213a400f84870912125c82d8e7704d201ec136903b003a415414e87e51f921f3c832881b05825c1a00fceed09d20104219852f009a018c00f8061011a417427e841d088a00a42c78025002e230c09f812f1e9d01861728e7700c213a402080e300fe00d48098051028e47e43df87c50f8218a43e4884910ba14fc14a872d105e254c0d090572e421cca00fc04d1cee3bb4414801e80c7013473b90551dda11c427487cb1072210c42e87e523fa0a5414c903b20ca413c0fe8bd905b60a3482e86c7258901367768089003a013481d84e900c609b482a87e50f961f448d6884923fa41947e4923720b50226776800100f6018e25390611c6a416a028c50d0a16419448e9062806b042c01a8f4f02c6418201ac34d1cee012c0149132806701fc14582c3052a419404c82cd2339007e3e28e4e800302f4060801f0eaa018c80980011dda03c473b816105ae3d3c18e805109890006070906300c6404c1b7905f0c5e142c1ea80db00fe027429e8841107e21143e487f700662ff404d8001007e00d4044903b1cee098482a82e7013d00ce05c8f4f00c6404c01980c1032202ea04ec36f20be13a404e905881730dbc82f80e120c6018c809862f0a160f5406d803d032a048c82c809d23a6026a04ec03306de417c06284e109ca317c82e406380c63d3c07c80799cee059483040638066038483188331fd206bc00f806303fe030406180c511223bb403f80f91cee00d407f905506de417c07090630a160f5472780dd0f7e0afc16082bb0f92415c832904f149e0e8414586d7052a285c82e40638182030c06288911dda01fc07c8e77006a03fc82a836f20be0384831850b07aa036c81d8e4f01ba0a743df82c105761f24832904f142e0274077905c8067038400f875b0bb617c400f80c10236061419280331dda03c407982d68067007c019811b018206141d3904f01060e8c82b82c901c2418c0da80631cee03e480981951e9e012c196406386de417c07090630a160f5401a971080670dbc82f80e120c600cc07d901301f2043c77680e120c6045405c8063085a416c03c905c822b0dbc82f83d501c2418c285810f1dda03ec80980f91cee1804238884e81f7007c06080fb20ae0454085412389d2474c92140fb81c2418c1b7905f021e3bb40918bfd07f2415407d82f08247038483181a906de417c317807f0a160f5406d87f30ff6212c424860510c614f43c5878d0e5a139483295f720ba1b5c164806310aa019c82d410f86de417c07090630a16007c06080f501e64154809862f0352043c08a905707f22ff43f9884b0c01045608b836502a5043e07980f11d81038608780f92026038482d85b50217116483040e1821641640788eed00820dbc82f84e9246e20b441b87c901c1043e085905906de417c73b810f0d06416a087c5b51dd1042e1b7905f02161434284838f20c9042e830810b003e043c73b81671dd205948098365242e3d3a087c01f0eaa1d6c1ea836f20be02f407d80f9009e41548098631021e170421084a311662354ad991710cf21e2c3ce870120c9043e00f87550eb60d9408b85b52a99042e00f80c5018602f482b83f11dda042c80980f9115a39dc82a82bf20c2043c0d681b11fd23eb40b292911e9e0c94946410f9cee00d403f83d501b6479a085d057069a39dc0279061069a39dc07d9055057e0fc4776807f003e0f541b7905f018202f40b1815d1e9e3eb42da918720b6235403384190551007e830810b1cee007c77680f302ce404a00fc10b1cee418400f836f20be043c82c8ee91c6a0dca087c123017a031400f80c3022a404c456810b1cee41841b7905f1dd205947a7810d0b6e16d42d7842512be043c82d4123803e0dbc82f84e109ca13a482e905908465944b36810b1cee418405e8ee902ca3d3c02c8123021a0d72091c0c1017a0164086854a822b0bc4085c10b20b6418407c901308ce007a085c0f11dda01fc07c901301f64154830801f06de417c06d80bd022a416402781b309c2139482e84230bd25944b3681230bb63fa40c881a303c205f4083810b06c216dc7d641e18a12019c31887f123321f9c42487d90fe6492c17481e083670dbc82f850901f2404c830801f07aa32d44218841235a20dc3e4923b01c303c477680f920263cc47a780db0182026c07081910bb602ee05d8fe8822b))))) (q (q (q (ReplayFast.packedGroup 6 0x4da0b2c675043d058e5e08169208205868778bc282af1e3c2fc8abb0d95051e92081ee827f085417682a50676065479a4137ad623f849a9412d825a04dc0148b531ece2bac0284137805250e45a9412d99761ae4014816d025a32ec0148cb716a6555c1d98abe825b32dc3568cb900522d4c86d80a3157d04a657793ed1639048e1d5932a823303640bc8644822b3b546274113976a299c76e8c4481c3038455b410fa5f6087a085c5fd0c65041e29884f081ff44443b6861324ca03d48de80fb823200b47e485ba81eb170cb21868926ed03ce5518afd0b0252ca071c52901c503c61d58cc881df2a2453384bb149503a66d285cf1a91038e51f85cf14b5036e0148b86811b405c77781951eb9014e46786f517bd0136939910106c500f632a8676802f00f41d683af002e1344046828109f2014c017839d01dd005e078861d075e00f41d686b501e20eac35f86c10d5217e400b832b01b64facb248e4a802f0ebc01e83ad0d6a00bc07880171d32098c35f86c10d5210bc264812501c6013206dc3af075a00f43aa83250656288c15393eb2c92140c29780da802f03c41d786b5002e00f41d6802f0d521b04131825301de15fc1ce8a2318c617d427c839901d21ce41718b7681d303a43cb83fe81df03bc2c984fa81e300f41d783ad0d6a00bc01188770be617bc3a983990f4603bc35480e881df154c2c9808b84a2140201ec6b5011600f4046c4d1097a3aa440f86df044e060438587ed16ee163200bc017118e11a201ec3ab011600f407782a7011903beb1686a9075e03a42ab85490ab61cfc39c95cb15b6435c0c0894316ed03a627f80ef0ded0236354803d075e023427f84fb00aa03a405280ef81ea5702074c03d2c59038626b8c58811b00f404587392d2a023206ec02115f502362ab87390e7e14bc35f86c10d52023469180db802a4d2c07086330666355a046c5572b960eb42bf8c630bea2ddc0c1839905c6090c2048afa807b022c1d6808d0992133401185f90bda013406d801b0656091c2a2803d077207244a886c10e821afc29785570ab613cc5bb8adb07c60a9c00a813724e21e4c6ab86331c09013601185f9011a1d543af83a9077207243cd89510d5200f43a086bf0ab62b6c1539483002a1e4c0268a8d18da506c6e640db8d5252b41d68023085e17b426684c9011a12cc1d5875d064a22cc15385f90d824fa435f80150c1649ec06e934b01c2508c6ab80db0c6903865448dc71a325024a1440dd854e1f7422e837703d60e1409080dd2846233c76a8c6681bb35d406d89028117037426884cd01c210bc1cd86a901161d749a886628117037426884c9073e038404586bf0d821aa41cd927b01c71d7c3a885f90992134413991750e8214bc2ab939b29060a9c07185131f0a4d2c2e386328117022c30f895081c71e3c71094fd1c2903861d6802281bb0e7c40e40db9a3a38140ec8a8c81b307940f180e51ba2036205ec029168502ee35b8c988173185c49340a7825a04ac59b40638e260394053877300c5027e04f90ef0f0621945ee409f813e027604e814b041e02e49888bc88173027410f867524e1027605d809d017102ee8778bdc81733b4c5df409f9a821e1a04ec7870c5249440fd408982a6045c3e6406787c20c940c34063825210c41aa402f805e007411b405180a2028c57a40618ae2179a028c05119d6018403180671b621e0c87787631b6641046d5406780a233ac1d5809f1945018e6178029173a019c03180b91945018e02883ab19d501860308db100c64e0461740639b5a01846d8809d1b5e014467590ef0f0636cc3a1874707624ea45ce86e5066a2cfc366406180c636b2028c06100a230bc033d3811b6101860288c2f00522e7453b806080a30fdc0338ca3011202746d782ed00522e741fd83b9058e36ac0288060811336c40148b9d2aae36a43c187630111019e033896b12de02746d782ed013e36c43c190ef07f6255439b87631e6a0ef4286960f1c99027e04f80b9a3760854030409d8d7e36c404e809f80522e7204ed5570d6a36a2033c067013a36c48778db30f0600a43a184a51739027635f806704ea36bc1768029173a05c49068da901131a8c6d5407985da09d4399829f0f061cdc37586ed0e861d1c79a86d105420e4c01f95be80cf29440338daf05da1df40318db121de104439983fb1b6636ac3c187870dca0ee401482d10e8a1d1c79a87a7173a367c19b85f9031e178a033cca30d7e36c48778db30f060f8482887631b55018e0148b9d148e018635c8da880a333aca7f821515ea10446d8805100c20ebc6514061985e0df4ab491111b650146a7f8215061e1dac76a805119460eec1fe815506b101461d78af4809b233c9aa8bde8083356c90f4025804a00ac4c1403d8a5a1e74ada40358c76159a00fc5db09bd000601a9013003e39dc774906102ca3d3c00081b9021a079c1d882ac803f007c82f90fd007a16ac0258029006500f600f905f095e418400f905f2d8a3d3c01482450bb2487435b4033827a04e408985a2803f000401a9013003e00f40f3401f803e00d480981bb03720dac01991b123521b0c92886bb0052054409e8f4e806700d480981b9006500f60208629007a416c284801f0a5e00d4809800103c6013473b8e8501d20144553890d09c2015429e90591d8a210a028c001006a) (q (ReplayFast.packedGroup 6 0x4a2025c305005e1aa401b86b50d82017439c854f0aae012c13882b51c79012e013825d21c21b740e1866105ba105c2b4920908c500de35f80370d82012c3548202809704f4a4d80070f0e1ada01bc02f0d7e1b0435a8037060a012c2be968f0b4a0c8c03780ab06b60372025c04b0afa1132025c0fd01f24d6c8b88416806f04f40a88006805f00bc36086a90406013a017c6bf0d821aa401b802f0096013c35a8073000e01d47bb80e309860ae494a80e91e4e05d465f8c9519564e5466440759eee17641a585d12396321a039c6a90d821afc35b8c41048a1d8c038c5d90f01013e35f86b50d820a8c01b802f00961aa402781e30986054c97f91410b12045c265875d0b7238f2027d68f0d7e00dc017804b0d521b0435a8305225e3afc26181b90112482c038872b02b1012e36086b50096013a037c6b50d82013e15186a90d821ad418283b301561bf41e58271049e035c16f8ebf27d247c48e48d970ad1012e35486c104065b02017c0370d521b0435a86bf060a0ecc20b802f01560f2c138886f068900be9df804b06ce0d941b48271005e04942d7857d0c7e526c5d1404b838a054c044802b0032326c79f40378d521b0435a86bf060a09a48d883b3009e01d401b8417077245f4037814b01de012c0468349036e56e40b591c11581012e71296112d8a012cb3891710f321d02037c06f1c4a5844025967122e21e640ac406fa36201bc87e88e50fd64cac8b8406fa36201bc2818e4b1f8a01cc00d81e702a23dda01bc07504ba000436091b104d21afc18280f911ca01ec00e93e903d2140c72580730e723bfc82290a7211200dc85c41e984d21b048d883b301f201ec00d829111ca44ac35f86b5009e0a8c182814b01de06dc5518aef163a112421d8f6e836f3bd405b812b2b3503be54489d72d56286203ac6bf009e09a4360806f018a239403a81cd018a01ec00c80d701aa46c4037830508ca3f5c945854f284a183427381b680eb031418284170c1e1f82027c6c1236201bc12e82690d520c141138019009e012c03a81ff01ae035423281e90e72149c29682330c823cec0a5837901dd08ce8d8804f09ce101c11941e981aa0c1411b841703d2153c3a0423781ae03548d8806f060a119453c83b9080e3cec0a58349002a2a249aa8a8c83ff1b041d983050d52089c00d829100ea01bc12e81ff046e08ee1e98a1c846f105c451836a83ff0c1436086a9044e013c00e91b104ba09a439c85032952139c0ff841704670dac0e69117036f052c0db422780de3f1403d80c1018a03e420b82fb03ff0f5cada41b383660582008c011170d045608a816083f7292c67381d91b1107e62108d9683ef170c7a185be81df0d240778a3f149629cc29890ac83e710ac5ae414f829e04e20dbc1b71495039e07382bd226214420a7c1f7029e1df40f941f78b12053c194877d005204f4b189125040507ce250963083df2e9c8dd8caa83cf16ac027827683c343b473f94710b4906f60f081bc814f029c4ff812f13b5078637e813d090a56cc2be8f0e837b06bc09e41bb898e170a0dbcb971b06220c64e409f8052027a0dac02901fd06ce8e5812c836310242b741af8afa3b1a0d1ce6b11363ea202dc05b063d068688892ff0afa49c44bb87de832b04bca59418f80522e8202bc2bb03ee4c82019c45b018e051402b8032830f00a41c24033806616aa0c2c145043d06062ea85cf00a105a61e18db507fa0bbc0b4403b80764872012c019004905f67fd827882cb19841da4035820200d20abc7770ae904eeb5a823281ff027c5ed40cf9632487a066c0cf09b901ce938949a8077478407f840a8073587413990de802305c40b1817d0d7204ec00884330072116c01d90ef287229040988d3c807728fcb5f8d3a807310cc0b283af064a35d45718a3f1a5a35b4a5e84b304965afc69d92df0afe17e44e98333002900460b1817102761ae400886b50d4635ac1a8854d1aea35b400a8d2d147e1d9c32790731a92055c69d82d92d7d00460b186b502c605c409d81810ca213841a88d6b0e4219c4399801104ba096c74790a3208e039c02380730f7e1ff4223841b083a42ac46590ae8023058c3288011007209bc00090470a2219348d88f00807339d474f8e7b0a22011c40187fd088e106c20e8ea511963a9a008c0e7002241ac81e804700e61efc3fe84470836107483688cb20dd004615e8039209a00ec00893a4807300e406685108307337c1768ae28303058c27086b50cee1a8c131826704a609a46b5872100023a3c84590a300764e9415e80118f7a1efc8ca87fd04760044223413b82fa1ae43518bbd2d2e0eac32983250efa538c63886b502760ebc23983511262117c10f8d7519be2b8c2bc895482fb1ae40be8c95220e325469d83110662109c19b417d8d4615320bcce8319bd05c60b18c1b0d7243bc60c416382e228dc0b1892a82e300a45bf4169861e51549dc9319227a14640d493b082c7058c9cc8d5e82c743bc6b04161814603de07b8b6902c22efc0bc8a9881ef03dc5e0838301ee48745e0416181ee1afc5e040d1a1be03444aa40f782d21a8c5dc814301ee1aa40b840f782c21aa43bf816301ee2da456787130ef61e820b8cbbf153205c45b4817993d23cd20b8c6a3079e05c2031c7130ee64ecc031417182c22a64467812d1772050c3bb87830e8e) (ReplayFast.packedGroup 6 0x4946e383fd008a33cc039805114b61dd41dc88171626372a092c04519e601cc02881d916260ff46e583b908024a4c82886e5002a54bc14b812880e7011467982950c2649941dc932f1b9618f4a2c86c10d6a14bc6be83df1a7621446dd404580522e9c14a897d008a04dc2c88371002a436c6dd83df00e501163ba829512fa049430780c3061204dc0f8833f008904de6e383ab195600a45d3831126a650ac1dc8213218d04966e581250756371c3ba8029174e32ac18881370aee013c6dd41258052372c5d383ab195607bc10a8dbb00522e9c18886530d763ad469d86e5024904a635a88891b75049647480508007000c0b440138006004a08fc0030fa9046e00187da822f000c3d740f9800645da077c56508c60f741a3909e81c70fec66f40dd9ab21c8425f85210e06246206bd4512ac100e629a94df00ba1b941078038816f580400a40b58f161afc01d40b38d722eb2058c76d243a499430991e106be03d431e408980761ae46ef403b807600a45d9804b011202c46d140958b8e35ba01dc03b0112025405980511b26012a059c08112d21c8a058c43d0329025602585cf1add02363568bae8077022401d804b00524f2c6748b67159610f49ee403b80760ecc67e403b811200ec1d9804b19d210f42e78995144100ee02580810eda121c0148b9b16ce3a8c01d8160811348741be804b090e020435681a0809702040258089011a37bc3618350811b02040258089023e1acc0a08d488113022400786c1005202160518084811302241a886a108223792044c6b30d3a10446a1408597662c24aab8dde81071bfc3c1404b81460204041808d0112352435d8083161633fc02580851bc2025453b8c44812b055c58586e512a90226040808d0096021404495570166025437286bb12aa33e204ac1572aae1aec056408981122b62025c083010a02d402586bb161602546f0404b810a02d435d804b2aae02c2025cb03157a012c188838b066e1e1c2ca925115e5012e574804b071502d60418d490167003c20886a31a8502360408085010600a40468d49001e0eac64483111466504c69791bb041e087c97d845b1e421024329856e811b1aec0468de101631abc2088dda815b4e0461f4095842a22243578014811b0eac0468b0b130232ca046d55701131abc2088b04810b020c0148b7b176a02143b186af175d021601480830f062ed2041c6c309a9020604180811be1020e0418d4b0d5e10446f44083810237c4041878681031ae40408de28107020c6f185d90d7237c2041c4870cca55742ec85d51b4e37c46ec86ad0ede4bfc2be92710a564e640d78ec9089656ca040c6ad010237a41ca8da6810300a404086c3010600a45db40839a9610f4b5f8a68810329a45db8131287237c203fc2db0dae4f1a03ed421043d01ee0ee805080eb10cca194073851202ea037c3112956017629a8473086621640c48730809f1a8c00a402d8cb20bd2006cb9713e6025c551400b834605740b38e5a8007013c3c1876310d21a8c00140098c624392001c009009e43bc00189a92aae01d2001c009009e1e0c3b188690f0e000c2c8803500e5002602787830ec621a43c390ef0006028c45b85910bae229a001c003257a013c0018029119e555c0054003809e000c00490ef1371002e05188ae8013000c004886900160174037400b809e000c004886900161a7487789a88017013c00190ef137d002604280832781000e02782a70f061e1c3b1886900f600240018325009e002c35d80728017561c729947680131dfc90982d1045e51da001c04f054e1e0c3b188690006093402787830ec600b402782a7069e002c0598081010a01fc0418ed91fe63f9c04a913509b609047f78ff11fea14144054003809e0a9c3bb93ff0006002406983e7047d00260c693ff052649bc01595c306e9000e9ff807d009e0a9c3c1876310d20d3c004828f1e4a000c89a94452895000e14a800b000602cc04080851fc63fac10e82408013013c15387830ec621a41a780ad016a02c40598081010a035c1f3871f256202247f580091f3e00342da900480fb013c15387830ec621a43bb807d03fa4ffcae29193131256ec15780d301ae08fc4ef8089a26a513ca254025831a00940dd407d8102020c01682671fd900b602782a70f061d8c434871d0eee06344ce811b2c6200b42c4847d224d01ee03e814880e7175c4c8406f8d4626a202ec08501064bda027c029009e01ec02e808100fe3d9c0ce404f8146013c0378029112d01be02e808100fe074c0958196809f01cc027807f01064b5c236806e80e700a402792d700e5017602e8879014621ac02786bf25ae223203dc05d010201fc43c88bd25aa248a03ac02911b9013e03a8893010201fc0ce8121262a013a03ac893010201fc4c6819d024201d497f897a80eb020404292b2809f25ec96a804e80e71afc468406f8d7e1ae44d2405da796013c1d593c31225013e01488d6809710cc21f927115e500de398951b0c6500d6aab838b086649c4014877f0f061e1c3b1838127e100be1d58305005e00dc013804b0d7e0ecc01a404bad1e4d6c3a081d7082e19048b8887e806b00bc01b86c10d6a009c15186a900ba0c1439c854f0aae158c025826900f6052c00c8015009e00d48bd85c2809f01ec00d814b2c2202a41518417227e070c1a08151016e))) (q (ReplayFast.packedGroup 6 0x2e1c51f80d91a7604c48e580c481b30ec45c383ab220e3252068c06f1a5903161d58c94815f00a45c386b502c603145718215147e535419d8d3b02420cd43a580ae818b0ebc2cd8029170e1ad40b182151309029606280911b761b0c007818100a202446dd80a50d7e36e2062c0911b7625c439140a58eea2d6203fc0a50cca01fc007843d00520fac467407f8052233c04886c308f201fc158821507662c9a052c07f01224f2c6e3407f814a00a403f80790122371c52b805103b204f48e781eb1049029601488cf00fe30d48e78ed480ff00a44678091014a37fc68c8a8908f2076403f941b18cd01fe01488cf01221dd4b5f91cb229a0ff4219843f1992067c0b583b91b32023c1d790d70a0252843d0842f00fd029601488cf0cca1b0c007843d012a5afc537409f805205b2048c0090b92002415385910f0623bc0a44063839e27ca020ccbf042a2d7200cc0a301b2027c031801914f20f5c9d486b52d5e1aec1bd91fb2b023edc6c040198756027c04880191922184c932840718dd006606c86bb01ca036404f81230eea0eac0318019018a03443d48e270f0d006607280d9013e0eac048812300c61dd402086bb01da1ea400c84331c4e040c68087808033027c06c80e502461dd403183ab0122010407686bb09fa029400c801d04623f2433b87572a9903b629380d081cb03641d580910d6a039402085210d7615b2072c0e502461dd406c83ab00c60314068809f0aaa1ad4118867504a9039606c8775013e018c07284770052089407e81010606031406186b50d462304392879f080609c419e82050b5e134a072c09f0aaa036403181230052194407b80e501da561c3c040f78ce20362072d1ed021e12a422d81b080c7036403b83ab01b20394014809f00c6194ca10810f0f0603b63b28763294a1ffc5028e611825039606c822301b2027c07288232d2e162463840e5813e208c06c80630ca61dd4014875d065e14ec35d8f292c61027e04f83ab01ca02440a440e5ad5e027e00480d901ca087c3288029041e483c04f40e58eea0364014821f04460eac11880e50122209c3ae832f2ae24bfa072c0d901ca087c107877f0052483c3db40e58d760362066c2670199036600480d881c724cc54340d981b21abc0a1869681b3003c09183f701c6039406c834f07ae4ea4820868b28e60dec1e783b3287e000414785d9044103660a180d901da003a06cc02901c603dc0a583b304d2099c13184510756024406c841707b6054c18d93be81ef5a8c0718dd1192103b617c878681c7002400781431a8a01c2068c02904ca137a066c263082d013e23982ed0e5a0fdc02789550e6e1b9497a86a3002a1bbc35d84231aea038c1ee83b90a1e0332027c0d101da2554377804e81a30bb432980f709c24bec4aa87370dca14e428692f52c3a4f7c06884b304e60a8401f804523c2266c6eb932f1e6a4acc166883a81ef0bb44aa87370dca478486e40ed81da38cc6ce40ed88e610cc176865325f637344aa86e525ea58749ef84b304e637c495982a12866064c546409f80120b2a04ec1cb0e6101e602d8079001233ca03ec7670dde192444485110cfd01e69cc805b97f2027c676805b075e2b240148a7716c9016e58d8cf300b60274677807d19e203b403c8cf481db432ca0a405b80fa33c40288b1b00b633ca04fcb1b0d7233ca04ec6a319da1ab40a18cf280fb1aa467786bf082233ca03cc9250e45016e314950900a2287c0c09190807b113c01e40258b3a043a004c05b00120094938843325fe048476987830e8e1d0c8778029066e199c5e6405b8012009476990ef08ee115c0c28029041e050400480251da6028c877805b241e2a9202dc009004a49c42198ed302a243bc907809d173214cc0e040258012028c877802527de04dc0c2820f01ed009605187870f061d8c9f785d9004a353c58886bb006a37ca012c009014600943c387830bb200a42be875f00f2016c09440798afa2a4457085a2804b1e0c3b1878700124fbc0518999024a1a8411e4009814600243c187630f0e43bc012809f00f2371459295570b9a382c6b486530b3a01f203cc079013f1e1c2e8800921de00a45d44025801243bc3c187630f0e009469580798f061d1c19b80090e861e1c87786a31a62555c333859515fd00960a8809f001243bc012834f029a00a45ba88db119e4cbc4aa8f3521ca01e437681a70a1a03b41e688050235053600490ef00522a92004c1510f0600243e9886480131e1c3bf814d001258fa0a6c15118ee1e1a004c787004a00d40a6815700123cd20a6c77f0299055e3c385d100a10536a3286bb1cd901ce3718666804b00943c3877f2b0e00a435d81f52b5e555c1d9963e804b0dec87787830ec65abc3c38d2b02fe34cc2ec804b08fa0eac039814d02ea00a409e8353004a3c9a0a8c1510d6a1e0c3b190ef02ae059c0ac8e0a82cf05443c390ef0d4e1c142b5817f0afa4bfc0df8b6f0721055e0b381510d6a1e1c3c1876321de1a9c7058e19005251f4695820d02ad059e0a881670d5205620b3c6b50f0e17640b141598f061d8c877802928fa555c0abc0a31649054635a87870d82176400740f78052483c07b4141a41e2e2209bcdfb006a2c5a094c00f24a2052a092c8a9006a264a039c5d11959016e100805b0796169a022c04500e601446798a5b03b2) (q (ReplayFast.packedGroup 6 0x1e1c6c782a70ca6043c877800f0b9a024462a409d8d6a363a044c3af17cd02169c08bfe810705d40bd40818dd2233a038c5d5001d019e3e4811e80bf1b9437780b680b714cc007404b887a003a01ac035009643bc02d803501ed016e01a804b018e299c67f81d32b5a32cc1d780ed01b200d6051805b006a017c6f0806700e204ac71f8b0a80bf019c038812b00be083c19d405f818e016c01a806719fe074c038812b00be00a40408d83239632cc0cf809701f90206204845b1e424bec23980a30add01c6014805b176a00d62ec80350c521bfc3c0405f80b600a401a862900e2017c5da407180521a1402d848700e203a49fb8da480e3176404892ed0101019e02d80350c52299c02fc6ff00e1016e063805b14421ab4531921d0d72298405a80810d7e0df45328e471401016e02d92ff090e00a4356876f273206f202dc05b025600a409e805f0b9e3ddc1be86b9066e0c3c050405f80b64e6476e8c2c80b700a49cc8b390d7e017c063802916ce0f0c35f8067176500ee07580f8806b00d435f803a806b00ec063805b19fe1ad467c803501462b2a02dc08300761ad402d8de10236016c0428cb3011200a4a938bb4811300a45da8a671b4a0ebca6a8b0a80b7016c01d4085805202144f380891769016e35a805a81130764ad689c10095021617991bb010a02246f082150235022635a803a810b00ec02d81850d660244007946d0101016e00480ac807700a401d805b013a2ecc5328cb1011237bca588da32376083c0c28084811332c40638cfd14ca0764ad68088813b031c01d8029013a31d45108b670622472ca09812125fe01e204ec05b0076027450a80b30782036c53386ad282a298a06dd0ef016700ec02d809d009602cc4e08a668167020401d805b020202760ec809d009614e42ea8638813b0764ad68b1301462af2046c3fd01ee14e404e40838106375a02dc03b0052058452f812b036500ee02d80db0d7a016c06d81031baa031c67b802902c2000c01d4067a82a023202fc03b0165016e033810301b6017c063802900b6048c5b3405b818e0c3c0918ed52826048497f805a824707648a583b907860204025808927fa14e412f410380ce017c0638bfb187a040c621411b81462c2a06dc06700be036c62193811bdd036e06380db19fe4e045fd40db81b6046c1e193812296375a08dcc3d02072c4c1d78aac81b7012c06d8c3d188a07645c140dba702036a07ec3af1615036e6eb81d9075e3cd4585406780be2804033938114cd019e02f8a010052279c0638a2114ca000c01d806680bf031c004805f010203f406d8a671442040c1d789cf058e29fc5314113864a47d2081c3b901b6031c51080fd075e4cbc4e740db81fa017c063800901b6040c1d78aca820703f4081800900be036c1d78b008207002402f80fd01b6044c1d78b0b0cca040a089c1d901020ebc5858b030ee20ff41dc837d058e4ef458282390ece0dfa06dc081018e00a406d816116262d9a06dc0c70226540406d8b1314fe33946e7411399fe2c4c6eb40fd80522ecc1d78b0901fa54046ef40fd8012342a07bc6c3001d017e004878b00be02246f7405f801203dc02f8dd681ef002407e80f682071ae45814101816a019a07ec78b009614e41f083af01fa076453389cf228a0bb4372873481fb1e2c02585391e6a18dca668b0a81ef031c67f80b501b71ae467c40c7a796031c1d983ab01b637bc65980f70d6a378207bcb0b005226045da40db961600a45da80db01ee378403b8ded0d4600542bb83ab196503de10a8889237600541e78cb281db37840148bb52a022c2a06dc0292796031c08940d98d76003a056c143015903469f68024818f00648778080814335bc61f40678d72298202fc0b50d7900c63bb82e107c2527c02f96a9150223cc387905119060c9400b8b770fd650dc05084fb08965aa419287cd153e019c1058030815f0894002407d892a003a012c6c1001d00466678ccd0dd23322007c02900224f2c057807d19b601f451c800f018e01f401281632a022b7c1d78e83191d003e008807d0d721ab40078d68818f01f40578b80818b159485a407d814600940b180c701b201f486d8ae480fb058c06d889d01b2034400880e50d7e0d4406286ef0e66505437982ef00fa0f1c8c1811a81cb3b541e195b102aa0ff206dc16321b603660688029018e2e2454980110d7e29fc1a840d181a24f2c00840d1958a00940b1802921b62d82063c4d50021031632486ef0ece19f428a93c8815f1ab400840258d720046012801100120a9a027c00902850096012801102ee002400840258022002400880290ca619940278b3302e20094048404fa702004606d8011147d000e7238002802300440278d75018a05e2027c011009e3554a248ed31a75013e007804f1ada194c0088387018a337c057835112ba2c4c57180c700de34b4a0c8146818f02bc062835119be2c4c57181d9009e35b400780111a9251248ad8d3b024204ec068404f818a337c0578351009e3554589859a809f004418894131a761b1c00783370242031c696850f0b4a0a146a44011992a1b240628cdf015e0d4409f8b131aaa013c60c83312a860042027c0af018a0d441d78ae3030658f405780c506a2337c5898d55061e504c69d813f02c605140c58d2d086652f46da804f0496143c6ba40c58762) (ReplayFast.packedGroup 6 0x13ec0ff4113a9fa03a204fc08707560122043c08700520dec017408782e21ce4360800f01461ddc3d88029076e0f8419294a10d7e027c137825b06ea07ac10f85b5010d027e3bb809f07c2084c0894171814600a454093a9043503d609e81eb083e4c0c79e409f814600a417089a1076d0206074814d03ba29dc0e740498d7e0124040803101ea027a09bc029076d02060518029010202840c0817f062e1b1c10686a9002a193c3ba81370c3a00a40c0808b03e63c8a040c0810d52005432794f70d6a199c074408182e21ad40748981010105c605186b501d2058c3d886c1001e21d49a6818882a70c4418781228103020409141378f3e1b943664135836608540db40f789c212cc25d8035163e03da04ec1fb07fa069a027d393006100ce35480148063028c027817b02a602740bb8185006203a409f813480631aec01881b102a6013c0bd809d02ee0bb4ab3800e806306140148031013a05dc0a9804f02f6233c09f803301d102760a980290456233a018c029119e05c40a98031009e061404e817b1d0604da0b8c1790062013c0bd8185013a00a446794d501d21ad43518177002a07d479a93c929be07342fc852f1626190c0b8422b8d6a089ea8080e884471a8c00a4137875e04da004c0092cfd03b600480ec81b7002406d40e9801203a205bc009016d05be004816e80bf002402f401180120042020c0090081018e0048062808b0024022400d80120032077c00901dd088600483de83f700240fd4115801204520f9c00903e5038600480e0843f002424c40538012014a05dc009017503ce00480f283db00240f640158012005210ec009093d083600495b88417002423542058012505a101c0092d1501b6004806c840300241ee41ff80120d1a0fec0090d6d07d600487ee83e3002430341ef80125b8a0f4c0092c81079e004959883bb002446c41d78012234a0e7c00911f5072e00488b0838f00244de41c5801224ba0e1c009190107060048d06837b002468d41bb801235f20dcc009185106de0048aee836700245cb41b1801236620d3c00919cd06860048d9a832f00246c441938012292a0c6c00914e5062e0048a8a831300244eb418580122a220c1c00916e506060048b5c82ff00245a2417d80122e9a0bdc0091a3105e60048dc682ef002470f4171801237fa0b4c0091809059e0048c3882c7002457e415980122caa0abc009162905560048ad082a70024593415180122cb20a6c0091169052e0048e02828f00246274145801236720a1c009199d05060048c6c827700246e6413780123322095c009193904a60048ac0824b0024666412380122fc2083c00919550416004891481f300245ef40f180122ada06ec009145503160048a188167002454640a180122a8a04ec0091c41022e00489f2810b0024505407f8012296a039c0091b95013e0048a89075633240149613119d00c600480311a3203c40048029119e2a241c3804f014603e45934031814600240188e1f1512022c6ff8b13164d00c60048a89011637fc0398085075e2c9c35a80e900fe00c46cc86c1012e003c048c43b020d022e042954300e502160048029119e2a2463380852836371a042c00918ce3b4c6ff80a3001200a44678b27010200240428b268103002418794f901d101ce0048cc900e60024040808501462c9a042c00915122c4c35a8e1e8103002401488cf19920c4407480a329f22c9a039cdff1da6013e0048029119e2a24a248dc6809b00246338c6b0dd231b200cc00916562c9c3748b2c800f00245ef808101fd000635d86a3001201dc1bd830505ee1df446087ef0e42001c1bd825704c600045e7400780120f74062400184ae09b413586a308a6003c00082fd000e114c22d949a800f002418186a30d6a116c21980071b9600647a980348033002435a86a308ea1014949847f07563e22003c009002a114c007845b0866001c57e8051008a0fa46e6400780120b947a9803508ea1ccc00c929308fe1fba000c6b508ee121c0268009009e00a409e8001090e1ae400a86b7000e3dc424685590cf619d43378f7b04e2037494e89ad0209013e0048029027a390c35c86b6809b232c026936309f613fc33a841504e20aacaee404d91960134880822b01150066202927c8013002404e801900120244039401980e600640048122803300240a5820f014600640279381010a280c62b8aaf0abe308204dc61d0069024635d80b28033002403980b30d7600640924073801201cc048859d0d760282033c067013501ce0048072824b013c185409181220c0204ec6c10139048e92880b2823f3ac401a411bad4200d2087d30f0069040e9898034820312cc07ec5ef006902b6854803480e700a404887870f0643bc05687430e8e1d9462d8073168d02160a18084812b025400740fb8872003a07bc8e7261d03b665591cb174d03a60148bcb14f604ac07b8d1103a603b40148bcb14f604ac07440f9a5fe4cac09080352cea05d47ce92c081ef29ec0148bcb025600a45e583ab01d103d63ba928102fa07c430c40ed833e13bc1d78b1c81d749ec01a40e9a39632fa06dc029179502c636191e10c2644443b680b10c7a03d407d81c681b312e4258800e818f143c01a40b797be0c4466740b58ca65a5c769927119964f1414140b3a4e2363c33a80a0815b02448778c548143)))) (q (q (ReplayFast.packedGroup 6 0x5e630b8962819300a40d683b3082e07341d580cd019104760ef8128819b472c094812b135e0312064c08b001a067a04ec029279606b4172830505fa0c0c17b81a704d6033404e80a101fe02a4045800d0542067c0ce81cd02d6032477b83ab07120602064c0a903ba072408e80c902f102769e582fd013a03b60d68ed5035a472c19d86a301d2038471f83cf025103369e5809d03a2069c3bc8029045203b417e8305005206b41e780270d460334018804f01d2472c10a8107248e04aa076c029279602743bc822905fa069c18180ed015206c2076c09d0ef200a411481a705fa4f2c0d680ed0372059c0ca833b01f61a8407040ed835a0eaca7a80ec834f069c0f19684834f0bdc01493cb03ce069c471863c834f00a49e581e7034d07ce0a9833683cf06b40ee83ab239604120efc0970255027604e81d1880a49920d8c00d017503360b180a11e5e04a204ec1b12796005417b8303060a0744066809d03e9033617e83052796077c18181ad075657342078413080a07cc7bd9079019a14bc8cd81e7208e31a4780829b02b107ce209864483bf0c0c182809d8d76027497a84130e0619120e8c8ab097e2f820d8d3cb05fa0c141728029002a06c407481d121b605420e8c0e921b62bb40ac41cfa10a03a20d8c0f915da03fa0d6d3cb00a700a40cc40338052014c01941ab81f204c4059405f84e6017cb0b41a78c22110a0d1c0ff00b606ca0bcc1b3001a016c77e415ba16617747ff400b8016068c7e6815b1d59020e05183ab009e060407c808b034e020c0bc41a7ac2e066e013817e829f028c045814f001a067c0ccc12125fe07f20a7c63d0aa2053c5e381d10ef608a20a7c08b02fa07f4007859926c206642b881268087008c0c180a30116077431e814f01fe010c4b285510a8e066c07c811b282a05fc00a823b0ef608a40be81fd027a003c7c1419b8a8e07746484043814618f4991800d0086022c0cf812125fe02ea0a7c52f0142022c35a85570aba03a40d9817720e9013e003804e806b05fc01a81808087073432080430d6a03a4051814f001a06cc297855d02ee13c2021c0a3029e06cc0118183008603e40e680a1011603fca0a80150fae41d42199271036605f410180fb030b1a84074414f8046060c02181cd011607744b294d30c8214bc2a3811b02fe08ec0a782e50ff1053e39b80fe823703e43b4879102f21a54084c3ab0301010e9c6817f006a52fc0c04035818e4de40454023804626ac01a814f01fd00d60518035001a06cc050808b03ae005c35a80f901d206140cd819f07fa05ac08483b9035a0f041e183c5030205fc86b840104e60baca6186c1008608440bb94bd096612d408d41858146008c35a80e9006a00340d981cd22ae05dc3eb84f082f71b94a8587a482f303e407f86e5000e1bbc00a80cf254100d605180a1004600d407f814f039a0bb4321852f0e6d053e0518f35014100d6a2c8023811605840a78181006a05e4a00812102f606d400b80f9004617f49b985e3071a05f2011c023013e03f2011c0cf004505ee0b0808b01462c4c05041798116058405180a1161e06ca03ec0cf023500d60b5807d013e00d203ec0a30142022c0b081d900fa3cd407f407d8116076400b80f9262e446435a86c10d5203a403e8171a10a00520a7c08b02c2076405180a1029e56b407c414f870e05840ec8017005603fc0d9890905da0b541c48b0e824f05ac01a400f8b9e003a089c539001d036e2e3800e806b17c401a40d18bee00d2067c4d1006902963058034813f161401a405980b2053a04ec6531b1900be014802e812302946de4067802e033a016c161005a00fe2fc85fd023d00b607f816124a2003c29c85d50c6500ae016803f00563acc01a402b81fe0584048800f00ce1dd40154091802a0124928817d030200fc0b08889210a085c1088437012216540ed808a812349440be85730302176c36384e103ae4d8404581f323de049c95985fb2a5a004a016c6af001e1dcc07f816100ce00ae9f88b588037060400d80350356022a00dc2950036005424593c88037134432c802d128a006c01582091295019e0b09251001e03fc143808a807f03fc0c0803101221b943738007002a1dcc01f93a90f4205fc1dc831726a500fe04880ff00621bb43758295041a06040b084e103ae060c176829f054200fc9978b131e6a0efc0ef806681230a54106803101fe0604027816129fa03a4048952f002a01a435085f9001e4fc48b14091a4a223a400740878efa08a2027c20d0062013c018820d0d46044a040c5350365013e36380072a5e0052024c6bb01d1009621992c7001d005e0438049009e005c040809d013e0244012409f8d7e1ad406d409d80521afc0d9409180521ec40408161010e012402780170146024435f800c81031ad405180870092013c00b86bf01d2020406881b714ee06e2040c6a90d7e0052027c6bf0d6a1aa4360800f002a03a40408171009e1e743d8808700920f8c1f283b90146027c9f6809d16ee1d044a8830716f9020604380a300520202027c6b502f210cc074804f0eea0bfa0bcd21f0052021c024870700461b94383873900621ec40b883b9006a027c35a84fb01d20adc04e41778876003a0b8c6a90d6a20ac94986e50e721afc00a8171072a03a20b8c031014600a435480e907b2460421984b30d82) (q (ReplayFast.packedGroup 6 0x20d49e493a31cf9000e00683ab003a007c07881510006055200fc01d001a0cc4005801f00423b540a0401f801a0eac00e801f006a00dc005816729aa03a201bc0b702d100d6198800b000607a476a401f8166021400180dc803b0eac00f801d01e202140a38b1302d10076006800b003a003418783ab003e002c01a80dd031a0bb4187877507f653e41dc80e90d76024c0898036806b002ca098044803f49941dc801f265e05340a4401f838a052200cc72d0032007a016c11f019e17e42414023837604c40c94021835604ea00fc031001a002c0b1820b003e00540c481cb070e504ca59833b2a5e0c4c18a804711be0eac20e8155022e204413d8057058a0fea00fc00b001a082c04e8162803b082c76a400d80520eac04580a10306008c00680170c2603fc5898160801b002c0c180230bf205f404580a101f24ee40bf800d01fe2c4c176932f1e6a05841dc80a522a605ac0c8806b21ad003600580230bf205f404581fd03a6486c0cf8161011e003472580750149002e0148021001653dc074801d00b24e4c01892ff037e04e436284ab02223f5200ec021001603a493884330151002e97f92710cea1ad423b8021007a0164016806300160c34010803d003a04840168ed32c8617e419b802902fe03e49dc81828017008400e8059015649c4769844f1ca6007c66089f7221e147c25f80a5068602fc97a81f50015007e055801f007a00847699271003a048402c802d0afa00d4103802903ee068c2fc81e1016a00c476a804c803f00f400e8059004200b40c3801e8157008401e802d00b2018e2b28201030e07ac10f9022807b00cc1d5802100b20ec41008121005a0454038947b00c500d60108059005a061c01a8ed307da07bc7dc8561212e44ac0ae901c806b1594100801f9f7642c40af815d1d1244ac811401d803a00b40869291240a461c1d680d3015604e42308473263a29c200ec10d005a15f4051803d003a116c2399291230e498c8b980d51f16140200ec03d003e043402c8021005a4a448c3926301aa2f5405680bf0d6a007200fc6a30052043401e80a3005a485c090805912ee476c948918724c644a405580d301aa2f54a7880ad0d6a0a2c24e801f004200c402c802d04021c940319293107a03dc01a40619c7e03a202cc6af0d7615f42d18021002a10cc0e78021a5fe1ae43b7802d0d8606bc93881f90afa168c016876f035e1b0c01085bf230e0354356922880430084016876f035e1b0c2c1402d80524bfc02c92708057006c0d980ff0142075c176802b002a532475d90851112255439b86f302c205f421984350882138c10886f10a6e031c2d1832100c100ae00d81b301fe0284176802b0db20582015c0c70b224e1c018401b805603fc05080f90036272c0c1401b81420e1c02780f901fe038c0b0802d003605f2071c387009e03e4045802702fe0f2408d402b81420e1c01580e30066060a071c0a1070e00ac30980ff02f6255202fc05f1cdd01260be80cb02c2172c5c78048819705f49f880fb0b2d017602e820f161a032ca6140e1818a04c4083408181020582064c01700523f7c0c1808129d5021e07d80868187036c08540b78d4602da060c1c11e6a052a040c08101fd00b61d8802d01f102ee0b085cb02f902e60d98135066902de53f8014813b4fdc357800e807300e4074409381b6011443a408781b63d4a041c6a303e900d60d08197037208d40a2401d8aca08040ad90ac802312ec0184007803a001c9e58035035a0044017807d86f607ca008c029035a0cdc8e58747016e00443c84007806a02e40518007279600a403e93cb0052028c01a8007012600a407c802f06f6010c041817e80674f2c01a8031014600a400e80870142024c35a803301d25ac408440938756013a043d3cb013a00749e580350052028c00381ad06f600bc07681f50e423dec043813c803b001c9e58035017200a405181ad271a01f400e91cb0756048a00ec0292796001c05180b9006a007403ed38d018e00c4050817f1a7e042201ac0292796001c01380932d4602ec0bf83710756060407c803500fa05ac8e240bb804e4f2c04e4093804e02e405193cb035a030429793230176030c07881b9067641d4107809301c1030e0519323003a02ee0518007279600a40068bc70175030600380c1004e2f1a060c0a32796001c05c8641154e07340138029035a02ec0a78ed501e2025c0dc40b9a79600a404580b90756031205cc1ad239501363638141009a15ec3c740a98d5205c2041c3c90211001e9e5800706f6020c014817f013b06b419b83ab02a5020e3098029279602941d5801d006b022c07c8695030100760d68ed4800f02749e5802f000e00d41d9841703ca18ec1d586f70a4a184c041801d014a06b40f98027003d007637b801d08465b9a041c029011603e40c0804f004e033c34a817e806b184c01493cb005e001c1dc85f9035a00d40ee80f9010605f43c98769271e18440bf800f07a615440714035a79617e40d683ab07720652003c5f9013a001c06180c103ca0ecc20b83ab07724f2c0178029035a02a41eb81f3006902a61dc8029035a06541fa8027009d001e04e93cb005e17e401480c9077205e40ee887f017200a407c80a3015200347808793000e1da40cd4179a796027406483b90bf206b41d98179075606568e595030285) (ReplayFast.packedGroup 6 0x10e3248c69210a14bc2198e7d08de036201bc04b210900364ca8036800f00340034041801a03d2000c0b1000100fe9cc8000807b1dbc0004039801a01e201bc00d145100d60068d0e806700345b64031801a2dc2017c00d16d500b60068b74805700346004027801a2ffa012c00d1805008e0048a58804300244f2401da43a000200dc00f00e20142004c0010036002400993991861006e00480131dba0aca004c029000248741be800d0012014403c801d00361a9459b401d800202c45d48001016230ec00080b10039006e006800100f21ab435f950101ca029c6198c371f9e074c3248c69033e25b473e4009801a006c03c81d90c520024006800100522ea40f5813d06a63cdc1be8ed5187500260068001001201e40ec86c30002044c4064009803618a4014802100021afc004402180422e9461b86931da9008600b8ba9187600761878353066d006e0148003001a01e40ec801d0f0a006a00ec629003a0004004c00d06fa1a4c004401d801a000403c81d90119006e0068079186e2cdc09f8e8301122aaa00cc03f27710056008804a80271ae400040118d860002006d3cb0001002601481eb08aa04f479b400780f601e2002c6ad0001000e35f80018016028c00480050e5a00a400380010036000c0c0400780520024002872d0146001c001804f03020034074801b0406421400a801102fe0dec01386af01dd004600480050e5a03a40518003030205f400d80f90406421400a83c9125217e4357804327e20092006c0a3005200240c080050e5a013c07c800700ee017c0bf4009800e0024009800d076604a2004c29500060024009810728220312004c013002204b408380c5001204ac0ea8f4c8013004c0838011025a0384002801902860cc402082950d76044c06d86a301864e3c016800880330cc40098041002204b400282950eea1aec04981131681004e1888053066d0026002872d002a07d4634821c800b00a40fe8029000e0ecc0088003000a06040be808b02c2076c04f80bb14a600248b04005800e0ecc001807d000900460198006800b00140178006800b001c1d581b5024a001403940098bf2049a003c029001a05b2000c00907660002002d449031500060148007002e001407f81b300022be490f40018052002c0be80010bf2026c8a981750115001600080110026001401880190aee09d400a9469013601a200cc0050062001c00980110002002c3148009002e1e2c0db816303e2082c01581db013e026c03340058002002c0088311000a504c0b140058002001c0058311008a04c4b3a8215000a03a2009c017001608148e58000802300040058f2f00fd0026005800900220004188802900421aec07480a30171002600480450146058a004c001000e004400c80090a6a008400e80130061007627584bb087e237c00e401380de004c074401980020064008c0290022080c07486bb0041004600080070c5200a40c18017010206cc00488590966008c27580310146028400880388047001c31480290366026c024857101f9008601480070c52002401081b302fa032c04380fb0ae2026c08088588043000400386290f16002400b8201004200c4011802b006a028c049403580f2178403f402b810e036c07d950f10e6167c4ca885909e2165c0d480df0bf204cc25984b70c1215c442680d10f9205aca158098804706ec06d802507e6088a010c001062200840118336804b03a40ff89ee8043001c004800100de001c00b800903fe21643e386c4801300a4000801701fe002400cc77501d6026c0b591c107721e8a004c007002e002c0648072800f005c00381c70292052a003c00700620024063802101d2006401481b3004a0002010c001005200840d98025a396002c01140218062088c06384bb11bd00260038031002e00249c9800b00d9002607486a3002a1b9c35d8008803f002c0284011802e00a401581828013080439840078146000400f8021000e055c004898101d1002600f8021000e002c0ab8197031a025c0048010800f3c7c0008387000d0086014803302c1007e0008387026d00060518003000100463ba80290ca60a2405740018146005c0148125025606040948001003e04b4062822700ba0044586401f800204ac05181290052041400b8125018a047400f86bb01d201044448f59002a0bb408c81c2803f016c83a84ed086605dc25984bb01d200c4922847318f64bd2000c0290302028c0958017018e0494094812d018a1d342198b130386007c0b7833b019a0dec1eb8041039a000420b401f8242043c070401d830a005200cc4bb2919004e21f8ebb10b21f1c00a400d8146000a002c339041e1aec01284728007000c006833100160014105822b03d90016005800d00060eac002816302b24fdc360800e800b000c0068005031609240de40058d6a0182001c00d0662002c396800300260eac0029543008a07f410f93f70b960302002c00d0662066400c800d0676004c00183250efa0034198800b041e08540b280e92d2e194c239822512f210cc20a805529660884002401980261cb400683310062066471f80e901060cec59f817280270eac0aa80130006550c0ab800b02c61df412c401380160034105816303960cc40a8801901e60cdc19d93f70866011c3a58313062a083c23980e9009610dc3578013002a))) (q (ReplayFast.packedGroup 4 0x44003800b0026024401f801500120004a7a8c5a8013002c0098040800f002c01b800900a2044c0038638801f0044007800b0006008c010800b0022006c004c00b00020022010c00b00720074009803f0086391c61840158016004400a8005004a004c0078b9f00424212012c00b002a0044007818e802b0014009803f004a00540168b3d00a6391c5e2402d805a0086005801100960082016c00b13de0082012c00b0022004c016816100022f345d4800f00960092016c00b002218a410c80130082002c01080110129009600589ef1751005600a8161000200b40018031000a00cc634822d279100560058013005e00e400a800b0072172c00989ef005d0066008803f00321bbc0018013017a315c01d804b09ea009455a403b801630da00cc029003200ec377800300610066008803b0dea00a446786ef0006002c5d2800f00aa058400c80d725cd01560058ba500a63aec0258b951ea6040a029c01300062f2201dc6f90dde1bec02b80550786014c032803a80ab016402a801100b7012c00793b680b3002c01c405794ee015600980e50dde000c01a403bab620ff41fd81a50075014e18783c30ece0d5a00ec26f0039013e135801c809b099c00e404984b60072012c025075e2fbc8df8a08808f0ebc557400980122972022c04b276d) (q (ReplayFast.packedGroup 3 0xc0048007002a00fc072800e8003000c00c80070002005c00f800d0226002c9734019807e0054001801929ea314a00cc05b0029002e005801a801f002c619400d80163702004c00b1b89001e002800b0072000c00a803f29ea00aa001c00b002600fc00a8011000600740278049009a003c003800918ae30dc097804b09ea04f47b48f491c8a039c7ab40098016001c0078003002200f40098015001200e401a804b001900260048019008a002c0114019801636e4709800104b237da004c01928a9001e003801d008600540038019002600244aa803f2ad251540238bea8013002c009803f007253d40134007801e) (ReplayFast.packedGroup 0 0x110052004c00280190002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39137 : (runProg 6 (evenMask 217) (s39137,get4 s39137 0) p39137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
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
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h64 h78 h84 h94 h107 h108 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R (R Z7358 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4958 u78 78),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5438,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2423 u43 43),Z5849,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4084 u78 78),Z7659,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R Z5048 u78 78),Z1049,Z1049⟩,⟨(R u107 Z1805 107),Z5519,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2637 u52 52) u179 179),(R Z6835 u108 108),(R (R Z2637 u52 52) u179 179),(R (R Z2637 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z369 71),Z4384,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1222,Z5285,Z1222,Z1222⟩,⟨(R (R Z1975 u110 110) u118 118),Z5631,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2850,(R Z7000 u28 28),Z2850,Z2850⟩⟩,⟨⟨Z641,Z4628,Z641,Z641⟩,⟨(R u84 Z1435 84),Z5358,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2117 121),Z5725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7140,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3611,(R Z7446 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z892 84),(R Z4983 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1689 65),Z5458,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,Z5871,Z2443,Z2443⟩⟩,⟨⟨Z286,Z4212,(R (R Z7744 u28 28) u108 108),Z286⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5205,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1847 116),Z5543,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2695 116),Z6864,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z440,Z4430,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5303,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2013 71),Z5655,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2872,Z7055,Z2872,Z2872⟩⟩,⟨⟨Z705,Z4670,Z705,Z705⟩,⟨Z1484,Z5377,Z1484,Z1484⟩,⟨Z2171,Z5763,Z2171,Z2171⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7184 u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,(R Z7508 u108 108),(R u1 Z42 1)⟩,⟨Z943,(R Z5001 u78 78),Z943,Z943⟩,⟨Z1731,Z5483,Z1731,Z1731⟩,⟨(R (R Z2504 u110 110) u128 128),Z6742,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4266,(R Z7772 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5233,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1893,Z5576,Z1893,Z1893⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6893,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R Z491 u78 78),Z4475,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u94 Z1319 94),Z5323,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2054,Z5681,Z2054,Z2054⟩,⟨(R (R Z2928 u118 118) u128 128),Z7083,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4730,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1557,Z5401,Z1557,Z1557⟩,⟨(R (R u107 Z2239 107) u108 108),Z5780,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3353,(R Z7261 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R (R Z7593 u28 28) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5030 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1758,Z5501,Z1758,Z1758⟩,⟨(R u121 Z2551 121),(R Z6775 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4320,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),Z5254,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1924,Z5597,Z1924,Z1924⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6928 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z557 12),Z4535,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1375,Z5340,Z1375,Z1375⟩,⟨Z2075,Z5697,Z2075,Z2075⟩,⟨(R u57 Z3019 57),(R Z7114 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z782,(R Z4940 u78 78),Z782,Z782⟩,⟨Z1592,Z5418,Z1592,Z1592⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5826,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3425,(R Z7310 u28 28),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3505,Z7383,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R Z4963 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5443,Z1637,Z1637⟩,⟨(R Z2427 u43 43),Z5855,(R Z2427 u43 43),(R Z2427 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4103 u78 78),(R (R Z7693 u28 28) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1067,(R Z5052 u78 78),Z1067,Z1067⟩,⟨Z1819,Z5524,Z1819,Z1819⟩,⟨(R u116 Z2645 116),(R Z6843 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4403,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1228,Z5289,Z1228,Z1228⟩,⟨(R u7 Z1984 7),Z5637,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2854,Z7037,Z2854,Z2854⟩⟩,⟨⟨(R Z649 u78 78),Z4638,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1461,Z5362,Z1461,Z1461⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5736,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z7148 u108 108),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7457 u108 108),(R u65 Z30 65)⟩,⟨(R u84 Z902 84),(R Z4988 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1698 65),Z5462,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z6716,Z2454,Z2454⟩⟩,⟨⟨(R Z297 u78 78),Z4228,(R Z7751 u28 28),(R Z297 u78 78)⟩,⟨(R u94 Z1104 94),Z5210,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u116 Z1856 116),Z5548,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6874 u108 108),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z450,Z4451,Z450,Z450⟩,⟨(R u121 Z1277 121),Z5309,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2021 71),Z5659,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2876,Z7059,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z714 7),Z4691,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),Z5381,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5768,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3317,Z7201,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7531,(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R Z5008 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1740,Z5489,Z1740,Z1740⟩,⟨(R u57 Z2509 57),Z6748,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4284,Z7781,(R u71 Z325 71)⟩,⟨(R u7 Z1146 7),Z5237,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1899,Z5582,Z1899,Z1899⟩,⟨Z2735,(R Z6897 u108 108),Z2735,Z2735⟩⟩,⟨⟨(R Z519 u43 43),Z4486,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1328,Z5327,Z1328,Z1328⟩,⟨Z2059,Z5685,Z2059,Z2059⟩,⟨(R u57 Z2945 57),(R Z7091 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4925 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1566,Z5405,Z1566,Z1566⟩,⟨Z2254,Z5785,Z2254,Z2254⟩,⟨Z3373,(R Z7283 u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3955,(R Z7601 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5035 u78 78),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1762,Z5505,Z1762,Z1762⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z6789 u108 108),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z341 7),Z4340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1191,Z5260,Z1191,Z1191⟩,⟨Z1937,Z5609,Z1937,Z1937⟩,⟨Z2827,(R Z6942 u108 108),Z2827,Z2827⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z4560,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1386,Z5345,Z1386,Z1386⟩,⟨Z2079,Z5701,Z2079,Z2079⟩,⟨(R u57 Z3031 57),(R Z7124 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4945 u78 78),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1598,Z5424,Z1598,Z1598⟩,⟨Z2332,Z5831,Z2332,Z2332⟩,⟨Z3443,(R Z7322 u28 28),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3521,(R Z7407 u108 108),(R u1 Z17 1)⟩,⟨Z871,(R Z4967 u78 78),Z871,Z871⟩,⟨(R u94 Z1644 94),Z5448,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u107 Z2432 107),Z5860,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z261,(R Z4114 u78 78),(R Z7733 u28 28),Z261⟩,⟨Z1074,Z5195,Z1074,Z1074⟩,⟨Z1825,Z5528,Z1825,Z1825⟩,⟨Z2651,Z6848,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z421 65),Z4413,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),Z5293,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2860,Z7041,Z2860,Z2860⟩⟩,⟨⟨Z654,Z4651,Z654,Z654⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5368,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2138,Z5741,Z2138,Z2138⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7159 u108 108),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7470 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z906 84),(R Z4992 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1704 65),Z5467,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2472,Z6733,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z308 7),Z4245,(R (R Z7759 u28 28) u108 108),(R u7 Z308 7)⟩,⟨(R u94 Z1110 94),Z5217,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z1866 u108 108),Z5563,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u116 Z2703 116),Z6885,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z459,Z4466,Z459,Z459⟩,⟨Z1288,Z5314,Z1288,Z1288⟩,⟨Z2041,Z5665,Z2041,Z2041⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7069,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z722 7),Z4704,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5393,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u107 Z2230 107),Z5772,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3322,Z7232,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3754,Z7570,(R u65 Z66 65)⟩,⟨(R u84 Z998 84),(R Z5014 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1749,Z5493,Z1749,Z1749⟩,⟨(R u121 Z2535 121),Z6753,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4303,Z7798,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z5245,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1905,Z5587,Z1905,Z1905⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6913 u108 108),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 Z538 107),Z4494,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1352,Z5332,Z1352,Z1352⟩,⟨Z2067,Z5689,Z2067,Z2067⟩,⟨(R u121 Z2955 121),Z7098,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z768,(R Z4931 u78 78),Z768,Z768⟩,⟨Z1583,Z5410,Z1583,Z1583⟩,⟨(R u12 Z2258 12),Z5818,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3380,Z7294,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,(R Z4060 u78 78),(R Z7633 u28 28),Z141⟩,⟨(R u84 Z1017 84),(R Z5039 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1787 u43 43),Z5510,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u116 Z2590 116),Z6800,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4354,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),Z5267,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5614,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2831,Z6976,Z2831,Z2831⟩⟩,⟨⟨Z605,Z4568,Z605,Z605⟩,⟨Z1391,Z5349,Z1391,Z1391⟩,⟨Z2083,Z5705,Z2083,Z2083⟩,⟨(R u121 Z3048 121),(R Z7130 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z4949 u78 78),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1603,Z5429,Z1603,Z1603⟩,⟨(R (R Z2344 u110 110) u125 125),Z5837,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3449,Z7336,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7430 u108 108),(R u65 Z21 65)⟩,⟨Z884,(R Z4977 u78 78),Z884,Z884⟩,⟨Z1659,Z5452,Z1659,Z1659⟩,⟨Z2437,Z5865,Z2437,Z2437⟩⟩,⟨⟨Z268,Z4192,(R Z7740 u28 28),Z268⟩,⟨Z1079,Z5201,Z1079,Z1079⟩,⟨Z1833,Z5532,Z1833,Z1833⟩,⟨Z2659,Z6856,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z428 65),Z4418,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1253 57),Z5298,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1997 7),Z5648,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2865,Z7047,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4656,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1476 94),Z5372,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5748,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3255,Z7173,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3665,(R Z7485 u108 108),(R u1 Z38 1)⟩,⟨Z917,(R Z4997 u78 78),Z917,Z917⟩,⟨Z1723,Z5471,Z1723,Z1723⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6738 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z314 7),Z4252,(R (R Z7765 u28 28) u108 108),(R u7 Z314 7)⟩,⟨Z1129,Z5221,Z1129,Z1129⟩,⟨Z1876,Z5567,Z1876,Z1876⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6889,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4471,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5319,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2047,Z5669,Z2047,Z2047⟩,⟨(R u116 Z2910 116),Z7073,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z736 71),Z4719,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z5397,Z1553,Z1553⟩,⟨(R u107 Z2235 107),Z5776,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3327,(R Z7248 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R Z7589 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R Z5018 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1753,Z5497,Z1753,Z1753⟩,⟨(R u121 Z2544 121),(R Z6760 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4308,(R Z7823 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1169 71),Z5250,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1920,Z5592,Z1920,Z1920⟩,⟨Z2764,Z6920,Z2764,Z2764⟩⟩,⟨⟨(R u12 Z550 12),Z4504,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5336,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2071,Z5693,Z2071,Z2071⟩,⟨(R u121 Z2962 121),Z7106,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z774,(R Z4936 u78 78),Z774,Z774⟩,⟨Z1588,Z5414,Z1588,Z1588⟩,⟨(R u12 Z2262 12),Z5822,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4071 u78 78),(R Z7651 u28 28),(R u84 Z186 84)⟩,⟨Z1041,(R Z5043 u78 78),Z1041,Z1041⟩,⟨(R u107 Z1793 107),Z5515,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2613,(R Z6814 u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z365 71),Z4362,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1215 84),Z5272,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1963,Z5626,Z1963,Z1963⟩,⟨Z2842,(R Z6993 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z618,Z4582,Z618,Z618⟩,⟨Z1424,Z5353,Z1424,Z1424⟩,⟨(R u57 Z2100 57),Z5712,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7134 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4953 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5433,Z1614,Z1614⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3473,(R Z7349 u108 108),Z3473,Z3473⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R Z7366 u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4960 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u94 Z1633 94),Z5440,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R Z2424 u43 43),Z5850,(R Z2424 u43 43),(R Z2424 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4090 u78 78),Z7660,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R Z5049 u78 78),Z1056,Z1056⟩,⟨(R u107 Z1808 107),Z5520,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u116 Z2642 116),(R Z6839 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z370 71),Z4392,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1225 84),Z5286,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5632,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2851,Z7001,Z2851,Z2851⟩⟩,⟨⟨Z644,Z4631,Z644,Z644⟩,⟨(R u84 Z1438 84),Z5359,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2119 121),Z5730,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7141 u108 108),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R Z7448 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4984 u78 78),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1692 65),Z5459,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2444 107),Z5872,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨Z289,Z4216,(R Z7747 u28 28),Z289⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5206,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1848,Z5544,Z1848,Z1848⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6865 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u12 Z441 12),Z4431,(R u12 Z441 12),(R u12 Z441 12)⟩,⟨(R u121 Z1271 121),Z5305,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2016 71),Z5656,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2873,Z7056,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z707 7),Z4675,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1485,Z5378,Z1485,Z1485⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5765,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7190,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R Z7518 u108 108),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),(R Z5002 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1732,Z5485,Z1732,Z1732⟩,⟨(R (R Z2505 u108 108) u128 128),Z6743,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4272,Z7775,(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5234,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1894,Z5578,Z1894,Z1894⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6894,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4476,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u94 Z1320 94),Z5324,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2055,Z5682,Z2055,Z2055⟩,⟨(R u57 Z2939 57),Z7084,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z746 71),Z4732,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1560,Z5402,Z1560,Z1560⟩,⟨(R (R u107 Z2240 107) u108 108),Z5781,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3355,Z7265,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5031 u78 78),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1759,Z5502,Z1759,Z1759⟩,⟨Z2556,(R Z6783 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z338 7),Z4322,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨Z1925,Z5602,Z1925,Z1925⟩,⟨(R Z2771 u125 125),Z6934,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u12 Z559 12),Z4542,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1377,Z5341,Z1377,Z1377⟩,⟨Z2076,Z5698,Z2076,Z2076⟩,⟨(R u57 Z3020 57),(R Z7118 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z794,(R Z4941 u78 78),Z794,Z794⟩,⟨Z1594,Z5419,Z1594,Z1594⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5827,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3427,Z7314,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3506,(R Z7384 u108 108),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4964 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,Z5444,Z1638,Z1638⟩,⟨(R u107 Z2428 107),Z5856,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4108 u78 78),(R Z7696 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1070,(R Z5054 u78 78),Z1070,Z1070⟩,⟨Z1820,Z5525,Z1820,Z1820⟩,⟨(R u116 Z2646 116),(R (R Z6844 u28 28) u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u1 Z398 1),Z4408,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,Z5290,Z1232,Z1232⟩,⟨(R u7 Z1986 7),Z5638,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,Z7038,Z2855,Z2855⟩⟩,⟨⟨(R Z650 u78 78),Z4640,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1464,Z5363,Z1464,Z1464⟩,⟨(R u121 Z2126 121),Z5738,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z7151,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7461,(R u65 Z31 65)⟩,⟨(R u84 Z903 84),(R Z4989 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1700 65),Z5463,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2459,(R Z6727 u108 108),Z2459,Z2459⟩⟩,⟨⟨(R Z298 u78 78),Z4235,(R Z7753 u28 28),(R Z298 u78 78)⟩,⟨Z1105,Z5212,Z1105,Z1105⟩,⟨Z1857,Z5549,Z1857,Z1857⟩,⟨(R u116 Z2700 116),(R Z6878 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u12 Z452 12),Z4458,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u121 Z1279 121),Z5310,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2022 71),Z5660,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2877,(R Z7064 u108 108),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z716 7),Z4699,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5390,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5769,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3318,(R Z7211 u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,(R Z7535 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),(R Z5010 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1743,Z5490,Z1743,Z1743⟩,⟨(R u57 Z2512 57),Z6749,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4295,(R Z7787 u108 108),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z5239,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1900,Z5583,Z1900,Z1900⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6898,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z531,Z4488,Z531,Z531⟩,⟨(R u94 Z1331 94),Z5328,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2061,Z5686,Z2061,Z2061⟩,⟨(R u57 Z2946 57),Z7095,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z754,(R Z4926 u78 78),Z754,Z754⟩,⟨Z1574,Z5406,Z1574,Z1574⟩,⟨(R u12 Z2255 12),Z5786,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3375,(R Z7287 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4055 u78 78),Z7611,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5036 u78 78),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1763,Z5506,Z1763,Z1763⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6792,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z342 7),Z4344,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1196,Z5263,Z1196,Z1196⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5610,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2828,(R Z6955 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z599,Z4561,Z599,Z599⟩,⟨Z1388,Z5346,Z1388,Z1388⟩,⟨Z2080,Z5702,Z2080,Z2080⟩,⟨(R u57 Z3033 57),Z7127,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z4946 u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1600,Z5425,Z1600,Z1600⟩,⟨Z2334,Z5832,Z2334,Z2334⟩,⟨Z3445,Z7326,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,(R Z7413 u28 28),(R u1 Z18 1)⟩,⟨Z873,(R Z4969 u78 78),Z873,Z873⟩,⟨(R u94 Z1646 94),Z5449,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u107 Z2433 107),Z5861,(R u107 Z2433 107),(R u107 Z2433 107)⟩⟩,⟨⟨Z264,(R Z4115 u78 78),(R Z7734 u28 28),Z264⟩,⟨Z1075,Z5196,Z1075,Z1075⟩,⟨Z1827,Z5529,Z1827,Z1827⟩,⟨Z2655,Z6849,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z422 65),Z4415,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),Z5294,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1993 7),Z5642,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,(R Z7043 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z657,Z4652,Z657,Z657⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5369,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2140,Z5742,Z2140,Z2140⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7163 u108 108),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7474,Z35⟩,⟨Z909,(R Z4994 u78 78),Z909,Z909⟩,⟨Z1712,Z5468,Z1712,Z1712⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6734,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R Z7760 u28 28),(R u7 Z309 7)⟩,⟨(R u94 Z1116 94),Z5218,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z1871,Z5564,Z1871,Z1871⟩,⟨(R u116 Z2704 116),Z6886,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z460,Z4467,Z460,Z460⟩,⟨Z1296,Z5315,Z1296,Z1296⟩,⟨Z2042,Z5666,Z2042,Z2042⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7070,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z723 7),Z4706,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5394,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u107 Z2232 107),Z5773,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3323,(R Z7234 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,Z7572,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5015 u78 78),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1750,Z5494,Z1750,Z1750⟩,⟨(R u121 Z2538 121),(R Z6754 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4305,(R Z7799 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1163 71),Z5246,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1911,Z5588,Z1911,Z1911⟩,⟨Z2757,Z6917,Z2757,Z2757⟩⟩,⟨⟨(R Z540 u76 76),Z4495,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1358,Z5333,Z1358,Z1358⟩,⟨Z2068,Z5690,Z2068,Z2068⟩,⟨(R u121 Z2956 121),Z7099,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z770 12),(R Z4932 u78 78),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1584,Z5411,Z1584,Z1584⟩,⟨Z2259,Z5819,Z2259,Z2259⟩,⟨Z3382,Z7295,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4064 u78 78),(R Z7639 u108 108),(R Z164 u20 20)⟩,⟨Z1023,(R Z5040 u78 78),Z1023,Z1023⟩,⟨Z1788,Z5511,Z1788,Z1788⟩,⟨Z2596,(R Z6802 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z362 71),Z4356,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),Z5269,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1951,Z5615,Z1951,Z1951⟩,⟨Z2832,(R Z6978 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z606,Z4570,Z606,Z606⟩,⟨Z1392,Z5350,Z1392,Z1392⟩,⟨(R u57 Z2089 57),Z5706,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3055 121),(R Z7131 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z811,(R Z4950 u78 78),Z811,Z811⟩,⟨Z1604,Z5430,Z1604,Z1604⟩,⟨(R (R Z2345 u110 110) u125 125),Z5838,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3469,Z7337,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R Z7440 u108 108),(R u65 Z22 65)⟩,⟨(R Z885 u20 20),(R Z4978 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1663 1),Z5453,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u107 Z2438 107),Z5866,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z269,Z4196,(R Z7741 u28 28),Z269⟩,⟨Z1082,Z5202,Z1082,Z1082⟩,⟨Z1836,Z5539,Z1836,Z1836⟩,⟨Z2665,Z6858,Z2665,Z2665⟩⟩,⟨⟨(R u65 Z430 65),Z4420,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),Z5299,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2007 71),Z5650,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2866,(R Z7049 u108 108),Z2866,Z2866⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4665,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1478 94),Z5374,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2160 u58 58) u170 170),Z5750,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3256,Z7176,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3668,(R Z7491 u28 28),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),(R Z4998 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1724,Z5472,Z1724,Z1724⟩,⟨Z2489,Z6739,Z2489,Z2489⟩⟩,⟨⟨(R u7 Z317 7),Z4260,Z7769,(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),Z5223,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1879,Z5570,Z1879,Z1879⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6890,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4472,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5320,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2050,Z5670,Z2050,Z2050⟩,⟨(R u116 Z2911 116),Z7076,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z739 71),Z4722,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1554,Z5398,Z1554,Z1554⟩,⟨(R (R u107 Z2236 107) u108 108),Z5777,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3328,(R Z7252 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,(R Z7590 u28 28),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5019 u78 78),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1755,Z5498,Z1755,Z1755⟩,⟨(R u121 Z2547 121),Z6763,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z334,Z4309,(R Z7827 u108 108),Z334⟩,⟨(R u71 Z1171 71),Z5251,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1921,Z5593,Z1921,Z1921⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6922 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z551 12),Z4506,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1370,Z5337,Z1370,Z1370⟩,⟨Z2072,Z5694,Z2072,Z2072⟩,⟨(R u121 Z2963 121),Z7107,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z775 12),(R Z4937 u78 78),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1589,Z5415,Z1589,Z1589⟩,⟨Z2295,Z5823,Z2295,Z2295⟩,⟨Z3388,(R Z7303 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4074 u78 78),Z7652,(R Z189 u76 76)⟩,⟨Z1044,(R Z5045 u78 78),Z1044,Z1044⟩,⟨(R u107 Z1796 107),Z5516,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2632,Z6817,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z366 71),Z4364,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1217,Z5273,Z1217,Z1217⟩,⟨(R (R Z1971 u110 110) u118 118),Z5627,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2843,(R Z6995 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z620,Z4583,Z620,Z620⟩,⟨(R u84 Z1425 84),Z5355,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2102 57),Z5713,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3059 121),(R Z7136 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4954 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5435,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2403,Z5842,Z2403,Z2403⟩,⟨Z3475,(R Z7353 u28 28),Z3475,Z3475⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,Z7377,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4961 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u94 Z1634 94),Z5441,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2425,Z5852,Z2425,Z2425⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4092 u78 78),Z7666,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1058,(R Z5050 u78 78),Z1058,Z1058⟩,⟨Z1814,Z5521,Z1814,Z1814⟩,⟨(R u116 Z2643 116),(R Z6840 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z386,Z4396,Z386,Z386⟩,⟨(R u84 Z1226 84),Z5287,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z1977,Z5635,Z1977,Z1977⟩,⟨Z2852,(R Z7005 u108 108),Z2852,Z2852⟩⟩,⟨⟨(R Z646 u78 78),Z4632,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1443 u76 76),Z5360,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5732,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7144,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,(R (R Z7449 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z897,(R Z4985 u78 78),Z897,Z897⟩,⟨(R u65 Z1694 65),Z5460,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2446 107),Z6713,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R Z294 u78 78),Z4224,(R Z7749 u28 28),(R Z294 u78 78)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5207,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1850 116),Z5545,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2697 116),Z6868,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z446,Z4432,Z446,Z446⟩,⟨(R u121 Z1274 121),Z5306,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2018 71),Z5657,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,Z7057,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z710 7),Z4683,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z5379,Z1487,Z1487⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5766,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7192 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3692,(R (R Z7527 u28 28) u108 108),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z5006 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1734,Z5486,Z1734,Z1734⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z6744 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4274,Z7777,(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1895,Z5579,Z1895,Z1895⟩,⟨(R u116 Z2713 116),Z6895,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z493,Z4484,Z493,Z493⟩,⟨Z1322,Z5325,Z1322,Z1322⟩,⟨Z2057,Z5683,Z2057,Z2057⟩,⟨(R u57 Z2940 57),(R Z7085 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4921 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1562,Z5403,Z1562,Z1562⟩,⟨(R u107 Z2241 107),Z5782,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3359,(R Z7268 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3914,(R Z7596 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5033 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1760,Z5503,Z1760,Z1760⟩,⟨Z2560,Z6786,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z339 7),Z4328,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5257,Z1182,Z1182⟩,⟨Z1928,Z5604,Z1928,Z1928⟩,⟨Z2825,(R Z6936 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u12 Z561 12),Z4544,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1379,Z5342,Z1379,Z1379⟩,⟨Z2077,Z5699,Z2077,Z2077⟩,⟨(R u57 Z3022 57),Z7119,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z804,(R Z4942 u78 78),Z804,Z804⟩,⟨Z1595,Z5420,Z1595,Z1595⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5829,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3430,(R Z7316 u108 108),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R Z7388 u108 108),(R u1 Z14 1)⟩,⟨Z859,(R Z4965 u78 78),Z859,Z859⟩,⟨Z1640,Z5446,Z1640,Z1640⟩,⟨Z2429,Z5858,Z2429,Z2429⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4111 u78 78),Z7697,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1072,(R Z5056 u78 78),Z1072,Z1072⟩,⟨Z1822,Z5526,Z1822,Z1822⟩,⟨(R u116 Z2647 116),(R Z6845 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4410,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,Z5291,Z1235,Z1235⟩,⟨(R u7 Z1987 7),Z5639,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z7039,Z2856,Z2856⟩⟩,⟨⟨Z651,Z4643,Z651,Z651⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5366,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2128 121),Z5739,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,(R Z7154 u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7464 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z904 84),(R Z4990 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1701 65),Z5465,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2461,Z6731,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z302 7),Z4238,(R Z7754 u28 28),(R u7 Z302 7)⟩,⟨(R u94 Z1107 94),Z5214,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u116 Z1860 116),Z5550,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6880 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u12 Z453 12),Z4462,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u121 Z1280 121),Z5312,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2023 71),Z5661,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,Z7067,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z719 7),Z4702,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5391,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u107 Z2226 107),Z5770,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,Z7545,(R u65 Z64 65)⟩,⟨(R u84 Z952 84),(R Z5011 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1744,Z5491,Z1744,Z1744⟩,⟨(R u57 Z2515 57),Z6750,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4298,Z7790,(R u71 Z327 71)⟩,⟨(R u7 Z1149 7),Z5241,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1902,Z5584,Z1902,Z1902⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6900,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 Z532 107),Z4489,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1338 u122 122),Z5329,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2062,Z5687,Z2062,Z2062⟩,⟨(R u57 Z2947 57),Z7096,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z758,(R Z4927 u78 78),Z758,Z758⟩,⟨Z1579,Z5407,Z1579,Z1579⟩,⟨Z2256,Z5788,Z2256,Z2256⟩,⟨Z3376,(R Z7289 u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4056 u78 78),Z7617,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5037 u78 78),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1764,Z5508,Z1764,Z1764⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6794,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z343 7),Z4350,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1197,Z5264,Z1197,Z1197⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5611,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2829,(R Z6961 u28 28),Z2829,Z2829⟩⟩,⟨⟨Z602,Z4562,Z602,Z602⟩,⟨Z1389,Z5347,Z1389,Z1389⟩,⟨Z2081,Z5703,Z2081,Z2081⟩,⟨(R u121 Z3045 121),(R Z7128 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z808 u78 78),(R Z4947 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1601,Z5426,Z1601,Z1601⟩,⟨Z2336,Z5833,Z2336,Z2336⟩,⟨Z3446,(R Z7333 u28 28),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3524,(R Z7419 u108 108),(R u65 Z19 65)⟩,⟨Z882,(R Z4971 u78 78),Z882,Z882⟩,⟨Z1649,Z5450,Z1649,Z1649⟩,⟨(R u107 Z2434 107),Z5862,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z265,(R Z4116 u78 78),(R Z7736 u28 28),Z265⟩,⟨Z1076,Z5197,Z1076,Z1076⟩,⟨Z1829,Z5530,Z1829,Z1829⟩,⟨Z2656,Z6851,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),Z5296,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1995 7),Z5645,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2863,Z7044,Z2863,Z2863⟩⟩,⟨⟨Z663,Z4654,Z663,Z663⟩,⟨(R u94 Z1474 94),Z5370,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2151,Z5745,Z2151,Z2151⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),(R Z7167 u108 108),(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7475 u108 108),(R u1 Z36 1)⟩,⟨Z910,(R Z4995 u78 78),Z910,Z910⟩,⟨Z1718,Z5469,Z1718,Z1718⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6735,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z310 7),Z4248,(R Z7762 u28 28),(R u7 Z310 7)⟩,⟨(R u94 Z1119 94),Z5219,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z1873,Z5565,Z1873,Z1873⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6887,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z476,Z4468,Z476,Z476⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5316,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2044,Z5667,Z2044,Z2044⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7071,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z725 7),Z4707,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5395,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R u107 Z2233 107),Z5774,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3325,Z7241,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3757,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R Z5016 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1751,Z5495,Z1751,Z1751⟩,⟨(R u121 Z2541 121),Z6757,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4306,(R Z7808 u108 108),(R u71 Z331 71)⟩,⟨(R u71 Z1165 71),Z5247,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1914,Z5590,Z1914,Z1914⟩,⟨Z2758,Z6918,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z547 12),Z4498,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1359,Z5334,Z1359,Z1359⟩,⟨Z2069,Z5691,Z2069,Z2069⟩,⟨(R u121 Z2957 121),Z7101,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z771 12),(R Z4933 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1585,Z5412,Z1585,Z1585⟩,⟨(R u12 Z2260 12),Z5820,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3384,Z7296,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4066 u78 78),(R Z7647 u28 28),(R u84 Z179 84)⟩,⟨Z1032,(R Z5041 u78 78),Z1032,Z1032⟩,⟨(R Z1789 u43 43),Z5513,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2602 116),Z6805,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4358,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),Z5270,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1954,Z5616,Z1954,Z1954⟩,⟨Z2836,(R Z6988 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z609,Z4571,Z609,Z609⟩,⟨Z1393,Z5351,Z1393,Z1393⟩,⟨(R u57 Z2091 57),Z5707,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7132 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4951 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1605,Z5431,Z1605,Z1605⟩,⟨(R (R Z2346 u110 110) u125 125),Z5839,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3470,Z7338,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3609,(R Z7444 u28 28),(R u65 Z23 65)⟩,⟨(R Z887 u20 20),(R Z4979 u78 78),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),Z5454,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u107 Z2439 107),Z5868,(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨Z270,Z4205,(R Z7742 u28 28),Z270⟩,⟨Z1088,Z5203,Z1088,Z1088⟩,⟨(R (R Z1843 u52 52) u164 164),Z5540,(R (R Z1843 u52 52) u164 164),(R (R Z1843 u52 52) u164 164)⟩,⟨(R u116 Z2693 116),(R Z6859 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u65 Z431 65),Z4422,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z5301,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2010 71),Z5652,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2868,Z7052,Z2868,Z2868⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4666,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1479 94),Z5375,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5752,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3257,(R Z7178 u28 28),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3670,Z7500,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),(R Z4999 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1726,Z5481,Z1726,Z1726⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6740,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4263,Z7770,(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1885,Z5571,Z1885,Z1885⟩,⟨(R u116 Z2709 116),(R Z6891 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),Z4473,(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u94 Z1315 94),Z5321,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2052,Z5671,Z2052,Z2052⟩,⟨Z2914,(R Z7078 u108 108),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z740 71),Z4724,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1555,Z5399,Z1555,Z1555⟩,⟨(R (R u107 Z2237 107) u108 108),Z5778,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3351,(R (R Z7253 u28 28) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3825,(R Z7591 u28 28),Z87⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5020 u78 78),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1756,Z5499,Z1756,Z1756⟩,⟨(R u121 Z2548 121),Z6764,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4311,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5252,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1922,Z5595,Z1922,Z1922⟩,⟨(R (R Z2767 u118 118) u125 125),Z6923,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z553 12),Z4508,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1372,Z5338,Z1372,Z1372⟩,⟨Z2073,Z5695,Z2073,Z2073⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7108 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z777 12),(R Z4938 u78 78),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1590,Z5416,Z1590,Z1590⟩,⟨Z2310,Z5824,Z2310,Z2310⟩,⟨Z3390,Z7308,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z194,(R Z4076 u78 78),Z7654,Z194⟩,⟨Z1046,(R Z5046 u78 78),Z1046,Z1046⟩,⟨(R u107 Z1799 107),Z5517,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6818,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z367 71),Z4368,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1219 84),Z5275,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1973 u118 118),Z5629,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2848,(R Z6996 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z621,Z4584,Z621,Z621⟩,⟨(R u84 Z1429 84),Z5356,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5715,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7137,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4955 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5436,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2404,Z5845,Z2404,Z2404⟩,⟨Z3489,(R Z7356 u28 28),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R Z7379 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4962 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u94 Z1635 94),Z5442,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2426 u43 43),Z5854,(R Z2426 u43 43),(R Z2426 u43 43)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4100 u78 78),Z7681,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1062,(R Z5051 u78 78),Z1062,Z1062⟩,⟨Z1818,Z5522,Z1818,Z1818⟩,⟨(R u116 Z2644 116),(R Z6841 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z387,Z4402,Z387,Z387⟩,⟨(R u84 Z1227 84),Z5288,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1981 7),Z5636,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2853,Z7022,Z2853,Z2853⟩⟩,⟨⟨(R Z647 u78 78),Z4636,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1447,Z5361,Z1447,Z1447⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5734,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7146,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7450 u28 28),(R u65 Z29 65)⟩,⟨Z899,(R Z4986 u78 78),Z899,Z899⟩,⟨(R u65 Z1695 65),Z5461,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,Z6715,Z2451,Z2451⟩⟩,⟨⟨(R Z295 u78 78),Z4227,(R (R Z7750 u28 28) u108 108),(R Z295 u78 78)⟩,⟨Z1103,Z5208,Z1103,Z1103⟩,⟨(R u116 Z1854 116),Z5546,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2698 116),Z6873,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z447,Z4450,Z447,Z447⟩,⟨(R u121 Z1276 121),Z5308,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2019 71),Z5658,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2875,(R Z7058 u28 28),Z2875,Z2875⟩⟩,⟨⟨(R u7 Z713 7),Z4688,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,Z5380,Z1490,Z1490⟩,⟨(R (R Z2186 u108 108) u122 122),Z5767,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R Z3263 u125 125),(R Z7198 u108 108),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,(R Z7530 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),(R Z5007 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1735,Z5488,Z1735,Z1735⟩,⟨Z2507,Z6745,Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z4276,(R Z7778 u108 108),(R u71 Z324 71)⟩,⟨(R u7 Z1145 7),Z5236,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1897,Z5580,Z1897,Z1897⟩,⟨Z2719,Z6896,Z2719,Z2719⟩⟩,⟨⟨(R u12 Z499 12),Z4485,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u94 Z1326 94),Z5326,(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2058,Z5684,Z2058,Z2058⟩,⟨(R u57 Z2941 57),Z7087,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4922 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1563,Z5404,Z1563,Z1563⟩,⟨Z2253,Z5784,Z2253,Z2253⟩,⟨Z3372,(R Z7274 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3927,Z7597,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5034 u78 78),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1761,Z5504,Z1761,Z1761⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6788,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z340 7),Z4332,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1184,Z5258,Z1184,Z1184⟩,⟨Z1931,Z5606,Z1931,Z1931⟩,⟨Z2826,Z6937,Z2826,Z2826⟩⟩,⟨⟨(R u12 Z564 12),Z4548,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1384,Z5344,Z1384,Z1384⟩,⟨Z2078,Z5700,Z2078,Z2078⟩,⟨(R u57 Z3029 57),Z7120,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z4944 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1597,Z5421,Z1597,Z1597⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z5830,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3441,Z7320,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3519,(R Z7394 u108 108),(R u1 Z15 1)⟩,⟨Z864,(R Z4966 u78 78),Z864,Z864⟩,⟨(R u94 Z1643 94),Z5447,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2430,Z5859,Z2430,Z2430⟩⟩,⟨⟨Z247,(R Z4113 u78 78),(R Z7701 u108 108),Z247⟩,⟨Z1073,Z5193,Z1073,Z1073⟩,⟨Z1823,Z5527,Z1823,Z1823⟩,⟨(R u116 Z2649 116),(R Z6847 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z418 65),Z4412,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1990 7),Z5640,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2859,Z7040,Z2859,Z2859⟩⟩,⟨⟨Z653,Z4644,Z653,Z653⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5367,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2136,Z5740,Z2136,Z2136⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),Z7158,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7469,(R u65 Z33 65)⟩,⟨(R u84 Z905 84),(R Z4991 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1703 65),Z5466,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2463,Z6732,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z304 7),Z4239,(R Z7758 u28 28),(R u7 Z304 7)⟩,⟨Z1108,Z5216,Z1108,Z1108⟩,⟨(R u116 Z1863 116),Z5559,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6884,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u12 Z456 12),Z4464,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1282,Z5313,Z1282,Z1282⟩,⟨Z2030,Z5664,Z2030,Z2030⟩,⟨Z2888,Z7068,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z720 7),Z4703,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5392,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u107 Z2228 107),Z5771,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3321,(R Z7223 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3753,(R Z7568 u28 28),(R u65 Z65 65)⟩,⟨Z969,(R Z5013 u78 78),Z969,Z969⟩,⟨Z1746,Z5492,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6751,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4300,(R Z7793 u108 108),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z5243,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1903,Z5586,Z1903,Z1903⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6901,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u107 Z535 107),Z4491,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1341,Z5330,Z1341,Z1341⟩,⟨Z2064,Z5688,Z2064,Z2064⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7097 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u12 Z759 12),(R Z4929 u78 78),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1580,Z5408,Z1580,Z1580⟩,⟨(R u12 Z2257 12),Z5817,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3378,Z7293,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4058 u78 78),Z7622,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5038 u78 78),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1765,Z5509,Z1765,Z1765⟩,⟨(R u116 Z2589 116),Z6799,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4352,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1202,Z5266,Z1202,Z1202⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5612,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2830,(R Z6972 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z603,Z4563,Z603,Z603⟩,⟨Z1390,Z5348,Z1390,Z1390⟩,⟨Z2082,Z5704,Z2082,Z2082⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7129 u28 28),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z809 u76 76),(R Z4948 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1602,Z5428,Z1602,Z1602⟩,⟨(R (R Z2342 u110 110) u125 125),Z5835,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3447,Z7335,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R Z7424 u28 28),(R u65 Z20 65)⟩,⟨Z883,(R Z4972 u78 78),Z883,Z883⟩,⟨(R Z1657 u128 128),Z5451,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2435,Z5864,Z2435,Z2435⟩⟩,⟨⟨Z267,Z4191,(R (R Z7737 u28 28) u108 108),Z267⟩,⟨Z1077,Z5198,Z1077,Z1077⟩,⟨Z1831,Z5531,Z1831,Z1831⟩,⟨Z2658,(R Z6852 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z4417,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),Z5297,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1996 7),Z5646,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2864,Z7046,Z2864,Z2864⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4655,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u94 Z1475 94),Z5371,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5746,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3254,(R Z7169 u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3663,(R Z7479 u108 108),(R u1 Z37 1)⟩,⟨Z915,(R Z4996 u78 78),Z915,Z915⟩,⟨Z1720,Z5470,Z1720,Z1720⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z6737,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z312 7),Z4251,(R (R Z7763 u28 28) u108 108),(R u7 Z312 7)⟩,⟨(R Z1125 u118 118),Z5220,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1874,Z5566,Z1874,Z1874⟩,⟨(R u116 Z2706 116),Z6888,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z486,Z4469,Z486,Z486⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5317,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2046,Z5668,Z2046,Z2046⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7072 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z733 71),Z4716,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u94 (R Z1547 u78 78) 94),Z5396,(R u94 (R Z1547 u78 78) 94),(R u94 (R Z1547 u78 78) 94)⟩,⟨(R u107 Z2234 107),Z5775,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3326,(R Z7244 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R Z7588 u28 28),(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5017 u78 78),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1752,Z5496,Z1752,Z1752⟩,⟨(R u121 Z2542 121),Z6759,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4307,(R Z7814 u108 108),(R u71 Z332 71)⟩,⟨(R u71 Z1167 71),Z5248,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1919,Z5591,Z1919,Z1919⟩,⟨Z2761,Z6919,Z2761,Z2761⟩⟩,⟨⟨(R u12 Z548 12),Z4500,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5335,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2070,Z5692,Z2070,Z2070⟩,⟨(R u121 Z2961 121),(R Z7103 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z773,(R Z4935 u78 78),Z773,Z773⟩,⟨Z1586,Z5413,Z1586,Z1586⟩,⟨(R u12 Z2261 12),Z5821,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4068 u78 78),(R (R Z7648 u28 28) u108 108),(R u84 Z183 84)⟩,⟨Z1038,(R Z5042 u78 78),Z1038,Z1038⟩,⟨(R Z1791 u43 43),Z5514,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6808 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z364 71),Z4360,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1213 84),Z5271,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1957,Z5625,Z1957,Z1957⟩,⟨Z2839,(R Z6992 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z615,Z4580,Z615,Z615⟩,⟨(R u84 Z1422 84),Z5352,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2093 57),Z5710,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3057 121),(R (R Z7133 u28 28) u108 108),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4952 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5432,Z1606,Z1606⟩,⟨(R Z2347 u125 125),Z5840,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3472,(R Z7339 u108 108),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R Z7445 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z891 84),(R Z4981 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1672 1),Z5457,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2440 107),Z5869,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z271,Z4208,(R Z7743 u28 28),Z271⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5204,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1845,Z5541,Z1845,Z1845⟩,⟨(R u116 Z2694 116),Z6862,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z436,Z4424,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5302,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2012 71),Z5653,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2869,Z7054,Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4668,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1481 94),Z5376,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5761,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7182,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,(R Z7502 u28 28),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z5000 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6741,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4265,Z7771,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5228,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1888,Z5575,Z1888,Z1888⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6892,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R Z490 u76 76),Z4474,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1317,Z5322,Z1317,Z1317⟩,⟨Z2053,Z5680,Z2053,Z2053⟩,⟨(R u116 Z2923 116),Z7081,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z742 71),Z4727,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1556,Z5400,Z1556,Z1556⟩,⟨(R (R u107 Z2238 107) u108 108),Z5779,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3352,(R Z7254 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3854,(R Z7592 u28 28),Z88⟩,⟨(R u84 Z1007 84),(R Z5029 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1757,Z5500,Z1757,Z1757⟩,⟨(R u121 Z2550 121),(R Z6769 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4316,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),Z5253,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1923,Z5596,Z1923,Z1923⟩,⟨(R (R Z2769 u118 118) u125 125),Z6926,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u12 Z555 12),Z4510,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1373,Z5339,Z1373,Z1373⟩,⟨Z2074,Z5696,Z2074,Z2074⟩,⟨Z3018,Z7110,Z3018,Z3018⟩⟩,⟨⟨Z778,(R Z4939 u78 78),Z778,Z778⟩,⟨Z1591,Z5417,Z1591,Z1591⟩,⟨Z2313,Z5825,Z2313,Z2313⟩,⟨Z3422,Z7309,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4082 u78 78),Z7655,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R Z5047 u78 78),Z1047,Z1047⟩,⟨(R u107 Z1802 107),Z5518,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z6819 u28 28),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u71 Z368 71),Z4376,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1221 84),Z5276,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1974 u110 110) u118 118),Z5630,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2849,(R (R Z6997 u28 28) u108 108),Z2849,Z2849⟩⟩,⟨⟨Z625,Z4624,Z625,Z625⟩,⟨(R u84 Z1431 84),Z5357,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2115 121),Z5716,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3071,Z7138,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z845 65),(R Z4956 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5437,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2405,Z5848,Z2405,Z2405⟩,⟨Z3491,(R Z7357 u28 28),Z3491,Z3491⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39137 ok39137)
