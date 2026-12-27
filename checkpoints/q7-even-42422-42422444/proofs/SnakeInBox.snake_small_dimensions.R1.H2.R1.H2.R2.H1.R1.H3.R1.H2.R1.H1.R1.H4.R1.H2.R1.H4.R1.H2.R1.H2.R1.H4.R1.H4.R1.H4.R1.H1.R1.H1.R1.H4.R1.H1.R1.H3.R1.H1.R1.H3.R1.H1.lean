import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s43783 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244315) (lf 57349) (lf 57349)) (node (lf 14966579355) (lf 1008918476045942860) (lf 14966579355) (lf 14966579355)) (node (lf 1144019871287656606) (lf 17046683706) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 123709958095008) (lf 1130525563267301412) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1188959098322862084) (lf 3178841) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 8265060162915189489688) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979607107) (lf 13691076684) (lf 58829979607107) (lf 58829979607107)) (node (lf 66528037642341) (lf 1130534361910591562) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 130303739076749) (lf 8855464070661142249516) (lf 130303739076749) (lf 130303739076749)) (node (lf 6107603027) (lf 8486511200076538052698) (lf 6107603027) (lf 6107603027)) (node (lf 1657386792259289136) (lf 91269800181786) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 48929945346069) (lf 112159514787898) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 1116992771199549494) (lf 1482805) (lf 1482805)) (node (lf 136904298930329) (lf 1130534357749841932) (lf 136904298930329) (lf 136904298930329)) (node (lf 2007277) (lf 15570108496) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1138821) (lf 3162411) (lf 1138821) (lf 1138821)) (node (lf 15100813471) (lf 1144034161180262490) (lf 15100813471) (lf 15100813471)) (node (lf 4765294659) (lf 1080987063388209210) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 1130500274902138922) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 8855247897879028072492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 131956025983066) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630363545429098538) (lf 91268592222216) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 11543830572) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 8855256909476329340980) (lf 7449600047) (lf 7449600047)) (node (lf 1531272257522516036) (lf 9372026976508780085344) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056437) (lf 882793493264105504) (lf 2056437) (lf 2056437))) (node (node (lf 119307817394325) (lf 136348770959418) (lf 119307817394325) (lf 119307817394325)) (node (lf 100617327796375) (lf 123157516910646) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 1130493676490096662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9408965512754617893054) (lf 8781695123058330501190) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 774702702684110872) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 119859653066816) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 1130522265537675312) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253963) (lf 3441003) (lf 253963) (lf 253963)) (node (lf 127555161325704) (lf 94565114003500) (lf 127555161325704) (lf 127555161325704)) (node (lf 1062962225558880396) (lf 136354877866086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856897071) (lf 104463000387596) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 117108257235091) (lf 918833289358835764) (lf 117108257235091) (lf 117108257235091)) (node (lf 62125695672337) (lf 8855301945472603127860) (lf 62125695672337) (lf 62125695672337)) (node (lf 14967054535) (lf 1130484879457419272) (lf 14967054535) (lf 14967054535)) (node (lf 2007253) (lf 122056931524646) (lf 2007253) (lf 2007253))) (node (node (lf 14698143899) (lf 105560230330375) (lf 14698143899) (lf 14698143899)) (node (lf 11584834533905444192282) (lf 1008906379203444790) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825498701855) (lf 1130496975293464602) (lf 69825498701855) (lf 69825498701855)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 1008889885857628184) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 954875284410613892) (lf 8486484164185122619456) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 1130522266477199422) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1695879) (lf 3473779) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 116559775957036) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1035940071595622476) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735727) (lf 130851816718356) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 30238650343447) (lf 864791188308672523) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 8855464075059188760628) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568218308758) (lf 1130531058946473992) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023655) (lf 108864402407486) (lf 2023655) (lf 2023655))) (node (node (lf 2214846491) (lf 15301640203) (lf 2214846491) (lf 2214846491)) (node (lf 69823216705567) (lf 1008911876090232890) (lf 69823216705567) (lf 69823216705567)) (node (lf 14967070879) (lf 16845635616) (lf 14967070879) (lf 14967070879)) (lf 3293455)))) (node (node (node (node (lf 548869) (lf 3211553) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 1117004867103031372) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 1080976068271767610) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1130500274633703462) (lf 6913040483) (lf 6913040483))) (node (node (lf 10268778629) (lf 3359067) (lf 10268778629) (lf 10268778629)) (node (lf 56628540203047) (lf 9371954879332323426328) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 119860995244116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257893) (lf 138004682096720) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456905) (lf 83566776221707) (lf 11879456905) (lf 11879456905)) (node (lf 1062944631225090188) (lf 1080958476085968940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 1026940568922259546) (lf 1745107) (lf 1745107)) (node (lf 132507124990184) (lf 10335420442) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 18143619751945) (lf 119856096297018) (lf 18143619751945) (lf 18143619751945)) (node (lf 134152566751396) (lf 7822284278442500816950) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909840411) (lf 1130494775867523092) (lf 52232909840411) (lf 52232909840411)) (node (lf 69826438225983) (lf 127558247841886) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1138823) (lf 3211569) (lf 1138823) (lf 1138823)) (node (lf 12953329817) (lf 1144037459110920203) (lf 12953329817) (lf 12953329817)) (node (lf 13356277955) (lf 1080989262411497530) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 1130512369530224682) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 9887797121270329483274) (lf 3391845) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11879637129) (lf 100067101294636) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920104516) (lf 126458870415456) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175177933) (lf 118756383326216) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161207443) (lf 94565113888779) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 1008905279020417076) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 1144039658134257764) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 7969714099905612644488) (lf 12885426183) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 855784546461073558) (lf 131953610063926) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853205) (lf 16845553686) (lf 14832853205) (lf 14832853205)) (node (lf 3219847) (lf 8781695132953935151192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3227973) (lf 1409392645) (lf 1409392645)) (node (lf 15235063971) (lf 8264916047727113371672) (lf 15235063971) (lf 15235063971)) (node (lf 11953868503918561476612) (lf 12885770304) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 65428391780391) (lf 16845881406) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 647199) (lf 3244399) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 17046683754) (lf 1695823) (lf 1695823)) (node (lf 61030076833871) (lf 118756651761676) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147957909) (lf 981883684142137396) (lf 12147957909) (lf 12147957909)) (node (lf 91882494649641645491191824) (lf 119858847760436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564253847) (lf 1130493675550572552) (lf 14564253847) (lf 14564253847)) (node (lf 8121147495) (lf 8560081977201117233194) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805797005) (lf 13690830859) (lf 10805797005) (lf 10805797005)) (node (lf 532533) (lf 9371972910223507357750) (lf 532533) (lf 532533)) (node (lf 12913288357932668928030) (lf 1130511268944838682) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3293449))) (node (node (node (lf 1105927) (lf 3178833) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 105563317338136) (lf 99517413499043) (lf 99517413499043)) (node (lf 1630279) (lf 1035933474525855808) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1130512371275055172) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7600842271574581133446) (lf 3408249) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3020251173) (lf 126455380754476) (lf 3020251173) (lf 3020251173)) (node (lf 16040845519) (lf 1144026463994724428) (lf 16040845519) (lf 16040845519)) (node (lf 1144046262788341934) (lf 91269531746326) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 10256632915856673923078) (lf 954863185889493046) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174686353) (lf 9371981916323250487348) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 1130488178260787212) (lf 66526426865689) (lf 66526426865689)) (node (lf 1693419988264484952) (lf 111063828348996) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2080595991) (lf 15436177510) (lf 2080595991) (lf 2080595991)) (node (lf 96114251527134608856825886) (lf 1080969471201902650) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1843297) (lf 137999447359520) (lf 1843297) (lf 1843297)) (lf 3227925)))) (node (node (node (node (lf 155659) (lf 3178789) (lf 155659) (lf 155659)) (node (lf 53328528744465) (lf 1035944471856726100) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362477601) (lf 1080980466318344250) (lf 4362477601) (lf 4362477601)) (node (lf 15369789635) (lf 1130511269750145062) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 3490139) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 1116976278525526040) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410416439491) (lf 14227947604) (lf 120410416439491) (lf 120410416439491)) (node (lf 136905372803301) (lf 1130534363252768862) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1543675923) (lf 1026904287253135384) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 7084369478396991160372) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 1080983764853407834) (lf 1794259) (lf 1794259)) (node (lf 132506990739632) (lf 7969903251635556663322) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 84628054144109948558278664) (lf 125353654517818) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 1130507970007253012) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1720444884026638398) (lf 8560199081786545356862) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 15101075617) (lf 126450951569415) (lf 15101075617) (lf 15101075617)) (node (lf 13624729795) (lf 1117019159478976570) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 1130525563669954602) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112711552868493) (lf 3539301) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815461) (lf 864785690750566444) (lf 15637815461) (lf 15637815461)) (node (lf 130305886871749) (lf 139653010145376) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 8781695088973470040072) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 1144008872681259052) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 1080962874132086836) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 9150666050922397696102) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056403) (lf 7453250308979743342630) (lf 2056403) (lf 2056403))) (node (node (lf 972865490711117960) (lf 954868679756480519) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1107989974220062870) (lf 8486421108292781178934) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305037) (lf 1130514567211335702) (lf 15101305037) (lf 15101305037)) (lf 3293443))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 12013887651) (lf 98966247473176) (lf 12013887651) (lf 12013887651)) (node (lf 117111747289283) (lf 918839884214009920) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214755541699262988326) (lf 16443441240) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1302673) (lf 3408241) (lf 1302673) (lf 1302673)) (node (lf 90068884532267570048622602) (lf 8265006130714777223212) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449747535) (lf 8265096220299510841420) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 675621313334919188) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136316053) (lf 1080962874132037643) (lf 117110136316053) (lf 117110136316053)) (node (lf 106114751783085) (lf 12080463924) (lf 106114751783085) (lf 106114751783085)) (node (lf 16577716423) (lf 16845438984) (lf 16577716423) (lf 16577716423)) (node (lf 7986798647) (lf 7453340383171314171946) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832377997) (lf 14227767307) (lf 14832377997) (lf 14832377997)) (node (lf 35738356244535) (lf 1080963973644107830) (lf 35738356244535) (lf 35738356244535)) (node (lf 140202833862875) (lf 1130522264061280282) (lf 140202833862875) (lf 140202833862875)) (lf 3244301))) (node (node (node (lf 581639) (lf 3293521) (lf 581639) (lf 581639)) (node (lf 11611185285) (lf 123155503644696) (lf 11611185285) (lf 11611185285)) (node (lf 12027736546106338197510) (lf 1144019866924957760) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 138001997496390) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 3288473613) (lf 3506553) (lf 3288473613) (lf 3288473613)) (node (lf 3288702989) (lf 139649520484396) (lf 3288702989) (lf 3288702989)) (node (lf 53331750395921) (lf 9371972926716181774420) (lf 53331750395921) (lf 53331750395921)) (node (lf 1144045712428351662) (lf 107762206408726) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 12282175639) (lf 100064887128118) (lf 12282175639) (lf 12282175639)) (node (lf 3959873587) (lf 918834384642457654) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449987481624) (lf 1130496974353940492) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 136905708437736) (lf 13288210502) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 6375596055) (lf 16107233392) (lf 6375596055) (lf 6375596055)) (node (lf 106115691372703) (lf 14227767354) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332287299617) (lf 1130494776941264932) (lf 53332287299617) (lf 53332287299617)) (lf 3211543)))) (node (node (node (node (lf 548883) (lf 3227943) (lf 548883) (lf 548883)) (node (lf 87046201075363972919787536) (lf 119856096428122) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953567392) (lf 119853881704506) (lf 12953567392) (lf 12953567392)) (node (lf 1035953273856082082) (lf 1130522264866586662) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 12282355879) (lf 7527082324569524437036) (lf 12282355879) (lf 12282355879)) (node (lf 981897982156300426) (lf 123159932829786) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1117024664621465828) (lf 82472499068936) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 3422773267) (lf 94561892663307) (lf 3422773267) (lf 3422773267)) (node (lf 4228243499) (lf 8264961099116549947444) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 811091) (lf 10738073632) (lf 811091) (lf 811091))) (node (node (lf 88520954929289) (lf 9329000506) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503578646) (lf 9371810780636921724982) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245066907) (lf 1130525562193559572) (lf 122610245066907) (lf 122610245066907)) (node (lf 1148555360443678942) (lf 972885277557784644) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 8265006124671624741008) (lf 139646433312779) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235375299) (lf 1144046255204073530) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130507971886301232) (lf 1892455) (lf 1892455))) (node (node (lf 13758734477) (lf 3457383) (lf 13758734477) (lf 13758734477)) (node (lf 127555161342116) (lf 981879282807029804) (lf 127555161342116) (lf 127555161342116)) (node (lf 121509793800333) (lf 136354743648356) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574827) (lf 93467883945996) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182981044251920580612) (lf 864790088797028363) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1450033) (lf 7822284277342989189172) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1144046255204073578) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1728691) (lf 108862791794726) (lf 1728691) (lf 1728691))) (node (node (lf 10404224882845061103626) (lf 1008911876090232843) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 3959840795) (lf 8265123229802647207990) (lf 3959840795) (lf 3959840795)) (node (lf 1810637) (lf 1130534358420930582) (lf 1810637) (lf 1810637)) (lf 3482023))) (node (node (node (lf 11074084997) (lf 3342663) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275619) (lf 864774695634288664) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 954868681233039424) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726957799) (lf 1130511271360757822) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1433739) (lf 3506545) (lf 1433739) (lf 1433739)) (node (lf 783720904639398026) (lf 8855301941074556616748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 981896876067078220) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735783) (lf 104463537258516) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117110136283269) (lf 100059450884103) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953460909) (lf 8486421107193269551156) (lf 12953460909) (lf 12953460909)) (node (lf 999917878626533526) (lf 1130514566271811592) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 16712130743) (lf 118759067680816) (lf 16712130743) (lf 16712130743))) (node (node (lf 120957017735308) (lf 15033491552) (lf 120957017735308) (lf 120957017735308)) (node (lf 69823350956087) (lf 12885426234) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862863) (lf 1130493677161185312) (lf 140202833862863) (lf 140202833862863)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 15369281669) (lf 131951596797976) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 119860458373196) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 138002265931850) (lf 1908841) (lf 1908841))) (node (node (lf 5435957257) (lf 3416479) (lf 5435957257) (lf 5435957257)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226540220432) (lf 1080980466318524500) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 62129856716849) (lf 127553416003606) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6715326495144419672198) (lf 105562444922938) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12148170899) (lf 1026920777309962294) (lf 12148170899) (lf 12148170899)) (node (lf 16711950553) (lf 1130512367516958732) (lf 16711950553) (lf 16711950553)) (node (lf 2089211) (lf 13556645962) (lf 2089211) (lf 2089211))) (node (node (lf 12819112095) (lf 16644137080) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833775) (lf 15435874362) (lf 140200551833775) (lf 140200551833775)) (node (lf 1585320401054597152) (lf 1130507971080994852) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326231))))) (node (node (node (node (node (lf 90117) (lf 3277083) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 1026932874555457612) (lf 12819095703) (lf 12819095703)) (node (lf 1144019871287591070) (lf 981896874993221690) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 123709958062240) (lf 1130531060825522212) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1188963496369373188) (lf 3227993) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 8412526040113556504708) (lf 8855355973274968883224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99739700883462732043010058) (lf 131955086458956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1621361844068098148) (lf 138003205521488) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10805715085) (lf 3473791) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 1035922479409578028) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5704933395) (lf 1008926170412744794) (lf 5704933395) (lf 5704933395)) (node (lf 132507192107241) (lf 93468823470106) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 18143619768329) (lf 116553870163979) (lf 18143619768329) (lf 18143619768329)) (node (lf 3557072917) (lf 1144014369366425654) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454554264) (lf 1130485979774369812) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1941725) (lf 15972810832) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1204357) (lf 3195179) (lf 1204357) (lf 1204357)) (node (lf 106113677910169) (lf 1144034161448697946) (lf 106113677910169) (lf 106113677910169)) (node (lf 5033730115) (lf 1144037459110920250) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 16845717546) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 9887652990688889487364) (lf 3490145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637157) (lf 9371756731943835041836) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 136354072559706) (lf 44535388921869) (lf 44535388921869)) (node (lf 1630363545428901930) (lf 104462731952136) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 864790088797077556) (lf 11879702699) (lf 11879702699)) (node (lf 1531272257522515988) (lf 9372063005305799114848) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007251) (lf 91270471270436) (lf 2007251) (lf 2007251))) (node (node (lf 119307280490633) (lf 139647037456442) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015642742935) (lf 125356540198966) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162371) (lf 1071967769371213898) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 7084324427007554584600) (lf 11208532131) (lf 11208532131)) (node (lf 55531042086981) (lf 123158187999296) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365639) (lf 1130525564072607792) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385035) (lf 3457387) (lf 385035) (lf 385035)) (node (lf 1400875) (lf 1080958476085575724) (lf 1400875) (lf 1400875)) (node (lf 1062970472097464460) (lf 139653412798566) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574799) (lf 107761535320076) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147925139) (lf 954862082686615563) (lf 12147925139) (lf 12147925139)) (node (lf 11215908654132681342992) (lf 9371810779537410097204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716441) (lf 1130485978969063432) (lf 16577716441) (lf 16577716441)) (node (lf 2007221) (lf 127554489745446) (lf 2007221) (lf 2007221))) (node (node (lf 14698111123) (lf 1080969473014235200) (lf 14698111123) (lf 14698111123)) (node (lf 532539) (lf 8486529194683838267446) (lf 532539) (lf 532539)) (node (lf 12913288357932669026382) (lf 1130500273828397082) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3342667) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 83569997725720) (lf 11611185315) (lf 11611185315)) (node (lf 1026932878448541828) (lf 9371927879724791709760) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143526599) (lf 1130525565012131902) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433759) (lf 3506547) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 119858310889516) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 9371981929517390020684) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452495) (lf 8781650059574266019860) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 84022336846697872777953286) (lf 12214919222) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833297) (lf 9371972909123995729972) (lf 132503030833297) (lf 132503030833297)) (node (lf 1777753) (lf 1130534357481406472) (lf 1777753) (lf 1777753)) (node (lf 16577781943) (lf 118760007204926) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214846487) (lf 15301959780) (lf 2214846487) (lf 2214846487)) (node (lf 69823216672815) (lf 1026926274868150330) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587343) (lf 1130507970812559392) (lf 17114587343) (lf 17114587343)) (lf 3326223)))) (node (node (node (node (lf 155655) (lf 3244321) (lf 155655) (lf 155655)) (node (lf 1318945) (lf 1144026464867303500) (lf 1318945) (lf 1318945)) (node (lf 4362592305) (lf 1144026463994478650) (lf 4362592305) (lf 4362592305)) (node (lf 7181475939) (lf 16443031590) (lf 7181475939) (lf 7181475939))) (node (node (lf 10268844169) (lf 3391835) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 9150611964845915668504) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113813212455107) (lf 123159530176596) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803303) (lf 1130531064315183192) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11879587985) (lf 10201653272) (lf 11879587985) (lf 11879587985)) (node (lf 1062946280693858444) (lf 1144008871808679980) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 1035947768177016922) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 118757591285786) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 48930482233365) (lf 123151745237003) (lf 48930482233365) (lf 48930482233365)) (node (lf 134152566751380) (lf 8043645207327418089526) (lf 134152566751380) (lf 134152566751380)) (node (lf 50033349713947) (lf 1130496974890811412) (lf 50033349713947) (lf 50033349713947)) (node (lf 1720444884563640414) (lf 130857453863016) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 15100813465) (lf 125351439925259) (lf 15100813465) (lf 15100813465)) (node (lf 13624713411) (lf 1144039658134208570) (lf 13624713411) (lf 13624713411)) (node (lf 125909316706469) (lf 1130514568553513002) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9887797121270128132100) (lf 3424613) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 15637815463) (lf 8412535047308448284716) (lf 15637815463) (lf 15637815463)) (node (lf 1495239061920104460) (lf 15033253984) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177901) (lf 127552476479496) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 94567328989228) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 1026919677798334516) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530389) (lf 1080990361923174502) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023635) (lf 118758262374436) (lf 2023635) (lf 2023635))) (node (node (lf 972865490711134356) (lf 12886007872) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220161190) (lf 136351656640566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (lf 3227907))) (node (node (node (lf 2483134469) (lf 3260741) (lf 2483134469) (lf 2483134469)) (node (lf 11476983971) (lf 9150359763266782461976) (lf 11476983971) (lf 11476983971)) (node (lf 11953940561512599404548) (lf 131954281152576) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 61029808136231) (lf 16845946950) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 7527136367765052981292) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 136355548954736) (lf 5436465227) (lf 5436465227)) (node (lf 61030076833839) (lf 127552744914956) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14295441557) (lf 1008905281906409524) (lf 14295441557) (lf 14295441557)) (node (lf 11216124835161333678096) (lf 123157382692916) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967005383) (lf 1130494775062216712) (lf 14967005383) (lf 14967005383)) (node (lf 8121147447) (lf 104465013653546) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094669) (lf 13691347020) (lf 10403094669) (lf 10403094669)) (node (lf 532525) (lf 1035927976967716918) (lf 532525) (lf 532525)) (node (lf 12913288357382577569822) (lf 1130512368456482842) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326217))) (node (node (node (lf 73735) (lf 3211601) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 8043645190834743672856) (lf 125905692565667) (lf 125905692565667)) (node (lf 1468216364241534982) (lf 8855473088855513284672) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 135805189808295) (lf 138001863278660) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187857) (lf 3424633) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 11543593004) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071978770998051014) (lf 9150666036628746534988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080995317645164718) (lf 7453250300183650320406) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256632915856606773254) (lf 981884783653765174) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607889) (lf 9372026952319524274228) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769369) (lf 1130491476795719692) (lf 66526963769369) (lf 66526963769369)) (node (lf 206716307161192) (lf 13153992772) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 4228112411) (lf 868359) (lf 4228112411) (lf 4228112411)) (node (lf 96114251527134608588390430) (lf 1116998268757737530) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018385) (lf 1130525562998865952) (lf 53332690018385) (lf 53332690018385)) (lf 3277077)))) (node (node (node (node (lf 286731) (lf 3227941) (lf 286731) (lf 286731)) (node (lf 10625612834976808763408) (lf 1008926169741606923) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115691323553) (lf 1144030862041055290) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1130512369261789222) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 9372062965723380514840) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 981897982156300482) (lf 131955623329876) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 16175145189) (lf 1130534363923857512) (lf 16175145189) (lf 16175145189))) (node (node (lf 1812111379) (lf 1035911486507892760) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 100067638165556) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 1117012562409242714) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 91270202834976) (lf 974947) (lf 974947))) (node (node (lf 88520954929301) (lf 126453166161978) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307680295) (lf 864791191127326774) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 1130512368053829652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 140204310388927) (lf 1071961172301447230) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1335435) (lf 3473717) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 1144040757645852683) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161600707) (lf 1144040757645852730) (lf 14161600707) (lf 14161600707)) (node (lf 9003056068993060733092) (lf 1130531061228175402) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 11610988677) (lf 3359079) (lf 11610988677) (lf 11610988677)) (node (lf 15637717129) (lf 11543199788) (lf 15637717129) (lf 15637717129)) (node (lf 112713566560397) (lf 126459138850916) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994217999302828) (lf 81373255860236) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46732801122323) (lf 819754091852234763) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 1144013269854797876) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 9372026979807314968678) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056371) (lf 96768163708966) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 954868679756480523) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 918834386655871030) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 137998776270870) (lf 1843421) (lf 1843421)) (lf 3318163))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 15235113123) (lf 7822230218754297856024) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 8855355995265201438784) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407277777123) (lf 16846143582) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1433745) (lf 3441009) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 8412580083304722071596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5302214727) (lf 8486457149184428113996) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 720657309608706068) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12147925125) (lf 1116991671687872523) (lf 12147925125) (lf 12147925125)) (node (lf 12953460911) (lf 131953475846196) (lf 12953460911) (lf 12953460911)) (node (lf 14966907031) (lf 1130507969201946632) (lf 14966907031) (lf 14966907031)) (node (lf 17114800375) (lf 8560145027595900534826) (lf 17114800375) (lf 17114800375))) (node (node (lf 14832279693) (lf 14228217940) (lf 14832279693) (lf 14832279693)) (node (lf 35738356244527) (lf 1144014369366818870) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101321423) (lf 1130525562596212762) (lf 15101321423) (lf 15101321423)) (lf 3260685))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 15369347237) (lf 125354526933016) (lf 15369347237) (lf 15369347237)) (node (lf 13893165251) (lf 9372026958916594040896) (lf 13893165251) (lf 13893165251)) (node (lf 9076843046387410583718) (lf 1130525565549002822) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3539321) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292645) (lf 8265096202707324796972) (lf 97318390292645) (lf 97318390292645)) (node (lf 62128917192721) (lf 1035944469642133588) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974385) (lf 108861718052886) (lf 1974385) (lf 1974385))) (node (node (lf 10671546515) (lf 1116992772475125814) (lf 10671546515) (lf 10671546515)) (node (lf 3691405331) (lf 954863182198292534) (lf 3691405331) (lf 3691405331)) (node (lf 15101272277) (lf 1130500272888872972) (lf 15101272277) (lf 15101272277)) (node (lf 136905708437720) (lf 118760544075846) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 6375858207) (lf 16107044875) (lf 6375858207) (lf 6375858207)) (node (lf 140200686117047) (lf 14630469690) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315920) (lf 1130496975964553252) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227927)))) (node (node (node (node (lf 548899) (lf 3260711) (lf 548899) (lf 548899)) (node (lf 10625756967207516176400) (lf 1080983766665396314) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 106115624206496) (lf 1080983764853276730) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 1130525563401519142) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 15503581351) (lf 8264952087519248678956) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 125358956118106) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076604459) (lf 675614716265152520) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5570256915) (lf 94567328596012) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8855473106447699329120) (lf 1744981) (lf 1744981)) (node (lf 811059) (lf 118757993938976) (lf 811059) (lf 811059))) (node (node (lf 119307817394327) (lf 131948912001035) (lf 119307817394327) (lf 119307817394327)) (node (lf 11437512780695877238806) (lf 112162400469046) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122610245001371) (lf 1130534358286712852) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555360443678910) (lf 999906875724660804) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 139647305891946) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1144050653250650170) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391796839) (lf 1130512369932877872) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 7527046280383705464964) (lf 3228009) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1044931881714614408) (lf 1008900880973905964) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130305886822541) (lf 139653278580836) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856929871) (lf 8560054939110678544396) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10182981059645083369476) (lf 12080701492) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737416622125) (lf 8043645206227906461748) (lf 35737416622125) (lf 35737416622125)) (node (lf 14967054547) (lf 1144050653250650218) (lf 14967054547) (lf 14967054547)) (node (lf 9224480056518695862450) (lf 111061815083046) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10404368998033136959498) (lf 1008911878976176192) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 3959775259) (lf 8486484158687564480566) (lf 3959775259) (lf 3959775259)) (node (lf 1826911) (lf 1130491477735243802) (lf 1826911) (lf 1826911)) (lf 3514795))) (node (node (node (lf 13221568645) (lf 3162443) (lf 13221568645) (lf 13221568645)) (node (lf 55528894341157) (lf 10201022488) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840311429) (lf 8855392024062220468288) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777095) (lf 1130512370872401982) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1695883) (lf 3359091) (lf 1695883) (lf 1695883)) (node (lf 95669055742090) (lf 9150449846254446313516) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731143) (lf 9371927886321861476428) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058063) (lf 108861583835156) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822230218758660702340) (lf 100059450884107) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879686289) (lf 8265096207105371308084) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568621060246) (lf 137997836746760) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 17114783975) (lf 127555160834096) (lf 17114783975) (lf 17114783975))) (node (node (lf 120956615032972) (lf 15033171979) (lf 120956615032972) (lf 120956615032972)) (node (lf 34638576148527) (lf 918839882200645690) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862815) (lf 1130494776672829472) (lf 140202833862815) (lf 140202833862815)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 99517413499013) (lf 136349643374616) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 123158993305676) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 1130522267282505802) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 3288604689) (lf 3359103) (lf 3288604689) (lf 3288604689)) (node (lf 130303739125901) (lf 9150593961442522431532) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298487312) (lf 1144030862041235540) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 62129454063665) (lf 130851950936086) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 1105978) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 15101272217) (lf 1130514566540247052) (lf 15101272217) (lf 15101272217)) (node (lf 2056411) (lf 118760812511306) (lf 2056411) (lf 2056411))) (node (node (lf 14966595743) (lf 17046757502) (lf 14966595743) (lf 14966595743)) (node (lf 140200551833759) (lf 868410) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025179297) (lf 1130512369127571492) (lf 123710025179297) (lf 123710025179297)) (lf 3424537))))) (node (node (node (node (node (lf 155653) (lf 3326235) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 1035940071326973959) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588483047582) (lf 1035940071326974010) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123709823844512) (lf 1130534359360454692) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 1188963496839159814) (lf 3277145) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1368103) (lf 9150503878454858579992) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 136353133035596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789404901) (lf 138003608223824) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 11879456909) (lf 3506559) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 8855473077860397006892) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6107586627) (lf 8855446081551400173658) (lf 6107586627) (lf 6107586627)) (node (lf 132507192107185) (lf 104463939911706) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 48930482233367) (lf 116557561364538) (lf 48930482233367) (lf 48930482233367)) (node (lf 1387137825643986964) (lf 105565330604086) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 1130491477332590612) (lf 1794139) (lf 1794139)) (node (lf 137455329968348) (lf 127557845188696) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 1335429) (lf 3244331) (lf 1335429) (lf 1335429)) (node (lf 123705863954585) (lf 1026943867054456843) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033746499) (lf 1035953265466703930) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 1130507971483648042) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887797105876965343236) (lf 3514795) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11208532105) (lf 819749694074175532) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 139652607492186) (lf 42336231399437) (lf 42336231399437)) (node (lf 1630361895557480490) (lf 107761266884616) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 12080070708) (lf 11879702695) (lf 11879702695)) (node (lf 1531270608053633044) (lf 1035953265735155812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007219) (lf 93469494558756) (lf 2007219) (lf 2007219))) (node (node (lf 119307817394313) (lf 139646432919563) (lf 119307817394313) (lf 119307817394313)) (node (lf 135802505322663) (lf 126456051843126) (lf 135802505322663) (lf 135802505322663)) (node (lf 9224371956382669815962) (lf 1130496975025029142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3187075) (lf 8781695125257353756746) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483101701) (lf 3178821) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 94568200896536) (lf 11476967587) (lf 11476967587)) (node (lf 55530505150469) (lf 125357211287616) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808365607) (lf 1130531061630828592) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253959) (lf 3506539) (lf 253959) (lf 253959)) (node (lf 58827026571307) (lf 1116987273641410604) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854107422429315212) (lf 16107044970) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574767) (lf 111060070252556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408787) (lf 954862086377865268) (lf 14295408787) (lf 14295408787)) (node (lf 11216124835161333678124) (lf 112162266251316) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967054487) (lf 1130488177992351752) (lf 14967054487) (lf 14967054487)) (node (lf 2023543) (lf 130853024677926) (lf 2023543) (lf 2023543))) (node (node (lf 981871590588432522) (lf 1116998270033264704) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 483381) (lf 1026920777712959542) (lf 483381) (lf 483381)) (node (lf 12913153249393756454942) (lf 16845586458) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3391821) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 1080947480969297944) (lf 12148056227) (lf 12148056227)) (node (lf 1026937276495052932) (lf 1026926275271098432) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127008828350631) (lf 1130531062570352702) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 3252619) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 123156845821996) (lf 3288703019) (lf 3288703019)) (node (lf 14966972615) (lf 1080976068272013388) (lf 14966972615) (lf 14966972615)) (node (lf 140203773452463) (lf 87970996813846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10256524826167014998022) (lf 12214951990) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460881) (lf 8855473082258443518004) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769429) (lf 1130484879725854732) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023607) (lf 127556100358206) (lf 2023607) (lf 2023607))) (node (node (lf 4228128799) (lf 15436144742) (lf 4228128799) (lf 4228128799)) (node (lf 69823216672799) (lf 1035933474257109050) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587295) (lf 1130512368859136032) (lf 17114587295) (lf 17114587295)) (lf 3178773)))) (node (node (node (node (lf 286727) (lf 3277089) (lf 286727) (lf 286727)) (node (lf 53328528793625) (lf 1008922871206674443) (lf 53328528793625) (lf 53328528793625)) (node (lf 4362592289) (lf 1008922871206674490) (lf 4362592289) (lf 4362592289)) (node (lf 7181492323) (lf 16845684774) (lf 7181492323) (lf 7181492323))) (node (node (lf 684626317392527492) (lf 3440987) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 10847144907794593103878) (lf 9371972893730832941080) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 125358553464916) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175145191) (lf 1130534362850115672) (lf 16175145191) (lf 16175145191))) (node (node (lf 792721505079361672) (lf 10201686040) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1433647) (lf 9372026947921477763116) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 8855473103149164445786) (lf 14295916739) (lf 14295916739)) (node (lf 132507124990128) (lf 127553684439066) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 48929945329673) (lf 123154631229498) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098977826827436180) (lf 8265006136212335362102) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 1130500273425743892) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 1720444884563640382) (lf 882809985938522174) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335431) (lf 3260721) (lf 1335431) (lf 1335431)) (node (lf 12953329809) (lf 1080989262411497483) (lf 12953329809) (lf 12953329809)) (node (lf 14161584323) (lf 126450951569466) (lf 14161584323) (lf 14161584323)) (node (lf 128108474179749) (lf 138000118448170) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11611021453) (lf 3457381) (lf 11611021453) (lf 11611021453)) (node (lf 15637733513) (lf 819749697295401004) (lf 15637733513) (lf 15637733513)) (node (lf 1495237412451287052) (lf 131956428636256) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906676941) (lf 130851011411976) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 1080958476085461003) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 1035926877187293236) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 1117019159479009382) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 127554355527716) (lf 2023603) (lf 2023603))) (node (node (lf 972861642219094152) (lf 12885426187) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107989974220161174) (lf 139650191573046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810651) (lf 1130511268676403222) (lf 1810651) (lf 1810651)) (lf 3252619))) (node (node (node (lf 4630618117) (lf 3342661) (lf 4630618117) (lf 4630618117)) (node (lf 12013854883) (lf 810731499703140376) (lf 12013854883) (lf 12013854883)) (node (lf 11953940565910645915652) (lf 136352327729216) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 108203214782563847118798918) (lf 16845979722) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 81605370723245044590002182) (lf 3309935) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90067113590792198824411146) (lf 7822284272944942678060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 139654083887216) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324303) (lf 8781695091172493295628) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 99516071190661) (lf 1026919677798285323) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333661712) (lf 125356405981236) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14967005335) (lf 1130496974085505032) (lf 14967005335) (lf 14967005335)) (node (lf 8523800679) (lf 118758665027626) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805747853) (lf 14227767303) (lf 10805747853) (lf 10805747853)) (node (lf 434221) (lf 8855473083357955145782) (lf 434221) (lf 434221)) (node (lf 15101321435) (lf 1130514567479771162) (lf 15101321435) (lf 15101321435)) (lf 3178765))) (node (node (node (lf 188423) (lf 3244369) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 112160387203096) (lf 125906229436579) (lf 125906229436579)) (node (lf 12027736546106338197510) (lf 9371981922920320254016) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266394310) (lf 1130534361507938372) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1140957193) (lf 3449251) (lf 1140957193) (lf 1140957193)) (node (lf 3288703013) (lf 131952938975276) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192783) (lf 9372062994310682837068) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788145326) (lf 96767089967126) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 100615582834835) (lf 1008906381418037302) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 864791188308705334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1549291054346960920) (lf 1130493675819008012) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 206716307161176) (lf 127556503011396) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 6375596059) (lf 1106026) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 1144019866924613690) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690018337) (lf 1130531060557086752) (lf 53332690018337) (lf 53332690018337)) (lf 3326229)))) (node (node (node (node (lf 548875) (lf 3162407) (lf 548875) (lf 548875)) (node (lf 10625756950164884619280) (lf 1008926172627337306) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 106115624206496) (lf 1008926169741606970) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 1130514568285077542) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3244383) (lf 352267) (lf 352267)) (node (lf 12282290339) (lf 6715425585324827770924) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 136353669906516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712016101) (lf 81372987424776) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812127763) (lf 810742494416699403) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 7527091336166825705524) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 1144034160576118874) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 747685504442744864) (lf 974931) (lf 974931))) (node (node (lf 84122774184073) (lf 9060565050) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307581975) (lf 8855301946572114755638) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 1130514567077117972) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 140204310257855) (lf 8781623061066245931070) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597579) (lf 3522869) (lf 1597579) (lf 1597579)) (node (lf 123708011454617) (lf 131948912394247) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235342531) (lf 131948912394298) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 1130534359763107882) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 13758472325) (lf 3408231) (lf 13758472325) (lf 13758472325)) (node (lf 15637815433) (lf 918828887084318764) (lf 15637815433) (lf 15637815433)) (node (lf 121509793849485) (lf 15301689444) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 8560027917512914272268) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 98959939239947) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 105565196386356) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 9372063008604333998182) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1859795) (lf 104464745218086) (lf 1859795) (lf 1859795))) (node (node (lf 50031738740763) (lf 954868683447631936) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341803) (lf 9371864823832450269238) (lf 4228341803) (lf 4228341803)) (node (lf 14832804045) (lf 1130522263792844822) (lf 14832804045) (lf 14832804045)) (lf 3326211))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 8264952076524132401176) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377182403) (lf 9371864829330008408128) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108608643271) (lf 16846225512) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1695889) (lf 3457393) (lf 1695889) (lf 1695889)) (node (lf 96218878664867) (lf 8486367059599694495788) (lf 96218878664867) (lf 96218878664867)) (node (lf 6375989323) (lf 954875278302806092) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332567638062) (lf 91269397528596) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14295408773) (lf 1116991672963498036) (lf 14295408773) (lf 14295408773)) (node (lf 16174686383) (lf 136351522422836) (lf 16174686383) (lf 16174686383)) (node (lf 16577716375) (lf 1130511267736879112) (lf 16577716375) (lf 16577716375)) (node (lf 16712130791) (lf 7453367404769078444074) (lf 16712130791) (lf 16712130791))) (node (node (lf 87971266199692) (lf 14630871130) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823350956091) (lf 9372026953419035902006) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114603743) (lf 1130531060154433562) (lf 17114603743) (lf 17114603743)) (lf 3293453))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 126454038577176) (lf 12148056197) (lf 12148056197)) (node (lf 15503777987) (lf 9372062987713613070400) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 1130531063107223622) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731785) (lf 3187075) (lf 2214731785) (lf 2214731785)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396716473473078771788) (lf 8855473099850629562452) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 62129856913489) (lf 10066984982) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 1144014369366392843) (lf 12282159251) (lf 12282159251)) (node (lf 12282405043) (lf 981884780365168694) (lf 12282405043) (lf 12282405043)) (node (lf 16711885013) (lf 16845471756) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521933528) (lf 127556637229126) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805829787) (lf 16107266160) (lf 10805829787) (lf 10805829787)) (node (lf 140200686117039) (lf 15033172026) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315872) (lf 1130500274499485732) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3277079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309863) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829785) (lf 1117012562409111563) (lf 10805829785) (lf 10805829785)) (node (lf 12953452704) (lf 1144034160575987770) (lf 12953452704) (lf 12953452704)) (node (lf 55531981545509) (lf 1130531060959739942) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 3408225) (lf 1400971) (lf 1400971)) (node (lf 15503646887) (lf 8412526040109193527340) (lf 15503646887) (lf 15503646887)) (node (lf 981897982089117834) (lf 126458467762266) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 58830516477995) (lf 87970057289736) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10134659219) (lf 864785695783780396) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 8486322028001467220020) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 9371981940512506298464) (lf 46734814781461) (lf 46734814781461)) (node (lf 1666396739890462770) (lf 127554087092256) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 119307280507017) (lf 131950724382778) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642841255) (lf 116560447045686) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 1130488178931875862) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443547838) (lf 1044942872669454404) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 1144046255204073483) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 1130514568956166192) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253969) (lf 3359083) (lf 253969) (lf 253969)) (node (lf 127554490237064) (lf 1026915279751823404) (lf 127554490237064) (lf 127554490237064)) (node (lf 1062970472097464516) (lf 15435907174) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856929839) (lf 792710505600253964) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268876947) (lf 12080021515) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446959) (lf 8412580087702768582708) (lf 62126769446959) (lf 62126769446959)) (node (lf 14564352199) (lf 9372063014101892137072) (lf 14564352199) (lf 14564352199)) (node (lf 2040053) (lf 11140726822) (lf 2040053) (lf 2040053))) (node (node (lf 10404369013426501148682) (lf 1026926274868150283) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 34638576050203) (lf 981884781439172662) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701915) (lf 1130493676758532122) (lf 69825498701915) (lf 69825498701915)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3195211) (lf 10000375941) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 918817891968040984) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182341) (lf 9371900858127027437632) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407277777063) (lf 1130514569895690302) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302663) (lf 3391859) (lf 1302663) (lf 1302663)) (node (lf 94569476931722) (lf 9371810775139363586092) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449862223) (lf 8486511192379956658252) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058031) (lf 9932767252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1237015) (lf 100064886734902) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 8855392017465150701620) (lf 16174686381) (lf 16174686381)) (node (lf 1108004269683425430) (lf 1130522262853320712) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2089207) (lf 130853695766576) (lf 2089207) (lf 2089207))) (node (node (lf 120957017686156) (lf 15033524320) (lf 120957017686156) (lf 120957017686156)) (node (lf 69823216705591) (lf 954868679756480570) (lf 69823216705591) (lf 69823216705591)) (node (lf 14967070927) (lf 1130496975696117792) (lf 14967070927) (lf 14967070927)) (lf 3244303))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 139648178307096) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 125358016593996) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 1130525565817438282) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5436088337) (lf 3383707) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 8486529189186280128556) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 9372026969911710318676) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1657386792662138960) (lf 8560172038198548529174) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 18143619768341) (lf 1138746) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 100062672142390) (lf 12282388627) (lf 12282388627)) (node (lf 16711884953) (lf 137998105182220) (lf 16711884953) (lf 16711884953)) (node (lf 2056429) (lf 127556905664586) (lf 2056429) (lf 2056429))) (node (node (lf 10671579287) (lf 17046683659) (lf 10671579287) (lf 10671579287)) (node (lf 864796144030826654) (lf 16107044922) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 1130514568150859812) (lf 123709958095064) (lf 123709958095064)) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3178785) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 1080976070084001868) (lf 14966841503) (lf 14966841503)) (node (lf 1144019320927797406) (lf 112157300195386) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683))) (node (node (lf 9731907717) (lf 3342681) (lf 9731907717) (lf 9731907717)) (node (lf 56628540137507) (lf 9371900836136794882072) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385855918090) (lf 139651667968076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136904835916005) (lf 138004279394384) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10805715081) (lf 1105931) (lf 10805715081) (lf 10805715081)) (node (lf 1062946280693907596) (lf 9371981911925203976236) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107586579) (lf 9371954915616207143002) (lf 6107586579) (lf 6107586579)) (node (lf 132507192074417) (lf 111061009776666) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 48929945346057) (lf 119852807700491) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517816152213) (lf 7527136373262611120182) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905947) (lf 1130493676355878932) (lf 52232909905947) (lf 52232909905947)) (node (lf 2089087) (lf 130856380121176) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597573) (lf 3178801) (lf 1597573) (lf 1597573)) (node (lf 10805780625) (lf 1117015860944044043) (lf 10805780625) (lf 10805780625)) (node (lf 5570617411) (lf 125351439925306) (lf 5570617411) (lf 5570617411)) (node (lf 1603338648727093284) (lf 1130511270018580522) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 81000834017446539126980612) (lf 3375461) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637733541) (lf 7084369473998944649260) (lf 15637733541) (lf 15637733541)) (node (lf 44535388872717) (lf 125359358771296) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 9127460872) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 1035922481624170540) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 918833285130829876) (lf 12819243183) (lf 12819243183)) (node (lf 1531272257522401300) (lf 1080989262411546724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2056439) (lf 8560054952304818077732) (lf 2056439) (lf 2056439))) (node (node (lf 720660063086346376) (lf 139647305891898) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802505322647) (lf 12214681654) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 1130500273559961622) (lf 15101305051) (lf 15101305051)) (node (lf 3195139) (lf 1071984262045827152) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630585349) (lf 3195205) (lf 4630585349) (lf 4630585349)) (node (lf 12013838499) (lf 7822194189957278826520) (lf 12013838499) (lf 12013838499)) (node (lf 55531042021381) (lf 126456722931776) (lf 55531042021381) (lf 55531042021381)) (node (lf 65428391780423) (lf 1130534360165761072) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385055) (lf 3162479) (lf 385055) (lf 385055)) (node (lf 58826892337187) (lf 1144008871808286764) (lf 58826892337187) (lf 58826892337187)) (node (lf 1062970472097415308) (lf 16643981418) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438324327) (lf 9395896332) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283283) (lf 981883680853491723) (lf 117110136283283) (lf 117110136283283)) (node (lf 11216124826914795126800) (lf 116560312827956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577667271) (lf 1130491476527284232) (lf 16577667271) (lf 16577667271)) (node (lf 8523817079) (lf 96768432144426) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805797013) (lf 1144019866924613643) (lf 10805797013) (lf 10805797013)) (node (lf 483373) (lf 8855464076158700388406) (lf 483373) (lf 483373)) (node (lf 105785658228184424664121374) (lf 1130507970409906202) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260681))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 1116976278525132824) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276964839556) (lf 9371972915721065496640) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726941383) (lf 1130534361105285182) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 3375481) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 1117004865827848268) (lf 16040714439) (lf 16040714439)) (node (lf 1144046262788341966) (lf 720658409120333846) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10256632912558071889926) (lf 918834388870463542) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 16174817457) (lf 9150620987438333214772) (lf 16174817457) (lf 16174817457)) (node (lf 53332287332377) (lf 1130485979237498892) (lf 53332287332377) (lf 53332287332377)) (node (lf 2039929) (lf 130854635290686) (lf 2039929) (lf 2039929))) (node (node (lf 6375612447) (lf 15435874315) (lf 6375612447) (lf 6375612447)) (node (lf 96111964126363120197550110) (lf 105560230330426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9371954918371161129118) (lf 1130514567882424352) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195157)))) (node (node (node (node (lf 548871) (lf 3326241) (lf 548871) (lf 548871)) (node (lf 53330676293663) (lf 1026937272601968724) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356162593) (lf 116555346772026) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023779) (lf 1130507971215212582) (lf 15504023779) (lf 15504023779))) (node (node (lf 1138699) (lf 3473755) (lf 1138699) (lf 1138699)) (node (lf 10847144912192639614982) (lf 9371981900930087698456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410282221763) (lf 126458065109076) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712016103) (lf 1130531064717836382) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 1008889885857349643) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 819754092120686644) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 9371981937213971415130) (lf 14295916691) (lf 14295916691)) (node (lf 132507124957360) (lf 8560172040397571784730) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 48930482233353) (lf 125351036928011) (lf 48930482233353) (lf 48930482233353)) (node (lf 134152566636692) (lf 8412580088802280210486) (lf 134152566636692) (lf 134152566636692)) (node (lf 1558297154224275482) (lf 16845537300) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1720444884563509310) (lf 8560172060188781084734) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 15100813457) (lf 1144039658134208523) (lf 15100813457) (lf 15100813457)) (node (lf 15235326147) (lf 1080990361923141690) (lf 15235326147) (lf 15235326147)) (node (lf 9003074085041039229124) (lf 1130522265135022122) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13758505101) (lf 3506533) (lf 13758505101) (lf 13758505101)) (node (lf 11879620745) (lf 9371765739143089799212) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920055308) (lf 136354475212896) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 15906676909) (lf 8781650052977196253192) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 1116987274916986924) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 98963160514612) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 1144040757645885542) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056419) (lf 93469628776486) (lf 2056419) (lf 2056419))) (node (node (lf 972865490711134344) (lf 12886040640) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1107986125593821334) (lf 8043699250522946633782) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 1130512368188047382) (lf 15101305045) (lf 15101305045)) (lf 3260675))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 15235080355) (lf 7084360455804573614104) (lf 15235080355) (lf 15235080355)) (node (lf 11953940565911115702276) (lf 139650862661696) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 108203214782563847118798886) (lf 2056272) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1187979) (lf 3375473) (lf 1187979) (lf 1187979)) (node (lf 90068884478223274941366282) (lf 8043645201829859950636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 139654620758136) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291535) (lf 82473304375316) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 98965375500340) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702701) (lf 126455917625396) (lf 11879702701) (lf 11879702701)) (node (lf 14161600663) (lf 1130500272620437512) (lf 14161600663) (lf 14161600663)) (node (lf 8523800631) (lf 127554758180906) (lf 8523800631) (lf 8523800631))) (node (node (lf 14832378005) (lf 14228185172) (lf 14832378005) (lf 14832378005)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 123710025195727) (lf 137999044706330) (lf 123710025195727) (lf 123710025195727)) (lf 3195149))) (node (node (node (lf 319495) (lf 3260753) (lf 319495) (lf 319495)) (node (lf 12148121765) (lf 116558433779736) (lf 12148121765) (lf 12148121765)) (node (lf 1468229558850871302) (lf 1080969471202246720) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9076870068535266394278) (lf 1130514570432561222) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731789) (lf 3473785) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 136350985551916) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 9371954912317672259668) (lf 62128917192781) (lf 62128917192781)) (node (lf 9372026984762097385646) (lf 104463671476246) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985504407) (lf 1026920777309929483) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691421747) (lf 12214288438) (lf 3691421747) (lf 3691421747)) (node (lf 1549304248956297240) (lf 1130494775330652172) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 206716307046488) (lf 130855037943876) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 4228112407) (lf 1138794) (lf 4228112407) (lf 4228112407)) (node (lf 106115691372719) (lf 13690830906) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332689952801) (lf 1130534359092019232) (lf 53332689952801) (lf 53332689952801)) (lf 3162391)))) (node (node (node (node (lf 286739) (lf 3211559) (lf 286739) (lf 286739)) (node (lf 10625756967207516225552) (lf 119853881704455) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12953567408) (lf 1035947767908483130) (lf 12953567408) (lf 12953567408)) (node (lf 15504007331) (lf 137999850012710) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 15503515811) (lf 98967589650476) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 139652204838996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712081641) (lf 666607517010395144) (lf 16712081641) (lf 16712081641))) (node (node (lf 5570224147) (lf 810742500255236140) (lf 5570224147) (lf 5570224147)) (node (lf 3154468903) (lf 8043600170231632674868) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 9372026973210245202010) (lf 14698569923) (lf 14698569923)) (node (lf 974899) (lf 104464342564896) (lf 974899) (lf 974899))) (node (node (lf 119307280507029) (lf 7114014731) (lf 119307280507029) (lf 119307280507029)) (node (lf 11437512784544503578662) (lf 9150449851752004452406) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066955) (lf 137998642053140) (lf 122610245066955) (lf 122610245066955)) (node (lf 140203773386943) (lf 8781695118660283990078) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335443) (lf 3359031) (lf 1335443) (lf 1335443)) (node (lf 123708011454609) (lf 136348770959466) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 139646433312826) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041038983332) (lf 16845766704) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112711552835717) (lf 3424615) (lf 112711552835717) (lf 112711552835717)) (node (lf 96768164659336) (lf 954857684640153644) (lf 96768164659336) (lf 96768164659336)) (node (lf 130305886871693) (lf 131956697071716) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856929895) (lf 91268860657676) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10182836929063844724740) (lf 98965375107124) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959783715651750) (lf 7527136372163099492404) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 1117024657037197418) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1859763) (lf 107763280150566) (lf 1859763) (lf 1859763))) (node (node (lf 50031738707987) (lf 981890277923356683) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341787) (lf 954863183674900534) (lf 4228341787) (lf 4228341787)) (node (lf 1810645) (lf 1130525562327777302) (lf 1810645) (lf 1810645)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3293511) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 100065759117336) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 8486457142587358347328) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108608643239) (lf 16846274670) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 783720904639398026) (lf 864785693569187884) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731147) (lf 9150539935839179931724) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 96766955749396) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14295670933) (lf 1144013269854748683) (lf 14295670933) (lf 14295670933)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (node (lf 1108007568621060294) (lf 1130512367248523272) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 2040055) (lf 7969903260431649685546) (lf 2040055) (lf 2040055))) (node (node (lf 120957017735316) (lf 15033171975) (lf 120957017735316) (lf 120957017735316)) (node (lf 35738356211759) (lf 9372062982216054931510) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321375) (lf 1130534358689366042) (lf 15101321375) (lf 15101321375)) (lf 3326221))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 15369412773) (lf 10201415704) (lf 15369412773) (lf 15369412773)) (node (lf 15503843527) (lf 116561923440716) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 1130534361642156102) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473609) (lf 3219847) (lf 3288473609) (lf 3288473609)) (node (lf 130304007577771) (lf 981879283881033772) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396644407632502292496) (lf 9371981933915436531796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856913457) (lf 118757322850326) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12282224791) (lf 105557411708939) (lf 12282224791) (lf 12282224791)) (node (lf 12148170915) (lf 1008906378532044854) (lf 12148170915) (lf 12148170915)) (node (lf 14564368537) (lf 1130507969470382092) (lf 14564368537) (lf 14564368537)) (node (lf 136905574121688) (lf 130855172161606) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10805829783) (lf 16644104312) (lf 10805829783) (lf 10805829783)) (node (lf 140200686117023) (lf 15301640250) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457250336) (lf 16845668388) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293463)))) (node (node (node (node (lf 1106053) (lf 3326247) (lf 1106053) (lf 1106053)) (node (lf 12953329823) (lf 1117012563684425818) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 123152416636986) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130534359494672422) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1663115) (lf 3440993) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 8486313016404165951532) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 14630600794) (lf 1679437) (lf 1679437)) (node (lf 1630363545429098570) (lf 720650712538939400) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 11543085063) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 819754095341912116) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1080987063388291168) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023669) (lf 130852622024736) (lf 2023669) (lf 2023669))) (node (node (lf 88520954912905) (lf 136347495383051) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015642841239) (lf 119858981978166) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029675162) (lf 1130491477466808342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555359906676926) (lf 8781695121958818873412) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 6641602569237720039448) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 116561118134336) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 138000521101360) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 3391851) (lf 647185) (lf 647185)) (node (lf 127555161342088) (lf 1035922479140782124) (lf 127555161342088) (lf 127555161342088)) (node (lf 990904631520952460) (lf 131956831289446) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826572574823) (lf 8560081960708442816524) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 99516071190675) (lf 12080734260) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446957) (lf 8486367063997741006900) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564352151) (lf 1130480481410842632) (lf 14564352151) (lf 14564352151)) (node (lf 2007269) (lf 118758396592166) (lf 2007269) (lf 2007269))) (node (node (lf 85232590957989897410068490) (lf 1026926277485690944) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 32439015923739) (lf 9371927874227233570870) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701903) (lf 1130494776270176282) (lf 69825498701903) (lf 69825498701903)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 3244363) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 981868287690752024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1026937276964839618) (lf 8265123235300205346880) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805324288199) (lf 138001460625470) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433735) (lf 3424627) (lf 1433735) (lf 1433735)) (node (lf 95668988559498) (lf 112161729380396) (lf 95668988559498) (lf 95668988559498)) (node (lf 13893198023) (lf 9150593979034708475980) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735759) (lf 118757188632596) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 30238247673875) (lf 864791188308672519) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766673) (lf 8855419039062914973748) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568620961942) (lf 1130525561388253192) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 17114783927) (lf 8191264192615101841456) (lf 17114783927) (lf 17114783927))) (node (node (lf 1302559) (lf 15301927012) (lf 1302559) (lf 1302559)) (node (lf 69823216705583) (lf 981890277923356730) (lf 69823216705583) (lf 69823216705583)) (node (lf 17114587355) (lf 1130500274231050272) (lf 17114587355) (lf 17114587355)) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3539285) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565637) (lf 7822338305145354944536) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979639883) (lf 126457528238156) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 1130531063375659082) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 3408255) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577741) (lf 1026915280154820652) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728595) (lf 9372062998708729348180) (lf 1728595) (lf 1728595)) (node (lf 1657386792662138928) (lf 8781650060673777647638) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 13745439023113) (lf 112155286781963) (lf 13745439023113) (lf 13745439023113)) (node (lf 819754100241744018) (lf 1080963973643714614) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136904298930389) (lf 1130525561656688652) (lf 136904298930389) (lf 136904298930389)) (node (lf 2056413) (lf 14898937936) (lf 2056413) (lf 2056413))) (node (node (lf 12819095707) (lf 981896878281670732) (lf 12819095707) (lf 12819095707)) (node (lf 1144019871287656622) (lf 16643981370) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1013431976714764448) (lf 137999715794980) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p43783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd1c37b90d7055a3952006c09505ce03c4006510da01239ca885c12f216a41cc71151098fe6058a883c10f022a424c6e051059b9640246e6510380fa00140b150eda1da0332880c0f1009643f605183430f9e435647b8828825f435419880992196395c3bc812f03be081c10181ff03f210741ff8391054a36a487e8e36a1ff43e406650fda1d2435a87ad0f5019943ee47287f298d71de46398c6f0d8e31aa87cc7f321ef23943ee50d79aa201b418a80f71bc2371486b8183022a43d63ef88c79ff2058a097c331219a435404c90cb00ee395c3bc8403080e03a4204841d0746072409782e1118d43b63f0834921cb1ecc41748c789921df43bd90ed017a031c87290e70686209c3d288c721e61394270870d21ea07a46d98db10df21a6c61a81b51a2143d66e78dcd1b961be434d86d3054e18f46ea50f3a1e2374c0f88d9ca1e307a40f68db6a1db43b471b50ef801211b2876d0e90992003415290e2801b0c543bd834320d2209c006806d00e21e946d28daf1042402416790eb8d3636c2874c093012a3702871c0ff01ee356a097c24300be02643be87330e621cbc39080bb039a0e2c09782831fee0a9c229862ea1ab0cc404c90cb00ee395c3bc90d50806101c20483a3219a107407481c921c6388c6d48e371b8a0c6c0f48093099201b483480ff1c9d439e6e181e91b4d43966e081e91b49438e71b90e19bee0b8c71150df91ea1fba86acdf721aa38da84dc06d21354376036804501ea060c86dc07d21b30334831d0630f81435672b83310132432c71181f90406081c0ef82e321aa03ec07f8de8a1ab0c6c04a90d5104e1e943ec90d79b52394c03684dd0199435618d834721a71be472748039196200a868c3ff219f101c0fc841ca19b1de4068810320a9432e12582dea19318e423850c7a15e201a862c391081242e2861d00506854306188806f0ef2033483487dd08121eb41ff881907220a2a85fd06f217b10241c883fea1770cc41d750b98686401414550b791ee1ffa85ac77d060e0c2c04e832d216142ce18590b1848a0b7a7eec49f0ef61de480484b31cee39b47448071099a10848568e9109c2179c2f48fdca15f23d442750ad899a01c40f690ab819a1f743d6885308d542a63ff90a791ee1f6a852c1f90ef2428e1938413080542864038214a12f04540369096a13f1de420180e90812132410980cd213b418c40350598e661c9c03a8077075e416284dc1152133033484bc7dd212b1eb43f98164a12707fc8265091823a05e2847c06f0306058c846c28b21171fd4465881aa113058c03e90878fde23d43e050859012420e47b87e6a10323f446d5073813a41ca83fc05520fb06640464ff3813e3fca83dc7f704820a2c3d9881ca0f340242b0507791fe22fe47c88bea0eb207406687b30fc141b63bd906ca0e70cb416d5071813641b2062c0c7018a41be120828aa0db04940e25061a0c23a22835c229011941a61a19067819a4196413906391ea1f62830c77b01fe0d0c41387a50fb2033426584cd20b5417e158841ca0bb1dec26c84d520b739dc8048e80a0b31de406e80df080d415e3bc88d581a2034c20347b98f72235282ac41d0805414e080808ca0a31d1c3c68fb10ed1413e13b8388a09b1dec825c09b038941262ad855d09ca3f3a7dac7471f691006398872708f213942ad43ff8802038c1ff50478ef20cd437880e5080541163be883b86ce1c423dec6d90f351dce3de883a849f1d042ba8772849b0934127873aa02716e480950438a461eee43e876d0f7623c2820d02b0f7f1efc47d503f82e20eba81ec7470f1d40ee474883191f220c281cc74320711efe3df88e70ed940e61ba838aa06f2b4c1e18abca06b1d6480f50338e7a1a5c3b850318e8e1db2817cff5007940b643c8522a0531cf42848575205140ae3a7878ea053055c299483791fa20da813c227204b052c0eb50238e8214242bb85b7029614ca810c4750875407e39e877291bf237c38e487991da21e280ec7790ea61e6a80dc875111323f44445019911223f44735017846218121abc36b06ae03a2381c7030f09405601b80390c31404e11680af03b10b5e19682d6a0230cac16c500f8a02141c224801d108a23d43d1500d91d623b444f500b804600e42304fd588623f52804c09f09be10c424e43898e860e22803c347200b205447a8826a0071de43c2500180f21d8423c419f80e6041c0cf808c9fff00240028001099a11ac7fec1651ff721547fcc8cb0fe9195623c86550cbe1cea7fbc0db01c200f27fac24704921cea2acc7610ab201e426f84789fe7138424e4ff189d203a27f7c5b109853fb639487350ab53fae26584fa9fd3041c03981a501193f9e0d08582912723d44494fe58b62131a3bbc73d0eed3f8e39e87530ee53f863bc8c369fbf042c1b64fdd88d63f6e27b8fd9909e3f5e47a88689fab027c26f84948abf157c39585589fa735642c48d5e9fa31d0c13b86369f9f01e421484789f9b144c28a87390e460e247e5c28104da00f27e4c74b0ad61db27e3c6b10e621c8c7e2c5b90f093f0e19782da9f8311f43514fbf8ed6188c7dec8e9115323e44544fbb8e721cac14e83ae9f7311f42c94fb78e8e19cc33b86790d6a3ed63b58fb38f1a3ec64738faf91fa23ea7d6c74b0ed91af6286850f00791aee35d86bd01993eae125832b0541) (q (ReplayFast.packedGroup 6 0x1dfc3be877b0ef21a6c1688dbf0c96372c2a98dd3077e1c346888d390b7a347c2a485fc877f1be46e742d19cae1bdc10183411c6e04bc1e783bf05a1190e07f8e1685a32c14874869b1a26386c2a98e130c8618f48918e1d0d36135c18a877d0ef22bdc17283bb05a22b0461b87a5060a09bc35f8827165e0f241a24af78efa1dec583825705c60c1457b4d138efa1dec3bc85891a2a1afc3868d1085a31f6441082cf05a208fc0da8df1019a0acc07b8d4a877f395c37b8203160a43a41a08e3705ca0efa684c7d9104203340da82d2960f1df43bd87791a2a1afc688870b0d2e1a4c6898d090c4640f4324cfaf114d191673885531d09162e6bc85531afd0efe31f86450c920904037869b062a1df43bd8779059e208441187a50f52209c40b906f07220ffc20483450d7e2c2c68a8fe1060a09cc2c583bf04ae34a43118a178e3a420445349318776306237bc203160a43a41a08e571c6e0c54097877b0ef2381c6e0806f0c9638a48048553142e38ac71884d703da162406687d90fb61f743d287a90f5a209c42e88190dee0a2c1c883ff08120d2c35f86b71a291bde3bd864b1c52402471584d70efa1de400d84890d6e1b1c3868d168683080c5828e571c6e0c54097877b0dee40242a983411192381c7188dc11c5613744984a1780ea03ac07d80f701e237746a6907f1ae124c610185531c6216240f6809700de2c1449880cd01d603dc89e8d4c9263025c03787db0fba1ea43d687ff10320a3400b81ba9193027419682db05be44bc13182b9216a080c03a877d0ef2015408082b3011a0c140cc832d20a90d0610186f70aa62c1472b8e37062a04bc1a088c90d36285c6df89311c35285e04a806f04824464167881711ee208a498ce57025e38dc37b82030682232434d84d70586025418a877d0ef61cbc39381ed0b12285c6858af70cde0c1415990e3019a1f743d68e0d10324462464c0950406154c3bd9009160a01d46e68e151cfa07b412084dd218203ac07d80f701e2379c6ac907f1af50d0604a85530ef64024582831511921be41a089311b9a385473e81ed00de446426e9074946b43dc40c49318ef61a6c742893100de2c1c50b493189ae3a1404a89310f5a206488c8e16946308c420e49318fba03340f68dce9193154c58283151262135c34d86d311921eb440c8a311c3601bc88c4a318efa1dec51a870b0d1a28c46958d0a946b1dec51a8d111a574464583c5891b7d24c604a85530ef6402458283151b9a385473e806f223213740f688190f5a1f7406680ff1cf11bde71b913105ca44c409791230e4e1cbc33b8203160a395c71b83150efa1bdc6df9119102a1e94413870d1b9e03fc37c91248def1df489882c312620c145838095025e448c393872f0cee395c71b83150ef61de4386911f227634ac37c86f7227e385c7388e870482446426d82b3102e438c3d490c1104606d416791218d72343a695c09904062c1418a877b0ef234ac6868c2f1a6602b489e80b90d9a438c24c80e7224144ee04a877b1cf244dc70a80ff0df209048608d0d036a30ba88fc69b077630b2498c12f0e4e1cbc33b8e570efa1c344984b079c6e2c1c07f80f11af92c1e898812f04062c1471b911f1cad24c63bc8b03160e1ae44985131825e448c72b8e37062a44ec8978e071c52353426d80f7226244e46b8514583c2033405291438fb223d43e65131a27644c28a0c061017544be04e832d05b644bc85a513b840601d43bc913b013a0cb416d82df080642d40128101011a066420e513f8ef230cc35c8c2ca27b01d43bf913d011a06640ca81d6a27b1dfc02a805703b544ee72b812f0e4e1cbc33b8e370efa1c3471686f9197d44e602090ef01020a343e0801b0f4a213c236513789ae136c737513590b21ede06687b70fc543be40a881d0f4a1ecc3e0885721dd44c6097912f22461c9c397867704062c1472b91311c6d44ce3ee80cca2631df4386912ca25f026419682db05f20ada896d0e3062a1dec8748dc11c5238b46a684db0df2343461781b5225703343ec87dd0f4a1eb43e0885321df43bc040512991ca214a890c203160a1de4201840708120e441a588270f4a1f6440a80cd05224482893c81d1132215a88fd1230e4e1cbc33b877d0e1a447a892cd2b185e0b241a3512380de01c4709511f812a0c543bd911f09a21be46958d0d185e0b241a388270f4a1f6440a80cd223244860da8dbea23f385c738911909b620743d9885708dd4476146911b84760b7a88cc2410519445e3259110a22b03e471f51138ef21ccc39383af083a0ffa888c42508e1443e325846ca21700dc16f510180de0a2c837823b1c42439e19682de9cab026472a90e721af07246ef506d8462179a72ac1e103c6370c8368da69bff38f48048e3a833f015c0cf4b0d8d3610942c48488960b026c836492b8c9611ba097ce570ef20cc409790b5221624ac0ef8403080e0a7471b8409063602546ba82e70efa1c3449886f90dee3a1c15391011bfd24c63bc8b05161a2c22495ce57221604bc85a9073066201dc3bc8e5503f2100c20383a3053a38dc6ba84090ef61de4173800d0992134426e892b01d208dc2f38e8492571de4498892b0d8e249a586c6c7161939561988779083a0ffc20183910746081c0ff8e37063602546ba82e701e2394c6d484dd00da03343ec87a5104e) (ReplayFast.packedGroup 6 0x1de43be917d1b8e2bfc1ae8359230a461c1ea8d39075634be15182ab053a37543188d2f0cf634a28c3d17b22fa371c57f8359230a0d3c1ae87330e4e461c14e83aaa30f1de437488171bad2bfe8be8dc722f61c84399872f0e4e1de43be8b0b07aa0f7456b8aad06ce2c241d582a305560a746ea8631160619ec57f51858ef246141e883dd18e146163bc8bd307aa2e4a8becb0522f61ccc3938779075a45f41ac8b0b230a2ab28bec7330e4e0eb48bd877922fa2e4c638918587ba39228bec7330e4e0eb48bd87791c920f541e88bd2a2f71ccc3938fe115820d641a78be722f6371458283ad22f9460e337867309ce1bb28bdc779080607fc6e251738e661c9c3bc83c71fc245cc8bd91651b8a2c148b681ff08060ebc1b3829d186a30b43749044a2f745cc1e3917b1b8946061ec8b7ca2ff0a8c1d5517b9fc21ccc3938b05075a2df48bf917b17cd45fe4ca89990ef630647f0877f0efa10641a9836706ca07d461a81c901d208c460f85bd1ca613842618e4f09de301a8b9c3c722e637145828fe10e661c9c20b83ad17ce45f65be917b87b239228bcc231083545de37986e8a2e745cc6e2517584060eba8b9c2e120e640f471b5171a17e39728b7ce5d09ae399a8b4c09b22d145b63bc916522d707fc203516985ba0b6c01b80e320993efe33e8fbe960b07f458251678082010c6bb81cb1b21459619a9163864e0032822c6bf1cad40f60ff8b050e661c9c3bc8339001a0cd42038403075e0a7420e86e90392411415390809acb060c0bf8d850392359247dc8fd11f640f23f3c7e711ee1f0a8b0cdc10d3637327e9cfd31a89457e277847d1cf145763bc877d09d2438e38886eca1a30454168482f86721de4006833521a241cc1a28339001a0cd482c87330e4e1de41c883af0406100c204841d105e139c378865b057e0ae4083886183320164046482f960a43a48ac9123105e03ac05f80f101fe38b48ad80db09c613a48718e171afa373c7428e791ce241bc02a80bb084a162440e849f11322184241515b8e5e1c9c3bc86f10dda1a343395159861e0c44703482fa2462c141a1882b11ca2064417915920de38328acd1231c0e38a4148828b0c8208f471982b31be520be1a1882b11ca20643e2912321d220bc837828b1a9a441e0038080905f0d0c417889910e2448c3bc8dbf1c26441c37986ed099213a483481ed1c35441e70b877b0ef2133436484fd03da17a470d90ed89d2179a1a2c339001a0cd43bc9159081210740fc840707220a741d186e90de21bcc82284e709d20a9c15690e3068a0d3441588e50f561fcc883830f21d9441e0368e31220e07c40b550ed80da0cd43bc86f109d2139c271809521da43cc0f890931ce6357c7008e7d021e08fc022842500390d168718da5061e0d146d7882b1b42350c03888e5008a1f1404051598ef20ffc14e9046a2af03948aac6f10dda454e34687108c87136426a8642a2a3047c8494d879b0e05f46d050ed8ef21ba437886f3099243b28a7c339001945366f381e31b610d061a08d9d03c2367a463c1df1bba07840f18dc1160a3692367c8c700de1f7c40d80cd0d9e0a4a88fc8f51041420688f90811ae1452e0c1807ca2931dec71590091c51430604e832d05b60b7c170823b2181451e51a906ea27736946c58d4d226305fc0b1512f81ee03c469f511f85de0b9c6f951139016415647287c49ceb1dec6ac90091aad342603790548f671a6c70a47ad8306084a3d2c77b09ae136c321ce152012384a168c06d1a1100360978e571c6e0b4400687ad1c2a1dec8048e1309b6368c0368643062a1de43998727075e444c1ff81f911921024073832d1cea381c04a80cd0fb2385c3d286f9104e0d2a3d6c2d11cae38dc18a812f0ef601bc88988c901b2039c196911f2012127401c841f21261eb46d78da509b6192c88c881d0f66215c23647ada1d21dec804806f062a388c7258dc50482136c32581e9051a20643d687dd1c9e449607f80cca23f003472650f781ca101a85fc77b20db40247384c6b81f603dc6a348178ef231a463586bf18e11ea6120806f0ef20b3c41088230f4a1ea44138817217e0d0a684c0cd0fba1eb43f9816a8683078c0f48dba801b0b446d4812f05a2444c46480e703f21de43938733075e0ffc00681f10ef61de48368e52801b04bc168911311920cb43bc87270e660ebc1ff84091cae135c71b8e23001a35d40e48dc51cae04bc168911311920cb4711869b0682135c04b8e37062a1df43868e4f01fe1be4684508185c635b2833c77917a62f4435f8bcaa0ab010c03e4e758ef61de40f8906d1c3523263bc87330e4e07e41d7840685a304bc46482d09a2738543258e6e85a30b441a046f791ee1f3a364d067068d0d060978e0c85a3395c0978203160a0d041688af70dee43a43bd86c920123932364ce570c9609040378e37062a1de468986c9059e208441187a50f52209c40b906f07220ffc20483451a571be473846c99cae192c36486b70d8e38dc3be877b0ef21c347388d17187203fc0da90c09a27395c325863f1cea38dc18a877d0ef20b8c6fd82b30e1a39c487184d10df2342436382c918713426120806f0ef61de46888c351a1206d43d280cd104e1f741a587ad081220641ff8b07872241ba57bc77b1b7e373432590091b950b4637b8203160a0d0471b812f1cae))) (q (ReplayFast.packedGroup 6 0x3d4066518d881e0d2a8c4c201160a1dec393873120f143261c880e501c6037406b806b0ef64624864918d04860a84726863920121274725841f08d9463607280d700d61dec6fe9009093a37ec86ec41f08d5432603581ff0722462486491a721ba388a864c0e501c6037406b877b1cba402424e8e5b0076107c86482a0a1bb025488d81f503be0c6486e8de0a313469c0d9834523121a6c7115189872201ac8c4918d0c72444472b86691c95463607280e301ba1de415086f1048638128c4c097234e446c0fa81ff03be03940718779231a1bc404b91a700d618e488886691cb637948c48e28a31b399c6f78e3523130c6486e511b960a36a2845c5ef09f91aee0fa820103fe2c140ef80e300d6472c35d8d9f1b5636dc07a831d239e422c8e880cd0fba239440c80e301ae41bc145911b1b49422e58281ff0d7636ac18e81f51b3e03d48e587330e4e0a141d981b3068a01ac20d8da7081e25848bd46bb83ea01ec35d908b01ea31ac6ef508ba39607d41008b0503be01ac8ed831d12ea46240c18d851bd6072c6b580912112207444c918ca113038c06b906f0516446c6ee497580d6422c44c881d0516005c00390888d77472c0fa820103be038c06b806b23b60c744ba86bb1bd6060c8458899103a41bc1459103a23638c2845c06b0f921fdc8814975a3b60c748e581f503be038c03580f501da35ac0e591b91b0a37740bf811120de422c0b146bba3b60c748e581df01ca038c03587790d76232c3ef881b05160a440098639019a1bc43d6c4dd20b91aee8ed831d23962c140ff87330e4e0a141d981b3068a07d40ef80e501c601ac3bc87ad23aa47744ba91df06ba1bb45ea8def0d6e1aec51aca350521477e3bc8b8322d22abc1648ddca3bb472c58281ff0e661c9c14283b303ea08043bf85bd0c022e823d6c80d23b6472c58281ff0e661c9c14283b303ea0394071877b0ef22efc8ec878917161eb41b386ed1bdd476e8e581ff03ea077c03591671bc603d40c1807d0f8223d43f781689bdb37b43838deea3b31dec3bc8bbf07aa2dd28ebcde7201237928eac7f503be474e035818302d10fae06683eb0fbe232c41f47ad83be1eb28e5d1cb23a54276066909d0431474e0d9834503ea07fc582806b0ef2367c6d580f5063a474c20d91c9081e45ec4bb83dd138d45ee58281f51b3e07fc6d5840f040236dc8e781df01c61de406690690fb20b8447a9169104e36941a582c90de645ec5f651d3960a08046db91cf03fe36ac18e81f51b3e03d40ef80e501c6035c035877b23a203343ec88f50f9a474c6b38041014a127c24c8db1094636ca8e9cb05040236dc8e781ff1b560c740fa8d9f01ea077c03580e323a203343ec88f50f82072c6c18043031201f28e8c095012236948dc8d66a39f1dec26a84d91b6240246d751cb83ea07fc071806b072a459c6f180f5030601f43e087c311ea23dc3ec87ef0f9e472c0618311062e38e4712916923720b840518d76a39707fc0fa8de30306077c03591cb1b2204440b251cd89aa03328e5c1ff03ea378c07a82011cc6077c03581cb1aee0244066917189aa133c26c9170a39338e41ca8da6a38f1de4193916aa38b2c245f350a7803a033485387a6a38737d471091c1813a42c28dfd1bf1bad0bce12282f2a37f0ef471a484991ca21228dec245060d46ee4208858a373026417a82daa36f1c1c37651b5a28603328d9c7db019946c61de90a9819a42a40dc51af819a13f47eb87d8a35b03d40768ddb039235ba8d5c113022236fc5828da2a35338841de8e38a34f027419542f3813a0bcc16e518982fe46228d2d1130425460e39787270ef2460a8d1c3bd0371467e03580ed233d46860bf8d8ea33f028c03f919da0aa1f428cdc11502c546661938402a32f02541664b2f87920f0c5975195831a061c6c1519386460b7a8c8c3c507922f9a8c7cb050e661c9c0d39151075946363f080cd099e135426c90bf1bcd20f647c883ca31701ac07a81e30426058c87d880a9acb1dfc826811f03ba02845828d651b0646260c48d9ea30f21cc8c2c8410fad46068528dc28f6f1edc439432b84960cac16f517d91321ec28bdcb050ef2039410086ed1b6e1e246dc51738e4e1cc42b0819b0aad418e831807ea2db01540ee51558a0215a482150cda01a17d2865c7470ed5222e47c888a91d723b447550459b8e2c146d54b039b522bfe5828dc490ef23e443b434595fe0d145818dc4a00f127472e4fe189d234e627385609a5f1de43be915496072c0c7244b0b85be3892581cb0516162c0c399872707592c2e3998727075a2c26204918523023f82581c417230a2f9a3d4c06f20de0a2c88d8dc0868b2bfc8b9877922ca00345818dc3068a36fc03783110f520ffc2019047072203940fc86390dda36ec14886f301f6401a3d4caff22e62c0c6e183451b7e0c44037882f216a026400691650ef2102482c90cd083a07e420380e90722138c6e68dcf012e03fc3d483431b8220ac16f88e5047620641454345905e42d404c916521960d12581d1650e661c9c04d8b0522da424c01b83af05be0d1471b4affa2e61ccc393877915fe45945858dc5160a45b40ff8403075e0d641b3829d16121ba48228b0296172bfc8b287210e661cbc39387790efa2c2c1ae83591a720ffc20181ff040634bc1d74affa2f61c84399872f0e4e) (q (ReplayFast.packedGroup 6 0x383487191f9072a05743998727079e0ecc8ed831d00d603dc90383eb23da418474851ed872a47b48ed506181260c743bd877920c238c41de8b75170647c45be506183be039407180d70ef60b7c16d803b05c2127483484d71cf90fae035831d072a03dc90391db01260a8c0ef80e301ae2dbc830878909ba0faa830d061237e0b8416d520781ca038c3bc86f10dda18e437991ffa3fe0a428edc31d0546038c06b91db0f52207444c87e10f920a8c0ef806b1b9e03e426780cd00060202902c0e316de0ef48e18e2305e637da8fcd1f91c91480e34d8e24902f0c7c03580f7019a1f643ee88f511ca209c40c834b051a1bcc35b8639102d480618880e501c61de437886ed0c721bcc14691ffa00a0d2a8fcc0e302ba0a3c4648de0a3ef0b7c6ee51eb8d6a0032871c28f02ba0a8c07190e323e647ac6e388c91b7547ce0fd82071bc547ae071815d051e438c8f984091c1a039406b877923d647e48ff8311062e0c7c8fb91c8a3ff2c2c08a809303be0394071806b0ef61de472f80f9099e03343ed87dd11ee23943ff8819051a18e43788e670c96396c8048e5d0b1206ea8fec8f911bb237438e51f9961604540ef806b23f247ee8fa828aa3f3039407180d70ef20c4418b831f1c7247de7128e6723ee0b6a8f5ce0d051e057407280e30ef223241ff839123d60c4418b831f1bbe37746f7907323ef0d7437651f5903a22643fb816aa3e7398c4648deaa1c738340ae87330e4e0f3c1d990e2a3e3077c07280e30ef647c4148881d11321f84066847f0d9a39f4748900922b547c607280e30ef218e436386f11d2147b61ca831d23d947be12083bd05c20b328f6c1fb23d704540ef806b02d61fd4465881b2111476e6e981fb1b75438e1ca90e2a3b30f545b750e38ef242565b783d517592e2e3bd877923b20f441ec8c1c87a71dec3bc8b8b18c60f745ef428f87a638343bc828f07220ffc10590950839425e08a8164a12b081c0c180f50546077c0358dc51ca6045484a8df723b620b284ac2a31b8a024c0c180f503be01ac1798e23212e0c5c06684cf09aa136485f8e4c905b01ac87143d387a6060c151882d23d642546e351eb83be20b48f5818301ea0c744ba51eb905a0a8c1e981831b7e425608a918a87cf0ef41f3482d87a642544168e0ea3d34154415482da3d235bc1518dbf07a6060c07a81df01c6035c0358213235620341ed83bd1196381c41682db23720b841a18e08a3d30a8c6df809307a6060c07a81df01c6035c0358213235620341de88cb1c0e1f4c8eac2db05c241728d5c115012646aa84ac2a3030603d40ef806b072a371c08a909504250f4e20483d323aa38328f3d0d90109477e1518dc7022a060c07a81df00d601fc8edc7c111ea1fbc0b24b0b81c6035c11d82411615425684a880aa3ab0a8c3bc839107fe0e546e381150306077c03581650fde23d43e08183239703d48d6c06b010946ae0dc911ba12a2002871c04500f9417602080a29c2318e437846bb9c6a0bcc70243d387a60a3e3bf820b05460764035818303be1aec8cd87ef11ea1f043fa88cb1036060c07a81df01ca038c035877912ea01f41888317063e001c02291c3051e46e431c86f11c691aee0c180f50546077c071897506220c5c6e191b91b810f4e3bf820b054607640c180f502ba077c07280d700d61dec6df8093022a466c3f787f50fe623d446588e50f821f7c40081b903760f4c70a849909663844023807e87a7024c0ef87330e4e162470d82070766383c58483d308fe0332151c1df01ca038c06b877b03fe08040fa86bb22360a8c82e91ad1c1e386c6ed90c921c6381c8b482df05c200ec24e8e15012e46ac2078e0923aa46e44658d6f0fa6028a8d5c183219246b4109918b101a46ac4658d890fa6072c884c0a31add41761008b0501ca038c3bc91a7239641e482e9108a0f31dec3938731012a025c83c8e2aa213469c151911b03ea08040ff8b0503be01ac8ed8e251bba03d40c191df019a1f748f388e5000a44228efd1a701ca038c39387790e620c848ef8e34a3cf446c0fa91a71bba060c07a9062a3b7446c0fa91db23c3060c6f051dba3b60a8c88d81ff03be01ac8f0800522ce058c18c90fea3cb01ac86d51e386320c3c71c51e1840207fc58281df01ca038c03587270ef21cc48ed9063019a0c6418d8e6723bf1bc43348560a0c701ac83151dd9ad6072c6c251db83ea474607a91cf81f237a28e5c2011ca50a8e10082a31ca5452e07280e30ef2134c26b8e731d220f5e33486f08547446c35d81f503fe077c07280e301ae01ac3bd82a3235a383c6ed81830c8643248718e0722d20b7c170803b093a385404b83d711ee1f3c0518d6f23723824207831320d10f5e3ed8809019a0f5c10950e38d764324321911b03ea376c0c181ff1c1e46b40ef806b012a0c6486d50c98082010c6b781cb1b11190e3bd86428547039407187790546417626e84cf09b2417437886691ce10a8e88d81f503fe01ac864884f11ea1f04151804521c6452c6f150e385460114864884f11ea1f048d3911b03ea01ac8718ddd229703d48a55189864238d2871d0c910a623943ee81f503be02548e542a3a192214c47287dd234e07d40ff81df1c460a8c04a91cb1bf10a8e8d38e2303660d1407280e30ef21df415182a72312393434d90e31cad472e03583191bc2) (ReplayFast.packedGroup 6 0x46bc37686f3211638b418c9200a35f1dec436887311ca210442987e308da033420f84250632127471550078bde46ba7fec2a31b8a3ff472481f91bc13ff6072877901c61bc431c81df00d6401c2dd82070c86060c08a91df1ffa11b28efc00923bd401e72980e50ef2038c37686f30de218e40ef806b200e080c6d481152419401e07280d70ef6397c2f784fd10da2394429846d083e1094803520fa0aa21b2906c06b030605947fd846ea4171a6c169801703710f5e3bc83d6a4130c641de8019003606fc24082d2a40301ac89551f7a26a11ba830c4d70ef6418426e84db03f6318a8edd0091cf946de1c882d0a3171ae472b51378306462a881c1832335380e89b8e7709a63a02321ce63040a36aa206c7d901990fae8f183131c490a3e8ed81f7051e376c07a82a31b7e024c8db81df00d60fac70d8643019a1f6447a886901ca1de4071840d0dda1bcc8458e16851f46dc07280e30ef21034378863923b607dc1f582a301ae01ac1478e031ba637ac04980f52206481c721840f240208ec12091f6a40f03943bc80e30de21dec397872721c619cc7429009099639f2881c1df019a1f74472881901c6035c83a9119220547de16f8e309c0746dc07280e30ef21034378863923b607dc15181df01ae01ac3bd8e031b7603d488291d705be00ec11d849d20ea025c6e651d7a1d237048e7c24120e944163bd84d509b24412701d1b701ca038c3bc840d0de218e48ed81f703be01ac3bd80931c0645c48e7907509aa13648eb517181c6035c11d824123ed380e04991b701ca038c3bc840d0de218e40ef80d700d61dec397872701ea380c33c867308d240248b8823b002e090416f914909aa162406687db11ee1ffc0dd5171a0ea133c832c4d51cf1380e07a8093051e46dc07280e30ef21034378863903be01ac701823d20ea133c90390e31d0d380e07a8093051e46dc072877901c6103437686f323b607dc1f581df00d6380c9039171019a103c832834aa40f039407187790de2035c26a84d923e2103c900823b04820b7c8a451f19c8a196c71d517185461034903809323b607dc35a80e50ef2038c37691f1236e077c03587b722e1481e6e190e31ba947c66f68ddea2e303943bc80e3081a1bb437991db03ee0fac701908b1c7d380e072877901c61bc43bf877b0e5e1c9c87186731c061804743900905e617bc73f8e330b122c2e1de8c14851f46dc07280e30ef21034378863923b607dc10183eb051e077c03590451bc62c2c731809301ea45c483a51b781ca1de4071840d0dda476c10180d7236e0c7418883171c4a443471c51b781ca1de4071840d0dda476c10180d71c1e0c641898e071c1244361ae82da881b476c101840d138f271c18f83211c1d271e70f831d1ccd10362068e56902f0d9c20d440da3e2476c10183eb05461dec2068e1b1cc6374c40b8e31077a271c26b84db18c7443473e49c7902e38c412082a31ba6024c0ef80e501ae01ac3bd80cd0fb61f7447b88e51046214c169869b1cfa402424e8e73083e443a40bc2a31ba6024c0ef80e501c6037406b806b0ef60b7c01d823b093a39f426b90750c72192c23c8e72881b47c48ed81f70406077c035877b0ef21374903841b081a271c04980cd0fba239442991b7102e376c7078e151c121e246314817902e080c0fb841b01c6035c3bd8779047608f458582df23861e246ee8e2b18c7103c2c48c62902f13740ef806b012603343ef88cb112e1f7447288190fb223d4413820303ee106c83a828b0722482c3c49209102e379c2c48b8aa41713740ef80e301ae39747128e390b120b6c17083470d7e172a904c789102e103c9048b8a902f024c26e877b0ef2318c40b92098b1238f24e3d1db040607dc20d84dd0546077c07180d70ef236fc6e38dbb1b8637043c4840f05be271c11d8816881b476c10181f7240e106c26e82a303be02542068dbf1b8e36ec6e18241081e205a903c4dd23e20a8c0ef80e501ae01ac3bd9207068a36fc90490e91b824584066869b201212743ee8af71b96107c472885308d9482615181df01ca038c06e80d700d60b7c8dc803b047635a404890750c72192c23c8dcaa40f13748f881df00d6024c06687dd11ca214c20691b70fbe232c44b87d911ea1f348ed820301c6035c9048789240e162471582db23720b8482e8d7aa413024c07180d71c4a0b6c8dc82e120ba35da903c1df0b9548161db8c1ca36f039407180d700d61dec23d849d0076107c16f8e07221e4522206c4dd23e2077c0358093019a1f7c465883f23b607dc101877b0e5e1c9c20690090cee46da8fdc64b223146de06b80e50ef6476c10181f709ba077c0358093019a1f7c465883f081a127420f90090fba239442991b71bb6443c6f251b787d6476c0fb877f0c02035c3bd80e5040613740ef806b012603343ef88cb107e103424c849f0fb223d44348779236e1e241de8c33184617bc85f91ed8c96385a8dbce5f0bde13da206c1df0ef647b420691b71cb910363c483bd081a0fa28f6c77b23da378a8fcc69b183147c68ed81f723a147b66f383bd0d36162460c5075a0ea0a328edc28f1b5146de2c489318d3624c2871c0e501c61de48db43eb851e08146d4428f8e661c9c0ae828f1c1a47e41e783b307d60e548ed8115063a077c0359205047a47ea830c77b09ae136c8eb43eb851e)))) (q (q (ReplayFast.packedGroup 6 0x1ffc47b87db019a468c8b783bd183a30647fe86cd1bdd48860dd81bd022a0ef46d551ab81c6039414783db040e190c15191a721d2077c03592212356033291ec4d1217d48d66d58db124121222909c0e301ca0a3c73383d72235399e14791a71cce484c72b831b1c45399e909828f07b6452c0db82a3234e43a40ef806b019a399c1018e5705460a3c8d390e903be01ac06687db11ee21740db877b247a49048049235003204542448db0a46b3784151828f234e43a40ef806b019a1f7447287f3246949061ed8e4aa47b0a3c91dd1a71c45399e3ed88f710ba1ffc87481df0ef606f40dd801924760ef472d8e672012122472e523b8fbe232c44b8e251bba38c471a87890b8e17bc71652398fc603320dbc3db05460a3c8d390e903be0394071806b0ef606dc0fb81f903f636b43218b0d22960ef406687db11ee1ffc725900921d742f408a81b8a17b36dc2c48db0a0c33a442c4905a836f0f6c14781df01ca038c3bd90bd040e081432181b721d6446c80483d722de0ef48d18ffd20c1468e6dc84d71b613ff60358ffca237081410383db05460a3c8d390e903be01ac6f28daf234604540c1911aa1d7469c71483d72441190e32183190636396c1eb8e668c87469c7128e2907ae46220dbd0bd040a081c1ed82a3051e469c87481df01ca038c035877b019a1f6c47b87ff1046468c80483d7235606dc0dc8017022a0b4c8758db8836f42f48d587dd11ca1fcc10385bb03be06dc1de86431bc546ae3ee88e50fe61f6447a8807040e0a3c8d38e25235637728d1cdaf1c52396c08a91a2a0c341846f7523189963a22914c8e50f5548868a484d71c6947ce8c4923ca17b0f6c151828f234e43a40ef806b0ef22c348a591f30412484c72b831b019a1f643ee88f511ca201c3f992211b6e42f46f55221851e469c1ed8b0d054647cc9098e570636452c87481df0ef6162491490091bce48846d8522987b60a8c14791a721d2077c6f28daf2443060c84d5213851e0f6c07280e307ae392a8f9c28f07b6452c8d38b0d054643a40ef806b040636b41de8319019a1f6c47b87ff03720014151828f234e43a40ef91df80d648b28a5c0e501c61dec8ef87ad1ce6452c8ed51df87ae39cc2678e70a0b71dec82d4dad8ef6396c73190090b123972586d1490b1238c21edc2a3051e469c87481df00d60f6c8ef8b0d1bae3704914831b01992c3691083db051e469c3bd9231242636b460c8b0d040e389473392390d363972586cb0d242d36b69189213161a48840ef806b1b5a081c8f98ffd1b5536b69188b0d23be0f6c151828f234e43a40ef806b1cae36b4066831b247648fe08a8da49b5b36b4918cb0d2461484e586922123be0f6c151828f234e43a40ef806b24264904066923f242d490658682a3051e469c87481df0fb623dc3ff81bb022a36a2909cb0d2442477c1ed82a3051e469c87481df00d606dc90980cd247648fe103923d9c4a0c6c733523b851e469c0ef80e501ae01ac3bd8e57063637746d28e310b12488c71587f5093a232c20f885508d5484e91081df0fba23943f98dad0b76081c8f98643a446190a6d6c7dd11ca1fcc3ec88f5100e2c3415181df00d61de41048de11b5a42f60c18213217a466a6d6cb0d01ca035c3bd8db70b1236c424e9213085636b2586d22123be0f6c151828f234e43a40ef806b02ba080c3218e251cce0c6c06687db11ee217491c8b0d1cb948e6151828f234e43a48ef81df00d648841ed8e671c4a0c6c06680e501ae1dec91bc49d242610ac72c5235a44636a22e5c7890b9548ce0fb923183f6485a917c2ab0e114886147846907b60a8c8d390e923be077c0359189019a48a491081f703f64852916c0cd24571f6447a87c1010148a61ed82a301ca035c3bd921f093a484c2158dc8a4430a8c14791a721d2477c0ef806b07b6462406687df1196225c3ee88e50fe61f6447a8807244238d47168ddd245246ac71887890bde171a910c3bd244148a6151828f234e43a48ef81df00d60f6c8c480cd0fba23943f987d911ea21a440380e501ae1dec7168ddd235638c42c485ef1c5613dc913c49f093148960bf8164a44701ac0c18164a4430a8c14791a721d2477c0ef806b07b6462406687db11ee1ffc3ec88f50f82020400281b8a43f0a3c8d382a3243b0d148b08dd689131a6c24451ab85460a3c8d38dc103be01ac1028da50306466c8d583d10425462618c9188a437484c06652198b76485e23492158e4e1cc42b052138fb223d43e0806b2423011c04051df87b6425e26d84cd1d110f6e14791a70546077c03583db09b213347428e2d1b9e07ec10382051bd2397c6d983bd1ffb060c8d543db9ffa03943bc80e30dda1bcc378863905460a3c8d390e903be035c03591af212e477c23790e903be039406b877b0ef2214c42a88e511961f743fa80cd063237746e08e2d03ee13e46d2849f022a12640b58e2b07c60f6c2c48c1ca3bf01ac07281df051e469c15190e901c61de437886391ffa48440fd91df1c61484684b806b01ca077c14791a7054643a407187790de218e47fe8ddd23bf0c64895509780d603940ef828f234e0a8c87480e30ef21bc431c8ffd23be4834429885511ca232c3ee87f5019a0c646e08e31040a36940c19096a41b01ac23751df80d6035c07281df051e469c15190e901c61de437886391ffa) (q (ReplayFast.packedGroup 6 0x30dc3bd90090f5a01ac3be870d18721adc37c846f1c750fa63d6806b019a1f8444c88cd0ef640243bc877d07d21e2461b83ed0d6e48bc61c43ed8dae1bcc92543e98f5a01ac06687df119620fc3ee88e510a61f6447a88690f8201dc3bd90091cee3a2491683ed0722480431c82a1048638140228080866f389c8d583db07d20cdc4d180f701f2397c1938e3e93470f6c8d58e2707d20cdc04f877b01ce127420f830d0f5a07b4049806b019a1f74472885322c60f6c72b806b1b5a443c7074337813e1dec073849d083e0c3439390090e5e19dc16187ad03da024c0358779079e0ef419b89a3019a03e485f8e890f1247b461949a38e4e1cbc33b877913461e246198c370d6e0d5461c49a38fba239442987ad00d611ac73b43e987d2268c8fdc0f501ee03e472f8e3f22e742946f449a39c4e0f6c1f4877b235640244d191730f5a024c0f68e57063601ac06687dd11ca20648fd800d1c1d45ce0068e5a93470f6c3d6809303da389c1f48e57063601ac06687dd11ca206442987d911ea21a4393877b2356402439786770efe1de44d18fdd077630cc61b86b722e6308e72d90a51bca180461151738c96422c70790a51bb53f763bd9009245a392a4d1ce71063606dc03587791c2e397c120864b080e0e4414943e987b61c9c3bd91ab20121cbc33b8e2703da024c3bc83bd0632395c3c48c3307d203e47ee43e98f121de461b87270ef64024397867718661adc61c877d0e1a1eb403580cd0fb21f7c47a88cb10d220fc1f484090f121de43bd89a3013e06dc3bf877d22e6126424e80e924a710ac08284c6a2e71e243bc87270ef64024397867718661eb406a8e4b0c96385c3bc8c370d6e06dc32584fd211617a46ed9173047148b6035809f0ef616f423584f7083e127c24d4e278ef646ac80481b70e4e1de43988e27245a469c712833124a3101c1d18560a45b0f6c7138e570f5a07b40498e23245a0c3419683231b5a383c71c864b01ee4802916ce2307b6395c8d59253245a493618f8e0ca45b1dec04f82df0076126c24f82db05c240243d681ed012649427eece170c9639c2713d1ab013e0f6c3d681ed012601ac3bd8fdd01ce0c3424e842b249a469c1928e271c42011c07b922ca49b46ac04f877b1fba039c24e803b249a496416e511581ee445292cc77b2356027c24e842b09321dfc3be92118172131a736c06b242239b2926c3db249a38d27eed1ab07b6494c7ee9247a34e38b471a87890ef21df41db92570e1a491c71052578ef640243be922f2495494e07b80ed01f238b471f91b91af93f761ed83cf138e1dec8d59009013e1eb40f6809300d603343ec88f50f9a3f7492682db05be00ec929849aa4ab01040535253893e0b84928c06b019a1f6447a87cd015202e46b78d79249f192c900524d8f120f6c393877b2356402439786770ef22c34703864b076e30ca7eec09f012606dc3bd8e3505b60b7c170803b048a126c702849f1fba01140538d80a4971de461b872f0e4e30e415586b70cda30ca924ce810e5e1c9c3bc86771a2630ca923c6f91871308e2f78c22a48b01ac837523f8dce1bcc17286c8a00b0d2c802906ea437132c0359110a42701ac2364815a0de205487791cf91ea18e441392130dd10f6e1ed8e52a2830b848a04e6b80d60cac16f8e1b048a0c741478e009ccf03dc0768d72904302043e088f5104234be17282cc87b734bc19a830d01ce03642c4877b07b636b472e8e5f093a107c73343db9a5e0ccc194830d01ce03642c481ed012601ac3bd877907b648fc8048499093a127c20f842b239e18e437386f3248a38fc7388e6b01ee136490d524583da024c03580f9099e490e06687d911ea490643484f8a39f07b404991cf1c7e39c407b84d92401473e0f6809300d603e42678e67239e384a91fc06b0ef239e471e8e1501f2133c12080cd20ea1f6431c88f50dce209c37982e5068d0f6e697832f01be16240f683daa46717bc4c6508f836e1de420383910efa1c4471e865d061e38544648241211e379a915d05906ad4886267920ca43f006423543db87b64522909c6f3069534be3be91ab013e1dec27184990efe127421584c7005e06dc07481051a5d4746171882ea3571624726514b813a0cbc16f803b0ef6138c24e50ad8de237f631c907487b70f6c26c8589012606dc3bf877b0efa0a8c04f84e30932127401d841f0856131c6fe81031cce03a41978e2c854701ac7158e79013a0cac19780f905450f6e26c8589012606dc3bf877b0efa0f6c04f84e30932127401d841f0856131c6fe8e671c5a0cbc16f4e67812603e48564dfd861a0c4c07482df020a38821edc06b1bce38ac07a809d06560cbc151c2df1c2a091418e8dfd051f0334022922a836f0a8c0db80f91b9e0a3c8a5877b17e50a3e1ed81f9036e03e414783bd1cbd0a3e07180e5051e06dc07c8e672236469c71a83db03f238940fd8e310f12452c3bd87791949452e73381b701f242fc73c83db0b1206dc07c81fb1d09446e1eb8e709ccf48cc1edd1d1036f0a3c15180e501c61dec1ed81b71b9640241eb921e836f0f6c151828f234e43a40ef80e501c601ac0db8e6703ee07e40fd8643229603343ed88f70ffe06ec910923e9ffb0ef40df4e67836e0f6c151828f234e43a40ef80e501c601ac3bd87791cce081c10286432426446c80491ab2442) (ReplayFast.packedGroup 6 0x425c264924b132a39bc2a985411b6239ec0c38a6307ae3a042688e7887af0ccc1eb4a639b620c6492d8e14932b0cdc2009097249613241de84d7099611fc4ca8e890666446a4cac999132a1dec3bc81b70992179c1e787330e4e298c91e8e0324e6387c2a9839507662df2531c3cf0b761ccc3938e710aa615041d98b0917ce106c11a8a6324ee061c741523d8e5e1c9c3bc83290dda1bc4884923c810b0214889d1130431425e200831903d60cdc049806b019a1f6c3ee88f711ca1ffc41187f3212e49e49058e6f0aa636c408a854102ca061c73d5279a12e100418c809303d601ac06687dd11ca1fcc3ec88f510d20cdc9388e8d24fa204493c8fdd1cde154c6d8527d8ef61de40db85e70bd20ccc378927b0cbb19748ae4e8d80d639dc9398541022a05940c38e8ca4f70c943bc911b0dda1bcc27e52798ef60cdc3bc81b724e2179c2f484010632024c0f5806b019a1f7447287f30fb623dc41187d911ea21a41de85bb10220904169847d1fba49cc93a86e70de63fac93bc6451b6549d60358dfca4e739dc2a98db89fbb07ac0498fdca15b01ac3bc90aca4e313942748e76a4df01ac936c0090101482e1de831903d6024c905526b86661bb4378865d0e21425e84b8e4ca4c70ca437686f1247b1c1c339509788020c6404981eb00d603343ee88e510a61f6c47b88230ffe482492f4d2b89d23a22200c1eb066e024c200847b1a5638bc8a590971c8348f482d4e2f88f645242668e2c9a571dec270809f093a10ac20f802f007640241e7806b1c5e0cac8a582df138e0c8c06687d90fba23d447287c110a639b492f8d2b1c2538be3bd8779036e13842f385e9013e127420f8499093e11ec8a4925f109e23d443484f71c591006931840109a2135c73c4401a4c60c840f58337012601ac06687dd11ca214c3f98401234e38ac9308e199c52154c6d281150a8205940c38e2e8803498c19081eb066e48046b6926b066e07ac190809300d603343ee88e50fe61004408c06b1c26154c6d181150a8205940c38e1888030274190806b019a1f7447287f30fb223d441383cf1022037c69585530a8237ec20082dd05c2102c1a144018fba239440c806b007608ec1468639080137ee03591c91c82369c0c381689a5702743ee88e510321f6447a88270f820c840db806b1c7634ac17082dd006e08ec122828b1bf60e441ca882d1b5e05ec0bc4d2b864234ac1a34811813a06dc3bf877b0ef21df416d82df05c200b411d82450616204427285e701d21504081860490231f6447a882710220c8471d8dfb008a09741e48342a4d70c8404981eb00d603343ee88e51032214c23492691c2a344c146801b08e149a6049806b24cf03343ee926591ca417642991629adb0274049806b019a0cdc0db832305e60f6c16d82df05c200b411d8d6d20ba44263bf877b0ef213942f380e90a82042c302505d8fb223d43e680931bf635e402280a29adb024c03580cd0fb223d43e68d6d008a4424702c06b1c0935b63ec88f50f9a024c82e8d6ca4030c8404981eb00d603343ee88e510a638ac70391171c52154c900511780d6445a931c33723563a049188e35013a0cac70f83cf138e07ac049806b019a1f74472885324c239dc2a98fdd1b714986212925f80d611aa916c7dd11ca20643ec88f50f8238d404e832b1c3e0f3c4e381b700d61aec191823d105a0b7c145817b005a00dc1c8839502f236e28d5c1eb012606dc3bd877909d2179c2f4922d234e0ccc1eb86ed1c52496437991ab109e23d443484fd1c5948b60db84e903d64454917922d24b2154c2a091b91c0e38bc6d2925d830e496e1ca8974a4b3492c73784cb1ce1492e26984cd1cf148be189831d1c1148b60db911509d207ac049806b0ef203343ee88e510a620648d5920d1c5244741978e10a41b13a40f580930aa646e470392019fba36928dcc7790efa0cbc37686f10cb61c4288ec06b1c2638a404e832f223946ae03582a322c7109423551158ef61de427485e703d6024c3bf872f0e4e0ca437686f10e0e19cc03c85530a82181408580e9013a38ac7038e2d1b4a0c742658fdd822a3a3e1ca82d09c0b192c83a492b9c0a024c0f583bd1d220c6c3bd90091ce6136c4958e4324023a14713c7790efa1be43868c390d8e30d2495c77b20123a4473984db063601ac06687d911ea1f74472885312561f6c47b882310d23a1471392130c7a0aac7474e278636027c3bd841f0036126c169849f24ae1ae427c492b9d2239cc26d806b1256386a702c0f91d09308e31e8c2c8dab19dc1f4c64b18590f6e19191b8866f394c1ed91ab1c4e0cdc1f486d501ea03e472f9173025d1b5671383db23560cdc1f48e5706361eb40f6809300d603343ec87dd0fc223d4472889910d2214c4668c23025e38e46d68e5f07db48b437c83ed0da9308e1ed87ad012607b471391ab066e0fa472b831b00d603343ee88e510a61f6447a88690776393c3bd90090efe1de47ee8c3718460fb604f806b0ef6483435b84f9093e11ac20f849a87d307b404983bd07d20c9488a83e9064a0c643d6806b019a395c3ee878911ca214c1f643e98ef640241f480f701f23a243c48e3f1c0a03e43bd90091ce203dc71f910f8c7a0aac7434e058e5e1c9c3bc8c3313470aac33643e986321eb403580cd0fba239442983e91cae1e241f6ce4f0ef2))) (q (ReplayFast.packedGroup 6 0xcdc3bc8d6b23d6124c9458331025e19743784493a3e2124c3bd83370ef206dc6b585e7080249fc3bf926b1ce147ae944928523d64a1419b81b71ad649b2942d2890d6a124c200877b1cb64a14804916ea51347c4249877b066e1de40db8d6b0bce100472b92892516385c71f831123fd4a2e20091f11cbd4a263bf882124fe49ae2a08604a3e3124c6b5840123e24a1c72b84d1251204bc71c831524d54a262008d6b066e1dec3bc81b70bce124c8f892871cae13448d380930efe0c949448407214a0e441d1926321a318142a08e291b5e0c6c86852899ad6124c8f892871cae1344321926aa50f0f5c72551f1866e06dc6b591f11cae1344942926d00194a164e3926aa4db1dec3bc85e70efe1ccc3938327214a101c3028545075d47c62498d6b08020cdc3bc877d147649b418686ed0de21c4433c865b23e20c44709526d866e10046b58a3b09261dec8ff8e5b24d640242658e5ca3ff06dc03587790efa0cd420184070dda1bc420483910de61c4431c86790cb647c48ff8e12a4d7124c19b8401012601ac8f3ce5b0aa615046d58e6103d2061c8f34a3b8ef61de40db85e70efe1df4410832900f240242a091090c0a02648528d77098639743f1c4a31395124e6b584011476124c3f1925f025e397a92fc7790efa49aa3f1c493147610043f1800d1cbd1f8e24984691ad61f8a905c0cd0fb21f7447a88e50f82214c936846a8fc710048ad83351cbd124e51d877b066e1de40db8d6b0bce17a4200809300d6133424991a7227e395c0978e251c720c6c37c84fd10da21cc472884110a61f8c23780cd036a389a89fc33324bd124e2668a3b0ef60cdc3bc81b71ad6179c2f48401012601ac9418e571d0644fc0da80cd2496124a89fc72708d21cbc33b920b227d4a0e266806b24be0c3419a832f1c4a383c120928108d6107c21292791cb94a063bc884f10ae23d444c8869103a13f414686f30c721b9a51dca3b1c9d498e0d9877903c20d046f191738746101a51dd173064a06dc3bd83370ef235ac2f38a63234e17a4200809300d6133492f8e571476397471590a5080e0c6c6f38391074607848688db0947701ac6b583370ef61de40db85e70bd245cc192925f1cae1334049842508d6213c42988f511ca21a43ee84fd09ee128c23e8a3b019a06d45fd4a3ba34e1de418d86c51ae228ec0828d80a4bf13343bc86ed0de21bcc926c63924c545ce2348d6b0802024c03588211cae136c926925f23da214c47287dd019a078493f91731bc549fe8528e5ea3db136c234806b23da107c21292791a2611ba93cc77b24e7027c24e525f863e385a8f6c4db00d647b4238524d880211a46b588211cae136c3bd83370ef206dc2f385e9012601ac92f8493249a192c9398e0f0636429406681e11bb549360358d6b066e1dec3bc81b70bce17a423488211cae497c24984db0e4e1cbc33b8093249a44fa939c4690ef6344c325809f093a381c01d9192a27f136c89f926388de3f6427e449389b611a43bd87d90fba23d4472886910a613dc235846f093e107c2498d12a4bf11a46b588211cae136c393872f0cee1dec19b8779036e179c2f4809300d61094235884f10a623d447288690fba13f427b847d24b649360da924d0199496e3798779186e1afc8964d6b866e13947258d6b1c9d492e3ee88e510a649826b5c33709c23934925833709d2395c6b5869b17f5492e1dd8d6b866e13a42008d6b2496469c0978e24a4970cdc274877d1ad61c3472b84e109ca132407380db03661cbc39386771ada0b6c1709117036a44b4905c64b1c4e3822896d13f185d445e741809300d649a471e86f90d913a0e18a831f1c1135b6035807b1c42381c325912c9ad748ec200833709d2395c27084e50992039c06d8093036e01ac39787270cee3a0c90590bf1ad60f6c7128e07214a0c7c88b88c7226935ae2008d771ada42940f08d6aa17f1dfc3be80a10946130c85f520b8ef238ac6898e5d05b644fc2018361185d42fe3bc8c0718161b1c6024e838992024c0da8e830daa35b41ed8e229adb0cdc2748e57099235c46b68d6e9d070cdc2748e5709c213247158e151adb0c7c6b646d58082109425180a50fa22394429925e88030cdc0db840101d603dc07680f91c7e2c241de8d7d01321b5473d8d81217e3a0a887c395212f1a6c5be4e839cf60f3c2dd87330e4e39c473c864524ee385c03c83b3072a48f45be869b1d1139ee2728e708dab100407680f91afa026407b8e3f16120ef407581b70e5e1c9c23486d51b02208474486771c2e192c5fc4d8180ee0c9407446d5866e138436a4b099afa0f6c71649959c6a0f6c6c048218e5e1c9c3bc92628dab100407c80ed01ee02fc19b806b09d234ac73c8e3f1afa10941ed8e2d077a1a6c36a882111ee2144887846c90431ffc411920a8dab11a439787270daa385a200c337036e1dec3bc840106320ef44ca847b09c2179c5848e7b1042298c85f8e418ef21df4268926b20b5208604f877b066e138424e842b201239a40db802f0126384c720923d1c760904023806b1041390623d8e409cf72c242668e4e96131dec19b8779036e265427085e70bd2027c24e841f0932127c200831903d6024c03580cd0fb21f7447a88e510d2214c92f84f7217d298e04f877b093a10ac01784990efa0c9407481051fc9265620081eb066e) (q (ReplayFast.packedGroup 6 0x394a5ded0a51bc128d6049806b063e0cdc3bd87790bde341c68186c71431288615190a5144207846f04a218b96395c70681b70ef20a8c19384070722024c035831f0c9628622e5c5cb1c9d286651a80cc8b970a8c85284e90f4a139c2e58e4a8f4b07b40f08dea8b9738342748e530546138c06d8327036e1de420180930b960c5c50c8e4d084a1e9490d4a198ef218e432086e90e0e0d8416d8e328f4b0cdc049885111ee217424184a31c460f6c6ba45cb836e1de41938407072201ac06687d90fba23d4472886910a620642e5921300360a4a2e5c6b5214a0c9c3bc86390c821ba46f686f321150a8e15185cb1cbd1b363bd809d240628622e5c2a3066e06dc3bd87330e4e1de42e584c9144244546308e712012154c1d991a31d121e941ca8bbf0d9a2ef2630c4db1d112886264877b10221eb474884db09ae476c510481189921dec410900920ca3a122e5c1eb05460cdc04981b700d6172c6309115138e03343ee88e510a61fcc74491ed1022172c1518c6103d6024c03581b7066e44544e380cd0fba23944298e8923da16ec7ee927698c30cdc3bd872f0e4e1de406d80e709ca13a42708d2b1cf6385c73c86770c96342c60b8d0f0d360f5435c920118c2343451dc36105b5172e0f5809300d60a8c51d8e87138e03343ef88cb112e3a2474281eb066e172a743c1b70ef2208419486ed00f20d8c70b8e2d063a09048564a3b83d60a8c19b809300d61dec3bc80db01ce28ec4e380cd0fb223d43e68e851d121e2460e83bd1c5a47545844a3b81ce07ac151809300d6138c2738e791c2e39c4212831d019a1f74472885308e219763bc86390c821ba43838e8685470a8c32e91e70992133426884cb1476416a8f3c65d1c1e0a8c19b8093036e01ac3bd8779246a179c51d85e9138e395c8f3877b0e5e1c9c3bc84691ad6192c33b884f1a1e342c47a924f8d7221a427e5235866e024c27284e909c2396c72b8e5d0c96109490d9209245b21448c2c8f710b919761518337036e197426484cd09a2132c88a905a8cbb07ac1518337012606dc035877f0ef61de432e85e7222a271c06687db0fba23dc47287ff1046217442987f31ad64614746881100f240242a985411fba48d430292010216487e04e832301d146163bd8779036e0cdc88a809303d601ac06687dd11ca214c6b587db11ee21743ec88f510d21f042f385e91cee13dc24f91851cde47ee04f8498a30b0cdc049926f094612246bc83db1c5135ae0358d6aa22b1dec410832900f2402488491151cd30ef44c4465d83d60a8c049806b09ca13a427089c7019a1f7447288530cba384c9308e148cbb024c0f5806b019a1f6c47b885d10461f6447a87c109d2139427083370cba39bc7348dfda4de120a32ec09303d601ac06687dd11ca214c3ed88f70ffe0cdc32e83bd243e06fa32ec09303d601ac066924f24590a8e19b809300d61dec151865d23de46147318e0f1cb607b403c90091cba47ec4e38e57019a1f6c47b885d1bfa48228fdc1b70ef20ca437686f106c618e471283171cd547be3bd84cf0996318a8c2c65d05460cdc0db927f138e461451051eb821603a28c2c09303d601ac8c280cc9bfb107c00d8dfd08f146163bd90090fb623dc42e833701261de48f79185077a307472b848923d546163bd90090fb623dc42e833701261de491691fb230928863bd872f0e4e1de47398e770cee1e246878c1d1a2a288435b83bd1a2e38a41918362a4ff0cdc0db877b0ef2208419486ed0de201e431c836324fe37bc703527f83d6024c18e8e6b80d603343ec88f50f820204003907486c7027416d836301d119761518337012601ac3bd84c91cd6398c72d81ed2012139c72e89c71cae03343ed88f70ffe217432e92098912120c71284a307b635da8f5c7891cf9461673e8e3109060f6c2518d7e9cd70a8c0358337230a132404981eb138e033473591eaa40b1e249024e6b8ef640243ed88f710ba0cdc3bc91ef23ee39ac8fdc789194939ae0f584c901ce036c19b80931cd547de3ed88f70ffe07ac19b8093245a47c61de81bc9cd739ac73e84891c6147be3ec88f50f8249ba8f5c0e701b60cdc3bd872f0e4e1de47398e770cee1e2460e8d151a1e0ef435b8e29221a345a8c2c1eb0992039c06d809309c6139c7378e13063a03343ec87db11ea23dc3e687ff1046217473484830012482471483db05b635e417080a69cd30c7406a80db0126127c25084a31cd235e41ed80611c5247bc05d42a3812601ac23484cd054620844e391eb1cc607b48c251eb88d20a8c41089c7099a024c03581eb230b03343ee88e510a635aa6b7ce0707b635ba6f7c3bd17e52c2e3bf8601066e1dec7488def245a17bc5854d6b88d211ac237841f084a49e46898e8085471334049806b0546398c70781ed1ad6395c4e3864b23ed35ae07384cd066e024c035877909c639742128d6b243618e432086e90e0e39926b5c85110a623dc472885d0fba120c06684a3062e21666bb83db1c490a8e266809300d607ac15189c7019a1f7447288530fb623dc3ff81eb099a0cdc049806b08d6197600c81ba8547138c0f580e701b61334049806b0926033418c831d0546381c21283db05b611ac6b782e110b2128c8c29254892701ac3ed87dd11ee23943ff885308d610060f583370126006421281bf077a0a8a19bc40123f6) (ReplayFast.packedGroup 6 0xa3e1a681b70ef2039c14784070722138c049806b019a1f74472881924d2491470a434d81ce06dc3bc828f0806102427180db0546024c035849305be0b6c12282e11022298c1888e151be2011404087c10f8a23d4472884f1056486c1a6863922ed298e07382a300d638f48e18425008a2886040892b8f8223d4427846a9023039c06d81b70ef2100c204849305b60b8403580cd0fba239440c90690f5b06dc3bc80e7080e0e4406d91011c11124e03587791c42381c18880cd1cd6473c3ec428f89c6039c06d82a3012601ac24987ad05be09141ef8e0f1c7237e4188828e87bf0a8c049806b245e0f7a249c4e301aa039c06d82a3012601ac3bc91e3019a1f6420088f50c7221a437486f309f2124c24f8e5d1c72128c25086c91aee450472c47ad89c61b56151809300d63884712831307bf124c06642a3836e0a8c19283df09921b34408911b0f5a395c26b86d490231b3426484d309b21b563bd87791d0a39e453185e68d9b13243bd8779099a134426591ef20b6179c1eb8a631cdd19163bd8779077a1e2460e46439d12139c73843df87be393a2e5c4e91d090f7e151832500ee024c0db881107be07ac0f49263214a042c51a8dab01d2154c04c809f1cb635dc36a8e5c87bf20441518325234e024c0db877f0ef61de41ef90a5080e0e441d186430c8a4a1c72b85cb21a2179a2e5c09300d638c42e5831b21fd191632183df054606dc3bc8325080e0e8c1c88403214a20448d383370efe1dec2dd8ded0c02395c1eb86ed1bca48ac2f78a148c870a8c0db877910220cdc049806b0ef6288432186451cae394c18d85e7019a17a43ec88f5193e493c65246459616394a321c3df08d20a8c0db8779064a101c1d187270e6216ec2b043df90220a8c1928077066e024c0db806b0ef60f7c32180cd0fb21f7447a88e510d21fcc322892b177a395c7318e5b201244243668e5c977b0c948d38077066e06dc3bd87791262179c7468a6314460ef460c89890d3644247374a2380d63862498c77b1ce638c47489009077a47e473e492b87ae49f47394645812601ac40882a3064a0f7c32180cd0fb223d443491a7066e1dec4958645126124ae40882a3064a469c03b8337036e1dec1eb927b1cb638a42f783bd1bca26248f543df90220a8c8d38337012606dc035877b0ef20f7c51191f3019a1f6c47b885d1256389472b8e630912179c5318e5c92571f7447288530fb623dc42e87ff0546469c19b8093036e01ac3bd87791256179c531846b18c200647fe492b866e024c7488e311256122473e4a238546469c5858a231cc52c2e0db806b0ef61de42f385e9227d288e19b877b1bde38c21efc8110546469c19b809300d61dec1ef91f3019a1f6c47b885d0c8a389472b84891cba027c91b464590220a8c19291a700ee0cdc0d981b70ef61de4322810b01d226245118789237d19163ef88cb112e16ec15191a7066e1dec3bc8b0b0f1230742e383bd0bde37721efc81105460c948d38077066e024c0db806b0efe1dec3bc877d0dda1bcc1ef86451bc6042c0748099013e35dc2618e5d13ff128c4ff46458b76191480343df85460c9440887790de218e437686f3234e01dc19b8093036e01ac3bd8bbd021603a404f8989144610041ef80cc977b16ec19b809300d61dfc3bd8601177a37bc6ee4bbd8ef617bc8458a15235d20461518325234e06dc3bc8811079e4294203926307220e8c5de8d031bda395a2e5c06b0b9637aa6f6c09300d6388c18d80cd0fba23943f98da923c2466a681c4e71c952ef640882a3036e1de4192840707460e441e790a524c6024c0358bbd1cae486472984e114420c6c06687dd11ca214c3f98d02891310942444d0388d60064212816b1b612ef63988811054606dc3bc8325080e0e8c393846909d21582408cbbd102207ac51a84e51cb520465de82a3234e204419b877b1a0624c67128e5b1cae40244988e5c9a070a8c8d3881123e6024c03580cd177a0cdc3bd87790efa47dc6818ded077a306460e869b0d721b1c60d8c170e12198473984e11cdd37b671884e51c51340e3bd877924092ef65de81eb1c912ef615191a7102247cc19b809300d603345de87db11ee21746818e631cae138472e84252411340e15191a7102247cc049806b019a1f6c47b87ff0fb223d43e08bbd066e340c1de8d05837e00140404d03a34e38c42708c618fba239442991a724c238aa5dec8111c9211a42dd84eb066e1dec6f792470545204615191a7066e024c03584e909ce28d44088e5b1c520ef418c80cd0fb623dc3ff81bc946b07ac0f68e629023024c0358811019a288418c8e48944348ec15146458efe082c2f786010c89204627187a589263922322c77b0ef230546838d0305960f7c71245cba20636da200c7dd11ca214c3ed88f70ffe486c90984011cb90a8e0db87330e4e1de41518327080e0ebc2e584c90f4a191441085531021191672b87ad09b619123d2c4c9099a49b48f745cb9c9e172c1518327036e1de420190a5066e1dfc3bd926d0c021e946ed8e1b0bde341c6818a1524561bb48c58d048f4b42943d28327036e1de42018a351cae0d9c37645cb9c9e036c1518327036e41648528a210b9607843d291091bc9172e51082a30b96395c06d8e0d064e06dc82c8a352212392a51acbbd036e1de41938407072242943bf8601146a))))) (q (q (q (ReplayFast.packedGroup 6 0x46608c8e4e87a72e2c1e944018ef6318a1a6ce71201239e219bc4c9229646e492c432b80d60d32151c7b31c3d0a3e16e82e10d91046615183370ef61ccc39381190992032c26684d1099647bc82d8e4123fe0cac80485531cba385414791aa8657134426684cb20b60cdc3bd8e5b1cde452c6f78e2e851f0ecc6d881bf877a0e545ba411b8ef637fa08cc2a302320034151877d02321c341478337012601ac3bd81bf0236469c8f9848903d603343ee88e50fe60cac37c83df183624c41de8a228657046408d91a723e6024c0358337051e0a8c3be870d037e12240f580cd0fb623dc3ff87d911ea1f040d98400823706fc151877d02321c3414783370656124c0f581e9023628d2249c119138e024c03580cd0fb223d43e08081012601ac06687db11ee1ffc19b8005037512263bd8e571cb6389437c900914c510068df87c487bf1dec3bc86f90f12345a195c72f0e4e39dc33b8400837f0a8c3be81190e1a0a3c19b809300d61dec3bc8e391c76391c3d681eb20120c8404e832b1c7a033470487dd11ca1fcc2448e430f1206fc1ef44898aa615046fd43df83d6024c0358321019a1f8444c88cd0fbe232c44b87db11ee21743ec88f50f820cdc3c485c70dae13bc6fe41bf9a2a1adc68b4119851e0a8c08c81bf1a06497a0dfc2a3037e0f7c8ff9159062246e470943df836e1de419a84070722024c03584e909ce384c739831103da430406691471c5106fe71d84e723720f5c8ff84931c41046614782a3066e024c03583df0232469c92f83eb09d2139c51a8e5b1c5203341de87db11ee1ffc41181bf002e34ba08cc28f023207ac0f48a351cb6046e2a98daa82330a3c1ef848905460cdc049806b0ef61de408c8e5b1c1e40248dc83111cba389406682410fb649d447b86f10dce1ffc42e80d901a61bcc36482e105ce0b8c6bb8df900be02ec24f8487059206f208cc28f07be1ad41518337012601ac3bd87790efa0c4c06687db11ee1ffc34e87110cf21b541de8c19183a06fc00b811b02321e9460b860d0e9a19348fe88b48f4b196c93a8e128dab0a8c049806b051e0f7c18980cd0fba239440c84890daa1de419791b90de218e488e469d812601ac14783df062603343ed88f70ffe1f6447a87c118c21de414783df09121bb419786d489130cdc049806b0ef2036c07384e909ce28d47098e5b063a03343ec87dd11ea23944138819091218e437486f30d920d2c1708b8b05b60e448378e288913384c035911922390f7e35a82a3066e024c035877b0ef21df471c8e3b03d6402427391b91c7a0f5c71091a91c1248bc1208c19183a49d4066869d0dce305c3ed87110e9a23dc33c864d0ffe22d40df88f90236046446e428f85460cdc3bd872f0e4e1de43be846907be1c34147812f1cae19dc20088151c12192c8908d0a851f0a8c3be83df0e1a0a3c19b81b700d61dec3bc87a5234e1eb42448a351cae179c37c84010bd24932244c3df0f4a469c8f9833705461df438687ad051e024c035877b019a1f643ed88f511ee21a442e8bbd1cae389437c8489143613e49138e5c977b0f7c3d291a723e6024c03580cd0fb623dc3ff87d911ea21a43e0833705461df438687ad051e06dc5de8c61877a1f125dec77b0ef238d437c8d1709fa1e242f485e71c611e96151877d07be1c341478469066e024c035872f0e4e271c33b868b019a07ac72b84011c711a2e3ee88e510a635aa200c6f910290f7e14782a3066e1dec3bc877d0d6a0f7c1e783350dda1bc4388868b0cf232947da8ca287bf0a8c147925f036e1dec3bc83df03d628d42f385e925050f7e151809300d60f7c8f1920a87bf0a8c1ef8401245e0c44707440187be0a3c049806b0ef2033436a914b065e384420046d5812601ac06687dd11ca20643ed88f70ffe1f6447a88270f820cdc3bc8e071c4a39ac0408639000a001c37381bf05161bcc1e8834a87bf0a8c71c8e2122960f7a147c2a3066e1dec3be828f234e1b54097870d0f5a1e940f58a351cae389427086f914c7397434d8d108f4b0cdc151828f234e1b5409791f3012601ac06687d90fb61f7447a88f711ca1f043ff88530f4a0eec3e2c337012601ac68247ad8ef61de48d48e471832307435c8c1a8f4b1df4386877b0ef238947108e350df2345c68887890d8e38c490d84e11c551b5614780e7036e1de427486d5146a45cc87846d589d20a3c0738469036e1c9c3bc873124a2138c151809300d61b548f187a501991b56271828f234e1b52147c46905460cdc39787270efa0a3c386867710221f140f58e57102a1be43d68e38902b1dec3bc8d171a221b1c68647ad80d638243d6864b21dd1f16151828f001a0a8c14788110f8a024c03580cd08d21c9c39786770efa1c3453188151c36383c70f84e1077a492c689912c94c70a8c4088337102a383c3228e1e902b024c735864b1cad20467418e568f8b1df415180e701b606cc147881105b60b7c122830b05c200ec049806b019a1f643ee88f511ca1f0443488530f8a205488b92611d0120563bd849b093e12cc27c86f91cd9204623487270e5e19dc3be870d1ada38d23e2ce092386391c11e8e04851f039c15181b700d61de4274828f018e07b451a8e1b1c86100c203840907220d3440a8e30869b039c06d82df05b608ec17090b8851f0a8c1a682c3051e4564249c3171c11) (q (ReplayFast.packedGroup 6 0x39c07080db07c204640db877b0e5e1c9c1da8a1b0f5a345c8d391891a062c140e28037023e288c6979009134534be31c91a7231204643d680f909920d1403584eb0cc234bc04a80cd0fb21f8447a88990f8223346b6869b080239fc3c486f50dad35b607c806b1b7235ae60b8d9a9a5f1df438487791c6a38c471987890dea333268bc119076a286c3d683e1138e345a50dc0e701c2036c08c8345036e49c488484e114361a6c7374d1781f2132407380db036e01ac3bd8d03160a071401b810f023e0b7c682847b201245247098daf1b2602541ca817f21e934162648119068a01ac6828095019a1f7447287f31a1a1a6c70a8db114163652686c06b1b72366c5058e1e9a0b132407380db00d601ec45a8e071b4a025c1ca80cd21f244ea681c0f90992039c06d8119068a01ac3bd8dcb1bae40248b08dcd05e60f6c16d80971b7a35a417080cd008a128c8a180a6876b1c9c1f083b5160a0a8c070877b01b606dc0e280370e5e11a407389a314450a8e07380db0ef606dc0e2803705be047c0878b0502320d143998727076624ac27082a314c707bc6dc8db10d9f1a6c6d242a3a31203e42648119068a01ac36786cd012a03343ee88e50fe60a8c035864b1b72366c505c39522611b3e23487270e5e19dc07c84c901ce036c03587790daa3a0470a88b51b62365412080950d9d24ae58292168d9f0e540bf86cf179d1b3671a864b1c0d19763bc8e351c0e36943c48395179d0ed608c83451bae19748d38dc122c213846e98789076a495a32ec1191bae0c8407c84c9068a36fc32586cd22c2138432e46cd823201ac1ed91391ad1197608c8dd71b7e192c23487270e5e19dc19080f9099201ac3bc87ad1ba61e24519912a87c304640db877f0ef60ca434e83e11b8e026c0e2802b023e197408c90451b8e1dec04d81b7038a047c6c8817f22ce01ac26484e309ce397472d842512550f861948119036e1dfc3bd86cd14161b341f08329023206dc6308d0314c620846828079221247ba531c7790652298c3764d058ef20ca436686ed0de218e41f0869d023206dc03587330e4e208403c910906c60d5c3d683d307662c146df831d23ad340e3bc83290dda11a4531882098c31dfc3bd877d0136026404f8d69098627fc6e64a63836e0da46c046cd82321c9c39884e909ce298c3668bbd8f4a373a531c11909d21eb427384c901b61a74194806b1436025418c80cd0fb223d43e08c608d9b046427484e709c61c9c39886cd1b9a1e9658285608d9b1b348d3811909d21eb426480e101b61a7419481b700d61dec3d28b05038a00dc087811f144618e490d86d510aa0c644658da51b161fd49124a238e661c9c1d682a08f4b1b348d3811909d21eb426480d501b61a7419487791b820c643d286d5093e128425186391b9235a4374806106ba02ea366c11909d21eb427184c901b61a7419481b70ef6288c70a88b51b9a0c7404a86cc9447046427487ad0992036c19481b70ef6288c0e2803705be298c18c8b0b863a381a531c425012e1a7403590aa9447046427487ad09921a7419487791b7e0c7436a86390c821ba43838dd487c31a741948119036e1dfc3bd83e11b8e026c0e2802b023e197408c90451b8e1dec04d81b7038a047c6c8817f22ce0d1403584c909c6139c72e8a631cb50f8634e8329023206dc3bf877b14460f84505cdcf0f67026c0e2802b023e19765de80e887c31a745118119036e1dfc3bd87b307c20f5c6e5809b038a360408f8bbc87c31de4194869d14461bc431c865d06320b0c08c834500d61dfc3bd877d10424024585809b013236fc6e684c3099611f44c08a0b07c2475a585c77b0d3a288c410900900f21ecc3bc83290dda1bc431c865d0632025408c81b700d648f43d691ef019a1f6447a8869161639ac70a4b0b8de61a7408c834508fa13e23d9c77906521a7451186ed0de61bc431c865d0632025408c806b0ef611a4266882116161eb406687b30fb21f7447a88e510d2214c91084f91ba639f424f809b0931288e08c84e90f5a139c27184c901b6197418c8095065206dc035877b019a1f643ee88f511ca1f043f98c611446373c58281c51b66043c08f8c63a44a365a630c119036e01ac3bd8dcb160a07146d7811f1b26305e0218b0982fe01f2511c119036e01ac3bd87b31b9a2c140e28db1021e047c9128d948d9b2c140e28db1021e3a3a32ec329023206dc3bf877b144619748d38e2d1b821b3404d81c5023e2c246c08bbd820a042c0ee4b09823237045828da50ef6026c0db81c5023e362c0bf8043068a01ac27184e7116a286c531c481125724ac03f48dda15e1f023e2c119036e1dec6e38e2501361f1232eca23065204640db87790cba208437886ed00f211a431c8363229238b46e08e07012e132c04d831d22121eb4735465d94460ca408c80db09c613a427388dd143622d43d6831d0cb9288e07680f91611197604b84c9065201ac06687dd11ca214c3d9865d2221286e08c81b70ef6372c3e28e2891bb04640db877b1b7e1f1470348b5823206dc3bd8dcd1c561f1688581c48f6704641a2847d0f491eb60f781f31b6e2c146e947a5812e01ac3bc86d5019a18e43ec86e911ea1bcc92046d580d6025c89a921a8d93383c72b877b0e5e1c9c33b8e5b0c96342a08cc1190d3b03e4727449380d64012244c77d22a5) (ReplayFast.packedGroup 6 0x1c9c1d983bf052211b626b9230852345a404b877b013606dc0e2811f021e286c582806b019a1f643ee88f511ca1f043f98d0d08da0a448648da316123622148c09700d603343ee88e510321f6447a88270f9a0b8408c8345068e41a435b8b8b20ea0a4423e8007047a0e540538da105f2359a236c06b1b4e36345058e08877f1dec04d81b7038a047c0878b050f4a1eca147c1191bae0ed46e18dcd1b9636fc04b84d7051e07bc3d685531b390a3e07b809d02320d1403580cd0fb21f7447a88e50f82209c40c83bf1b3a0e5450c828b0d6e08ec14743bf81ee027408c846d006e0b7417083bf068d11b603c809d023201ac236882d00fa36f401f8047048a00f42148dc888db06dc03c806b02f605e41c8910705150a8e060834d02320d1415191a7076a2c1450d8a6323120ed43bd809b036e071408f810f160a11a47018119068a01ac2368097019a1f7447287f30cba1a2c34d92251b351a2e03592251b1519763678db888db01ac7158db11b2a02540bf909887c338f4710869b1c8d0a8e23480c102320d2c58283e10f5a28cc1518bbc87c30d3406089c706961dec04d81b7038a047c08780370e661c9c58283b3143611a43bc873107c211b434585e688db24ac1a543e181ce0b7c682434b82323712060c34d07c2497c1a583e1069a04640db877b08da026c58281c51436047c681832f0cba03040f781e50f5a28cc6d38d831b4a367c2a08043039236d46b3919505ce467a32ec34d07c20d2c236809b160a06dc50d877b038a047c681832f021e48bc03589a31c0e368c6c48e15012a05fc0b287ef0fea23d446587c10fbe197406649a387c21dec0db834d069611b404d8b0514360714015811f007248bc4d1847912e9268e1f0877b036e0d341a5846d01362c1450d81c5023e340c197810f245e01ac31c89a322320254120881d24ea22643e487f70cba36c41ca816a8cbb132c32e4d03a45e1de43be86f10dda1c4432d8e13146625d66d789751b25268e6c589751b4911b691781191b8637346e58dbf01ee11b42a985411b3a37440f7925c88db04646e591b91b82090404b8dc301ee01ac3bc87ad1ba6441493a923e86970f841a6925f07c211a41a58b0514660d3450d877b013606dc0e2811f245e268c197846d183b38546d88d9512eb0e540bf8974946704640db877b0e4e1de439881ef03ca1eb46cf85e7144717ec2ae4a1b81ea03dc86b8e6688db10942698097245e1dec04d81b7038a047c0878b0500d603343ec87db0fba23d447b88e50f821e9c3f9881908da286c6d192251b11286e3bd809b036e071408f810f160a01ac120801d0086360c1ca906e88db1dec04d81b7038a047c5828d8b1b4a11b4703434b87c20d3408c8dcd24be1094269834d0232370c18980f71b7e268c1978dc104820d2c3bd8779036e179c2f4811900d611ac9408dce869704646df89a3065e370412084d3012e0c4c07b834500d61dec3bc87ad019a41d43ec87dd0c7223d447286e7104e21a440c86f3068e0d2c1458dcf05920f6427c847d1839268e234915a87d7478c1f58e208cbb1a7470b8db31b2e11b60bf8d0887c30d3427483e1160a1c9c3988d3887c3046427487ad0d3a139c264806b1b8637346e58313012e499a1a6c119068a06dc035877b07c20d346e390451cae026c0e291670072047c6c8817f08da025418d869b1cba127426484e10d3a398c0f890da88db0d343e283231c490d361f081b70efe1dec3be834d08da469c1928643076a027c24c849d24a63602236c34d023206dc3bd846d0cba027c804849d1b9600e40e2465d88da0f844e3834d02320d140db806b0ef6197404d8b05038a190c0158039021e047c19187b313461a6c70a8e6f1b623654120839502fe059c3fa88cb10360a4c31c847893472c147158da503de1e923d9c06b1b7238d470f81ef072a41ec68647a58ef6026c0db81c5023e043c5828119068a01ac04b84d70d36381c6c58da502fe0e540b187f511961f7c06680f501da37740e48d708cbb04640db8dcb076a01e404e832305b60d6c074446d87c2271c1a68119036e01ac3bd846d08f6027c24e803b0072107c8268dd71b7e2bdc26d847110ae226440e9193023201ac88c8dc088db0d343bd8779036e11b42f3846907c2271c39987270e62197458283b30d1715742bd85fb1aca1de452b8a7d07ba296a32ec4691c0604640358dd71b7e37341da864b084a0bcc2388dbd10ae08f444c881d051911b639383e10e5e11a433b89c7069a04640db806b0ef61de43d6865d08f6027c24e8039083e41346eb8dd315ee136c3c4846d1466214c47287dd0d3a033232ec72708d21cc432e87a51a0519761f084691c0604643d689c7069a06dc03587330e4e03e43d98b050c860ecc191865d012a1a2c06647b381f211a470181191bae36fc6e6864b0da9190e3bf877b0f650ed608c921c869b04641a2877b076a286c8d389a30c8638b434d834c9347039c07083e11a062c143bd80db036e071401b8a230e5e1c9c23489a29a2f369489b8ddc9a0704646e74a1b82320ed45de87ad01ce036c1f081b70ef6271c50d8dcf160a071401b810f023e0b7c836869d1a092ef607380db02320d140db877b1a5613846e78e79038a1a6c01b82df1c59286e3938469076a04643988bbc8cbb1c9c39784690cee38c4366865c876b))) (q (ReplayFast.packedGroup 6 0x4c0db877b0ef2031404f80c1160a071401c849d01ce13842018407119210241c882908183031404f80c1018602f40638013023206dc3bd87791b7e370c1a58dc1065a100c20382df08120e4401d832b09390d2e06081191b8636fc0628013001a030c05e80c7002606dc3bc833509c6100c20386ed08120e443798492818b004c0db877b018a026c0e2803721ce03140608013069600321dfc8cb0fd50d360618119068a231c34d914c8697004c8a881b7160a030406180bd018e0f3c3bf877b0ef20cd42018407119210241c888c703ba395414884e90bce1bb48ff85e90de64a0c2498e1685231dec04d81b7038a043c58280c3052244dc0f88dea8523367c0f38db6818b030406180bd018e004c08c81b700d61de46df8dc3018a0274839832d05be0b84201840704764312062c1191b9a030c05e80c7002606dc3bc83b51b820cd4201840708120e4424980c50de6207437686e91132139c31c88571b9e486c6e5428f89d22082061c01301861a7414782910237046c09742918026030c34e828f036e1de4198840707460e442018409234e027c3bd90a5069607141df8643021e138c68b831b1cad0a3e061809f036e1dec060828f038a00e424e80e70992138c408834c851f030c0608013023236fc6e18311051e0032061c69d00260a440db87790662101c1d18403234e11b424c91510d1610740e490b50d9e030c162d03d105d030e0618119068a36347108d73008605fc162919e8d9f369c1878da48d171dec24c809b036e0714087801322a21de420383910806102408c834500f61dfc85286431aca463c68b81dd06360b2c1628e5714be290427480b906c2180452e8a6522be298224cc013036e1de42018119068a0ed46e0830f05960b146e184990dda48ac1b0891a89331c9c3988fe088db004c14881b70ef20cc4201807700d61dec1a5809b038a454408783bf083a08b407484c908da033404a8097116911b600981b70ef20cc4203839100d61f7447287f308da46840b1446d82322c0a1dfc77b013606dc0e2810f002645443bc8331080e0e8c1c884030812469c03b806b214a190c6b28d1701aa132404a909f019a361402190628523004c399872705220efc5828a1b07bf0ebc8e343bf81ee03d40098119230236ea148c013036e1ccc393877905220c34203834b160a0eba148c013036e1dec148809b038a00dc87380c1002600341df84c90ef60a4404d81b7038a043c0098b0501821de419a86f10dda100c20388c908120e4468b91ff09a6423c6d843bf80260a448b2834d8ef6026c0db81c5021e00dc582801300d61de4201840711920b7c20483911aca345c04a80cd0fb21f7447a88e5100e1fcc10981631b3d0a4606081191b8637346df82910996373a148c1191b9a025c00981b700d61de406690c10fba0ed46e088e5066a206458384068183004c08c81b70e661c9c3bc8327080e2bfc1d74013823206dc035877b069a004c6e38e39208a026c58281c5143600dc01c810f023e030472e849d0936039c26484e309c2127c3e282df23e6395c731809503e211b406640c18232004c8228dc70ef6026c0db81c5023e36440bf834d1436459c1a280970182383c8d38e2507d61a6c72b829123ca07c473182a389d2497a148c4c909a60f5c72d40c1812e046400990451b8e1dec04d81b7038a047c6c8817f069a286c8b38d090f8623dc3e780c103c6378c72f81c91aee128c05240c1869a004c08c90451b8e1dec04d81b7038a047c6c8817f143634243e088f50fde043c035816480270d3408c806b0ef6030404f90090026469c1f5811b052202f406487ad09c249e424c8a33083e127c5828dc31b96375c2358dcf109e3f5c1f642918ef6402404f8119036e1c9c39882910546372a148c77b2012027c0db87270e620f7c14883be88db01ac3ec87dd11ea239443487f307da318c6d943ed8df213e21dfc11900d60efa1efc11900d62c141dfcdc321d2375c07b84db019a1f643ee87e111ea239444c886910a623341df90dd24f10efe08c8dd709b6370c07b877d09c2373c3868dd307da0f7a08dc4e324bd004e3bd80c1201204640358013017a03243d684e124f228cc20f842b160a37246e580471441004e1a6922f0ef60304804809f08f604640db80130236372c70980f7160a071408f897480270d34060877b2012027c0db87270e62004c151cb050523071401c849d09c21582009d22f051e11ec08c806b1bae370c6df8af709b603dc73590ef00260a32147c77b201204640db806b09c6452c93c8039085641346e48dc31b9643a402380f701021f0447a87d9019a13346e740c182320d14060828f234e0ed45828a6301820a3c8d383b50ef6026c0db81c5023e0d3450d8b0523120a8c03582911b623654715804302fe025483180cd0992390473c429181820a3c8d383b50ef6026c0db81c5023e0d3450d8b05231201ac04b829108da0332148c119068a469c32e806b0fb223d43e082910d36305c6c542918fb223d43e0806b1ad50a3e15180c1069a04640db877f0ef61de43be89c7051e026c58281c5023e0a440f781e50f5a369c6dc8daf1b62367c27285e703921504115870d1b66130c6b38db50df2128c8ca8a8285230d3406082a3138e0a3c3bd809b036e071408f8a1b160a307406089c7069a0a8c1478b050e66) (q (ReplayFast.packedGroup 6 0x12741ca88151c2e1bd470e46bb8ef21aec83386c70d6e2f52364ce1f072a1b221a6c72f0e4e0d32364c77b1d12265483084a3175d1a7600983631ab111b6060809d06460b7c016803707b61dfc3998727051d0d8e0098d6309ae352c037846c837f07ac049811b01821ccc39787270cee0d8c1d9869d1c2a36c47408d13072a06fa34ec77d0efe0f6c261809d06460b6c17082df0e4e1cbc33b912304760b0c34e86c91c1a1df43bf84c30ef20e546d98d671b5e128c85f864b07ba338a364c3db05861de435d86cf1ade1b2470b46bb8ef61aec5dd46cf8ef2192c7388d790d93128c5d986c717691aee5e5847d17611a760498db91d12265435d8e77022a1b3a1b1c7270236380c89180c1013a0c8c16f8037005a0b6c17083db05e61dfc39986c9051f0eac0bc819503b5046e060809d06460b7c00987270e620a3c27484e702360d8c6a2411b81820a3c27384e9013a0c8c16f80130e4e1cc408d8d5306c71a742b0428f813a0c8c16f802d0ef20d8c376411b8126046c060809d06460b6c17082df07b60bcc891828f24b21b2434e87a51c2a36c473c8d7b063a0e5408a82d181e60b423d2c28f0e4e1ccc1d9912301260f6c04e832305be08ec16d82e105e61b3408a87a50b120d641e947a59d0a39cc7008d7f0d9f109402584a301e6029c00e92290fa11b363be877f09861dec3bc90bd1b66359c2518c0319b60f745d746c9802611b46ac469d806e00b439987270e620eac0bc819d0aad11b60098d4b1ab6352469f831d0096128c079816ba36a029a060c72f0e4e030408d921d03d607a451a8e5d1c1e389472b8dab0aa61a6c33b8e5b0d92192c0da8c2c823705ac6e381ef0f5a046c6ce416b83d607a451a8dab0237154c14740c1a1d2030408d921d08da39243998727076603143bc83bd02d638546d88e8100de090408a839517062df4363868ba3ea0a4a0b5c7330e4e0ecc0b586459c1a190e1ca8da88b97127449886451cad12762c490bd072a386a0b5c3bd12b22df432e811502d61fcc472880103710fa61ca8daf1b7219741f444998026352c6a1910f1ac511b608d921d018203140098d4d1c4a381c6d2806f022a0e540b587f51196206c15783b59be608f4145434d856a19ba1a0c77b0ef238c45868789177d084639787271c5219dc36681bf876e2dea08dc7330e4e03041d980130efe1df419481bf068a371c6e68d451b7e36746e7807302120e5408d84e701d202641088c60837f0ca4060877f0efa0d0408d807908d2139c0df91090132130c1a68e5d1cbe1f8c6bb434d8ef60ef44c48999130211f472641bf86521ccc39383b30efe1dec3be81bf021203a404c84c3069a39746d68e5f13fe35da1a6c77b077a25744c48999130242f423e83951c290d2e02a8fe8837f1ccc39383b300261dec6a58d431aa63f4c0df434186521ccc39383b300261dfc3bd877d1a9a38947158e071b4a01cc08483950236139c074809912e225ac108c4c308fa259a08dc7270e620a3c2b040c19c46030490e811b04210a8e1aa80e885231a6c92d8c348423004c3bd872f0e4e352c6a98d591ac60ef434d8c191fa6154c33b83e91aad0306711807500260ca4060810b04222084074855300420a8c1488d448547042c03a907c8523004c3bd8fd31cd2354a108c0c10216004c108913d1a8908462748e4d1ca603040858e2321d2084447b8851227a139c89184c90026458c6ab42118b12139c27484c901b6042c3bf885d042206641488e5f1cb61094241849f094635dc02a80bb1fd20d642fe823884231ffc2c4801323e2354a060c32900ea0314009877f0efa08441a28dcd1a8a373c6dd810901fa030441080e90aa6026463086011ba6130c23e85ef140108461948e23018a43a43bc821110421bc42a986390546386c73e8deb1d0a01bc12084cb065703f483a42a38efe154c3008469065201d400982a31fa636b42c48109077a39e46f3923301d10a8e3bf85530c020ca403a80130ef60a8c1de8d531cbe378c08485ef142a03a2151c32900ea004c3bd8989182a03a42a481091aba17ac6ad42119c46031487484c909d2139c06082a3058a08446f580fd0b950b1673c80fd1bcd08461de81b722461dfc300877b0e4e1cc42c48291182a23dc2ab8851033a297c10891631bc90a8e72f80fd1bc50a463ff858923e106de0098d4701fa356a08dc109227903160628319062e383a062cb0b1c490306273912309d2132487480cd018210640628dc50992139c89180cd0fba239440c84e90026046c6a98e0f1cb60ad488c86411cc9046e1c883d31c9a04662c48e52818b13242739123019a1f74472881901b60ca406287a91b7d031626484e7224603343ee88e5103213a43998727075641bc7078e151c3616241e940c3a3061ba2060c7df1196225c2648e2b1b8238b47188ddd0b1217bc2e240138ef206dc00980c301820cc4201840708120e441d180c5023242941a0829109c2190a08cc0c50182046c00940c5802603040db87790662100c8d380c5023210740e490b5058a03040098119025e06dc062809b066201dc3bc8403080e107411680e909d20e8c0618da703e2390a08cc0c5002603040db87790662101c1d18391080610248d390a50c860d3414884e91cad031600980c1036e1de419884070746469c061834121e60ed485282a28183) (ReplayFast.packedGroup 6 0xcbc3bc91570efa027419782db05be0914185823b005a0b8491781eb0126004c19b820909d203a408083e91a9d082620d922f03d6024c3bf877b06560fa408080e909ce180489183411c2e376c1048e1a8683024c0f5922f06821f7447288190fb223d44138779051a18e437486f306c637ac07d918c87d3004c6a58d4718d601bc207906886571dfc3bd87791bbe390c2c486011c7e17bc62f8c1507aa341a08dc11b01ca1de407186f10dda0304244411b82363932108c073011906fe07f84cf019906f63ef80cc82373834060811b0ef61de40de81bf09d2179c195821087cf132c892432b80aa041c039822b011908463bd85bb00de48bc3bf877d060e130c10883bd065638fc6be82e715822ae423e8ab4865701bc0f5809309960cac6b980ff019a3f743ee8d6711ca41742c5432b89960ef4083807301e6128c7ee8ab505ce0bac6d388611be9084691781eb012638846b88e2d01e2132c066920d0fba499471441bf80de48bc0f5821106560ef41b18e850996024c72180ff019a1f6c47b87ff039a06fc6cc432b86c638c2108c77f0ef61df418384c304220ef41f3832b1c7e3a14173858915710f9e6bf83638b120d3639987270756105c1e9432b8ef6128c55a8c0305ce162472142118ef61ccc39387791ae238c471685890946300c66d83dd07562eba0dec0c1023601cc917877f0ef61de420d832b020201540de84e90bce18142bd808c837b01bc0f5809304220ef41a087db11ee1ffc16290eb03790d061668e3f1bd23a1407d91cc859b132c06680ff01fa377a162c101227908463bf86010ef638846ee8e311c5a082620785890bde317a08dd22f03d6024c0098d4b1ab635346a7806f01fe132c1de8241019a1f6c3ef88f711961ffc411883f059a0b9c69f811b039a35040dfc1130371046e1de81eb00261dfc3bd87791a8e0fa420784e90bce0f9c30283950a8a350a060c0c101ae038c0ef811b1b8e37346df809700de0c740df921d1bae0bcc1ed82db09ae36f46b482e1009608240b580f31b9d08262518dce837f36fc18e806f1b9a025c0ef80e501c6035c3bc86f11b9e18e4265820907b60b7c6b4823b037d08266e68dcf0996038c07287790de218e46df80131a8a077c06880dd042203cc07e8d691b7601541044211863a01bc8eb411b82363922104c21d011906fe07990748237393406080e301ae046c16f803b05b60b841ed82f30e4e08240df809303be039406e872f06c60ad433784788237030410887330e4e0d341d98209138e046a148c69b2389046e08d872f0e4e1df415a87090cde0b141de82911c3e36e41ca8b6e858b38d4703846d0c7e38ca108c7330e4e0d341d98209037e11a406081df01c6035c10882c305e60f6c16d82e108d2024c397872706c60ad4337849c84230b141de85cb04210b1671a8e071b4a0e541a042118ef62df45ba869b20c108260df80930182077c07280e301ae1de437886ed0c721bcc1048e1500de0c741088db1058a443471542c5872a045418e806f04821a2a108ce7908d2077c0fb82051bce0b1473e91ef200d082606080e50ef2038c37680d7221a1ccc39382110766030407180e50ef21bc431c81bf0126077c062820903f60cac23683bd0932368c70b8ddb00da045426580fd215112660fd8643048201bc07180e50ef21bc431c90e303be034406e877f0e421dec397877d051e2df45ba8293097a11fc40e842900c222643f080cd036e023415790230c621192236c1fb0126077c7168ddd1c0e369426580fd00de0e5450c432b8efe0762104c7330e4e08441d981bf08d20304009873104120cac10f83d31fa601547f4855a86571dfc3be86cd09860cac1de828f08030e54706432b8ef638b47038d71161a128c1ca8bae84230304072877901c61bb406b910d018208140fb81bf08d2024c0628211080211b470d8241065511b60fb858908320f4a195c06f040a07dc07180e50ef21bc431c81df240e37ac1958e8488031dfc300877b0ef238b46ee8b0d1c6217bc5dc8d0707ba30521f4c77f0c02004c3bd8fd31abe356c6a385ef18290a3e3bd8b7d16ea11f45b8421182ee03020dfce490e4e030407288210e5e19dc07180d70e661de40df8e151d02344c14780e510423a043bf81f7040a39f43c49249077a100471541bf8182039441087270efe1ccc1a683b307d207ec23684010e4e1cbc33b811b037e0ad41088e131c0e38741de869b184511b6393872f0cee004c3bf8d631c3e36e473b82b5072a3a4c3208b7b237e10061ed81d887d348541a6c72701821ccc0fb82050756106408c83d2851f0ecc6d8839516f62f2c5e783bd07aa1ae47158b9114762f32108c39507d20ef46d241bf84220ef484b411b802635341de84988183371408d80c1013a0c8c16f802d00261df40df8d531cae0a3c2349109056a0d346d68e5f0e12399437a8814851f030416181bf10b20bcc6fc804b1c1e01bc08d916f1cae3974049809d06460b7c11d8e5b084a192c1478dab022a00743d388f710a24442147c7270026354c060809d06460b7c01b802d07b61dfc399828e837f024c08d80c1013a0c8c16f802d05b60b841ed82f305861ccc39387790efa07ac0df846922121a7423683b3069a0ad4384849d1cfe38547408e7908021bd431f87891a6512763be87090efe130c36686c90d76)))) (q (q (ReplayFast.packedGroup 6 0x11b639e877488031dec2d240c588f603121f5c0131ce90f9e02d8fe887c301dc7d543df802635721edc0131ab50f4e0098d58876b004c6ab4363802635521a6c0131a9d0d160098d4c866f004c6a5432b80263522179c0131a850b360098d3e858b004c6a242938026354a148c0131ac10a3e081807520fd0a2e0c7821480fb469403e41df83ee01d40c99090810b17c404241c580ea07dc0cc8178837f435441141b782f605a602a807320a5058e0df84cf0bde1f6447a880710d2086419f84fa8233179c28885a2818b02343998727018a2c141ef40c5811a0c9c3bc8163080e03941ff877b0e5e1c9c06281191a2a0f5c1b382b50dda344433781691cad04660628345011a0c9c3bc8163023103166e2808d02c60c9c3bc840707ae03941ff877b0e5e1c9c0db8367056a1bb406241b7811a0c9c3bc8119880e081c08c416387ae0234852877f02c607620b4c6bf1a15058e3938733058a0eba066c84110c503163378e57102a1ae419b40c391ea1ff2046c08d1c99030683782c921850236724808d0182071c0e4809703661ccc3938b05075a0d140618417059a0f4c23f847d018a469c1f58da900da07bc06682a5210237dc6c78d75009e03c40b540cd818638da062c0c103661ccc3938b05075a0d140618417011a07243bf877d0c8a130c0b4408d9c92030406183d7012e06cc3998727160a0eb41a2841707a611fc04691a7054a0fac06283eb1c6e37840f7806d01f6103c8709068818b025c5828d9f1b4e0bcc2078292811b03040d987330e4e2c141d683450186105c1e9847f07ae025c04d82910c8a48bc062808d01c603440ef81631c6e07146f090b101f6103c83480cd16da1f7416488e51b161fcc0db41c588da03020b1cb051b3e369c07d917a811b2c140d98345245e191414883d308fe0cac039809b0efe1dec0e2810f023e0774080808d02f636a40f7816321f20a3a104c09101e20bbc02580a2818b106c58282910e661c9c1d9809703660d1491783d308fe120423e82f303de0a2c07182091bbe376c6ec839522e2422440e88990fc21ec406680f123ba0444062420983de48bc58282910412072c1a6420986c608241da840f210241a21dacd731bea3884175804b02d50a2e5828291245e0bcc04d877b038a043c08f83b51bb637646c28395047a013c145801d22fa20721dac77b0136071408f81ef245e2c14148834d869a03ec20780cd20d21f6417088f522d2201c109817d1b0e0b8c6c5434d852238246c68df5239208f484681b685e72c146cf8da71b42079407d840f20d20b8417191691b490b3604b81c703922c140098d4f1a8644bc69f8d41062601b40f78049059a028c3e788f70fb60f9c6ad42cd80260b8417391691a990a4e8d38071138236bc1a6865c851f025c16680cd1c7e03ec6f441b7822205f40b140c38026030c1548d50818b013c00e40c381822c1404d877b0e661c9c1d980c303ea071401b9193018a392404d877b03ea071401b9193021607240d98345160a191414981b7051d0b4601c802308c90a3e3bf877d09860a3a149c1f501361dec0e283d7004600ac085906a836f1dec04d81c5021e00ac0d98345160a1dfc3be832901d2130c26484e90f5a05a47158db11cf235ec04a82d082d30a4c1e940c39c9203040d98b050e661c9c1d983450832030c1ed877f0efa130c17940c381822c143998727076606dc06182af138e04241f0817b1c9a2c1414881b3068a19740f784011c1a05a43fa88cb103641bc1da446d8e4e0cac5828731023e413410082110346156a1f0c2110657015c195428f851e3932195c77f22d90a3e1e9865d08fa0a3c1ca8e070d36387a061c0c1160a1ccc39383b3036e042419482b501860d748b4841901822c1439987270766031472683d300e62c1414881b3068a1dfc3be809708fe11f47118da903de100414784c303960154706906f103a226419587e10fee03340b181111b0a03f46cb40c38ef2030a179c3d31c9a11f46d48401051d0a4e23e828f851e2e1a148c06d00de368a0dbc1b3068a2c1404d80130ef61de46a58d591a8e350c037831d012e07941ca81b71ac6135c34d8d4d22d20bcc1ed832305be0b846a48d3f006e03bc025816b209a11f41008bbf0f12357a0dbc09700de004c1948d5b036e132c06687dd11ca206414882930476090416f8d4c85230ca400987790c721ba4378870709ce35843208d568183371472480c1234e1ccc393877d08da12241de83d7055a0a9420b83051c9a1264388849d07c2162c1d682908b171df438887270e5e154c3368e571c9e389c89643e19c8a0f847238e3f0dea30d224ec33322b912661de877b1c6e394c2c48ab905c637da244d23b018111b6060840b85520f5a1f4c1f701d10f5e0098d5085230a4472b436381f603bc6b9434d89ce0f5a08dc09d1f8503066e28e49023603043be870d0e661c9c20b8e571c6e0eac20590d30ef22fa463983dd17290a3e3bc828f07aa2ed2148c3bd05210d062728676866f1adc687432b82f60232146c06f0519082604e877d21660b6a08dc11b0412393208dc77d0182046c197877922ad08263be80c10236027419782db05be09141858209020600b407484e902320d32104c11b065e027416d82e1018248bc0f580930412385471e8de700de103c07d833720d10826060877d0236) (q (ReplayFast.packedGroup 6 0x36361af86b101620c1a0dfc30f068606fc8cb4d5b89be356a6c5c1ff065a0ff2482c7ab120a223c3d286b90d3e1c4c3c54d898ae611826c3c2ff1b0b041405d4d838832073c3c24d8187ba41026bfc5b9017207726bec327080d2cce1e48b329af32ccc1e68ac69aef082c2fa4d758c12188a6b9c64f0f3a229a6b7c5f51adb1eb448248d791ae1bfa6b5c359083935a613783889acf05241c54d6582a20e2a6b1c5af0f0935862d784889abf14442cf4d5d8d721e326adc43108f135663108d578fb22302233c6a70e21117e22f802708cd355603084b31aa710ac2304d518e6e13226a7c757203d35362de85f49a9716a428585329a9321dc45486210e3214826a3c73f0f09351628584809a8709f41c64d4182e234fe3b285609a731d941d64d338a121262697c277071d34ae39a86310a6e019c21684609a2f14242994d158e861e12689c5630bf91a8e35c86a29a2308c420c4d0d913a17ca685c76502e215dc2ad4d098c2600f2683c093012e2c2c280902d111934161b3841c9a070cb42014cdb91d21db2639c1550901318e3098611007931862b28521087a131a62fc50b0a71308e04b80950d45307637086df04421802117c6e101d10886117822101d1305e0ab838c982b052c2994c03866a1baa5eac5730bf92f361b0870c977f091416c4bb5812e02445da4bbd812e02545d84bbb91d623025dcc359082d2ed627784aa9763182c3524baf82ae14ca5c5c37107ba0f02586c38b00c60e22585c5010b252c26196916a960f025c26b840c9607026408180e895ff16e480980e90132076257bc5ab0b15084e109880901452ae68fd927308563f92541c6f710a1299607c80ed01ee3af2531c47114c323740404a5fa1be1f3252ec5b303b928ee46e807e8bbb17742888538898b1ac42624a358146202410a4a338a7e14e2510c5110b4e173429c4a1b81e6013425380a694331f040404a1583ee104c11c46678cc6199c39d4a0b8c321cea500c5b70f0927fe21a84330e75271e04a8319236127060e88784934717542fe49958a1212224bac7e1111a16324b8c6df0b4525ae1c1813692cf0dd41c44959899e1032498c075040603a2495c75d0baa168247ec041094e01fc47cd19d014923de102817891eb437c85043e980ea0fa2476c0ed008201fa472c31b226506e61de81eb0371238e10388c291c3042410848df8be213da46dc42108d5235e3dc86c8919b18e423c48098dee2022465c82308c922f627488bc918f0e9c1cf873a91870cd47f848bd8f2e228a45dc4a7014922e624f8460916f17c410a469d82ca3fe434e48b588521182459c03b08c522b6004846a91571cf43c248a5881a4282451c3350ddd226e0a182650079226628f813890c321841fe489785c202ea43ec87d235922462da8784910f3fd41414885a0aa0202441c4e71f9d21f63e090df02c921ce31682be90cf016410848658f2e100a431c3ff07fa1d74430c3350b452176210847090b71d742d148598406215e08e817890a707a408a8164909f139c074484d90d213da423cff902c9210e3cb833508092106444858c907f415403f48398c5a20d62148464904f421c03f4823885e10b439d482180be0c0425d80ba903b07b4206481b87fa0ffc19a88198eba17542d1481582b616dc0ec481386222036078804b05de20321d8c76507550ea61d4872d07612046893847082c703fc0b140c180de0302042c06b0109203604890fc82d702440b547ff80de41d23fec0ef22891416282900e8cab01e432a47fb80ae084236ac4d30da9124e18884928fef01c487745598ab2156a3fac0f909ed1fce267908a8fdf16ec83c47eb8122467a3f4c1e324451f8e04892548027004c7e9408180d60202041c06b010501fe035807e8373024c0dc40a78122029a055c09101550b3e04a82ce8377024c0dd40a38122028a242c097090911ae038846a88e301c4238446f80e211ba0b2c06d02c9059e03681668907025c2414487812e121a052c091014902a604880a885a7025416947e191da237a3efc8ed116d1f7647688388fb723b43fd47d991da22aa3e7c8f910c91a2e472868a8f8b239445d47bd91ca220a3dac8e510251ece47287e8881b23d4206464591ea19123d8c8f510b51ebe42188348f5b229445147ab914a22423d4c8a510f91e9e45288668f4b235c46147a391ae22e23d0c8d711591aee47e86ba8f3f23f445e479d91fa22ca3cdc84111351e6642088868eeb2104439477190822132390c89911991c7646588848e0f232c406465d91ee1972367c8f7108d1b36471871c8d93238438e46bb91b61c7200ec7b500391a763d7801c8d171eac00e465d8f4e0072322c7a3003901f607a806b00f9190e2db90268c6f16dc814424f8eae093a31ac7790f7918ce04e901085af027416b4495813e125205dc099017518c639f8630871b1d0c1c64497813e125a24dc09f09350a8603b82a085bf027416f42d9813a0b6216dc09d05b50b7604e82dc8c5f1de43d045cb8ef21e7a2d2c7790f35168e3bc87988b431de43ce45338e8214ca2cfc77b0b3d16763bd85a08b171dec2d145398ef6167223cc07908f105e603a81788a6f1cfc31745358e7e18da298c73f0c65132639f8634893b1d0429c44998e8214d2244c7410a6112063a0853687171d0c1c5438f8e860e3a23fc73d0ee1) (ReplayFast.packedGroup 6 0x22ea7f4c7c1215e11aa7f2c07700e63a827bfca8301493dc63ac8fc29e331d5c74d4f09a3d20d1a74dc07900ea14242ae42d385a6353a74bcea9030a3a62169cf711fca0b4c7bf4db79d3605f474b42d39e32038406e85e70b0a15d42a18075005e007c23f8fe91dba07340e3869508ca3fc477a8ec71e123dac02080ed022a07a40dd89cf100636dc1694ff180e63a9a7f4c07500e63a9c0bf8ef49fcb15f44854fe18eae11fa7eec75908fd3b460c181891da1224635488909faf16b43c24fd38d5e09f46a8cd5107113f0e03b807506ea0eba7b8c75308fe1a5c03b8f711e79227e3f0889e9e3301d40398ef51d4e060c78c4fab8c1e19ca7bdc69508c93dc603c8f7101c2037c34789e50c961bac7c14f5780ee01d41f983a89ea31f1c42a846b001201fa3fbc76513fd0a363fb828c9e971cd439c82549e6316b40ee4f11847a3c2e18f828c9e0b056c775c5b70911221627b888510d93af67fb84789d27139c23c4e91866245ca747c0d501a61e5c3784e8d89663a2621584949d0f034406985df080d3a1608981ba9d071d7c2d24e81862a03c489945998b32412a73fc51308721cea73ec06508c539ee2d5848d0bb939e6739873a9cef08dc3004e7583b2297408f904a9ce7138c21c849697ab17545ea4e718442396a737c7a5111d39b647488a90c4139ae36c8e698eb6168a733c7490ed139962848e638eca1cea72fc71b0709397630586209cb716cc3004e598ebe0fcc2d048338a2214e46ad85608e2f1a0438b87a10c461c4c38d876b20760e1238bc83311de0e1438b876a9c8b07e46cd49058b7a241438c87150d3e41dc3c549058b7a24147224e558e8e1da2729c78303b2075c02e80ba9c9f1d942ab4e4d8d7235663058d590d3d392e1bc81470719391e01e86bd028a14ca722c5bd0b19390e35b860d0d3d26ee35880b9060d2676098838e9333105c19c86fe93233cbc79d869b1e8922c63ec88d28f5f38d43d78679137638644ce80d901ae0d6413989910d0219ec20b89a11326101c3ad847e8f5f257471a8099013a026c4dd825706b209bc1398307126e26443c1836f1332182c31188b10f5e0e1409881da937738d404c809d1375390671e8e349c7f026404e86af04fa0c2271ec099013a0d6413783029c7709bc1c74e399e9e3b2c1738f5a9c6b38d44be46358eb618d271bc2ef1d7138d61e389249c6704c42914e2f8eae40ca2cec09f013616b42ce4e2d8eaa11fa714c09f01321ab42614e278af2353a712c2350839388e7d7878c9c431ea42904e1f8d4e1e1270ec5b90985386e35a878c9c13169c7044e19813202741b089849c2f1e0c1834e058132026c7024e158b5e15cc68b4e1387ba3ed2708c09f0132130a707c60b0c45382604f809b0ba21672703c0d901ae027c3bc8407011938162d9823103b1380e39b838c9c0311f434f4dff8ace37f628085229bef027c04d85a91bed0e56164847d072a3d426fdc3c7125d0e5677583951e6137e630582c908fa1a9243fc7af10fd205604c80310042026c40a81d49bef142c2c54df58f0607624ddc35906052636329873a930b1aac18349818f06027404c89808803027c04d85110bbe10024c0c359060d25b6137830891e71d2c4794969846a252a3b9c773073123ce1cc876d0ee71dcc479494f855e10724a5c5d50bfd2526288858a928b010403f919d0fc500a64c0803101ae05e46fa898512d2261401880d702f237d4811898101b60364014809901360ff41148aff12da07540ec81490b5a0f144a28941129625242b2894f013e027404d847d1eae0eec788496992d208a420c4969931a408c04e809b12da25a47a583bb1e0925b604c809b0b6608ac0ec496992da15944da83d112d125b64dd83d112d9263604e809b1e163d341de8f62930b00c406b81791bea26044c282291a9e26261e189c4930b00c406b81791bea026404d81d50292353c1e28954930300c406b81791bea26046a789a0930300c406b81791302077c0989023130a257404c809b0e9607642d685b31312263428085652085260601880d702f237d481189850132026c0ea8229045625e44c680990136076c2dc85ad130226246fb838b079224da6fbc09f0e5a407c4d089990aca11f47bd4df58132026c0cb819b03a937ce3f089009be31d5c2be901e9bdf018405d4ded82e2142482484889bd70944129873a9bd322742fa4de7885a14242304de580de08f43224de3892e49cc2d58d5e9bc3025c26a840c9bbf17ac2e44ddd820a0bd405d4ddb8e9a1e326ecc10b1bab07e40744dd3821637460fd80e89b9f07e4193841307f937263408cbe9b8f19fc33e8cb691f723ec4734dc58d02189c6e1cfbd0ed536f62d98573175f14245d74dbb8c1618926dcc74b0ed136de22189de9b6b2eec3504db38dfe36c63dc88ee9b5f23a443b85229b5b2c7c1e48b92947728ec2354dab89ce168a6d4c4cd14c211ba6d3c541086a168c33184789b47010425180a49b4316242414d9f80c6056a583c7cd0145121e33482a085a71f4c052400f89ae1a6c18d80f3094602943e6911f0f621214243800f00362c1c0da82d29b3b483c27c483f907e1f4244cc0511131366e04e832d01d11f9e28f87e700fd3666095904b0bbe0ffa3f3c7e70271365e095904a9b2b19743e14d9380da42626c8c0670079363e30a87630e75))) (q (ReplayFast.packedGroup 6 0x440680c876aa1ff138c38647bb8f76149a87ec35f061543e60718238a01b17e4806876ea1eb23ec3b650f386b20c2a858d0b1198943c63448630a1df1ae482850e98f4a240c3c650e788b6426e13f84c8a0f323ac865506d8fc22302831c6bf1bb541660fa80e89ea3116c2634f198d2618c2752c27309913a466ab86229d03159465c4e75a3820c2a736c8e90ed139963a985a09bdb0cbc3764ddf8aca2d526eccb3507862c92442c0f91109375e2d98e749b4f151c6d34d818e9e360251ac0ef1469226e13a889a938f07ac4e3408581f202126b9c67b1ae5373633e8e6c9b9703ec83c4dc98e9a41626e0c0f91ea136fe0488e80851703d41454da9899e377a6ccc0f91b5131ae2bb8dec94c7081c6cc46d581f21b52249c0f70925230e04c88c2942b042c50a4a2b8096418a482c6b9120928a63a08e64944b19f46e448bb81e622ea50ec3271bb125a62bd896891fb03cc47e47f381fa1fca3f7c15d0fdd120e265848293c3080484d48c99c2a298a421c04920d91f8e2dc8ea4890f080c74843b58cf635d219bc333090d0c461ec902a81c3081c42140df81da1f8a06ec0930ef6025c6e690091b9602546e091a71b7e452c6eb872f0e4e2782062c02d01be0b7c01580dd209a43a403a807305e60b1408a8079076a00bc3bd80e124e60f4c26980c500ee0cdc188877903d202344648c6b236e101a096c201025928362ba8f1893fb052481c49c9a3f6125c285842b09010a36325828c9317262c4e4893c93e713a419780e893c3192c33b89e693930f3449186ab13e526f627785f2936f0f241e28976931724f44c583c5132d24a64db892893730f3449149b78d5e28aa4c5c9c90f06024c04b8091079a0f244c589230d5e287446088c511d61e9c3d58bb5095a10f44db89bd088626b44fe8a29141a26e424484ff0a16164c50949b98ac627844dc8a2693fb1e0c118860093731a0472a49b79392262c1e683c912461abc50e88c50f4e2ed43d58093012e16ec4fe8591137217344db4a1d812e02545de86a3145d27f62dd89c9079a262c49186af0126025c04888c50f4a1e9c3d58903176a12b42c88a1d0d7227f250ec9db0b761e0c4fe8f71143a278480b4a1d8b9a28724c5c3c5079a262c357891893170f141e489c9012e025487386a5118a1e9c3d58bb521de43c44c549bd937a289472dc2311cb543c63c18601046226b2877c3c50126025c2dd8591131617444c350eb86b245e2873c60b131d27864ed857f13c2110c4e850e38d2a1912496c3cd125927261e689230d622722870ce4f03bd43761e38934a1b71a3c7164e8387e63a0a86bc75d0b49435608e8023007211947f28462a1a7005423550d197761db2864c7370ce5225e39c83ae8693138c19786ea851b001c146420f90da1be418a913309fa13e4107849f112e0d22862c4e9040e1e5c2f350c38eba14442ef8556a183177c6af50bf878a0f0c5274c258d0219fc61250bd888636ea85cc5af0a6542ce8588cc30d6e3322858c6bf0d7232f2856c7650aa60eba6e3c67b0d0233023f5ccb91b8e32ca2ccc0410fd504b60968598918701cc08088c2a157142c2cf50a981e613440b550a78e76208c850c6170079120e21184a10905427e32d8e928c67092c319444b80a6187c225509b89c2166c2f3503d8b6640f2782c027085639fc1ba8f04a1331d8433646e984860a82373c6e701ce1ba26b9c6091aea1afc6b95097894e013407984cd0842236c42891290d9e21b4224856709ed424602d82109cdb1d243048e6d0ed5403e807876a9e17192c785508f8b6a1202846c5b1200514862808520a1171c9c3c247bf8f7e1e2a109c0ef0425298e03a80790abe038406e8d4b14c6179a844c80b0429421e14182b6a103078c83fc11102c941f60f88164a0f7352c230507985de028a83ac5b7202141be28d8460a0db03bc052506b8b6e345a833c735090141968138582a0c70bbc053506191de1dba82ec5c50f361fe282dd2390f36171282cc6bf0c99414e35f83d91bb541261eb8784a08b1ce43968560a087453c1a647ff9b62432a120c2410ffd37b63b28deca08323ec865503d8d561e12062c073018a0d3281dc18503c60862816d1d106890316070807700e600bc93c80c507a540a63568fc4a04f16d4808c5090901403e35d88e6a00b21548948ff9226600440b24ffd8c1e18c27f8c7350e5215723fec7431f8919d604987fc8ce319d439486709fcb16d468b4f7b89761e127b8c7470f153a9635892109d3710942414de983d2426a531c75d1d35241e2d48784913f1aa424b40078036001c53146458ea611fa1b9c04700fe112c36787c280d301a46f8890a85a71824310428786c21072106c5ab1a2901a603481619ee2057e49d83c512f501a66a785751fc23dec10689d9005e007c169869508ca01d403980690d1e241c4b189cf13be279434b8289050e27c427984ed1d323a940b0815f088e1104853420d85a603e47f08f7b0d2a353c33c856300ea00bc00f8465120e27644b189cf13be1a3c34b89e513e21d4414482870c1213b46f48069008e110404087c1081a191410683730a06227c2fa4ef182c2057c8534de99de235240c18de89ef73f841698fe51fe201dc017801f1ef63cda7f8c0f900f201dc03a80471dd23ce40c1817f099a10847898ed508d607344288eb70dee) (q (ReplayFast.packedGroup 6 0x4ad606a80e504714ace34387550ce54ac60fc8402a55f07ec0eb44c58b721312956c5ad0a714aae1ea9062a55302b40ec4221844203a40568dd6a54f14642cf4b698ed6432c5b451c9a39231e283cd0791ee14a962d98784a5470f345a952a195c215a4522529f992215a453b529d8ec219ba94dc55d11ee155a94cc68115d94a561619294a52f0bbc2cc529588f61a92949c6990575101606980d108094a462fe86050bb20882947c4a111094a36305869ea5170afc43382b8a51308c46825287879a2baa922d1f30ed1386e3a388e911fe386c3b44aa195424912942d25f07114a0e2898e7f08754a0635c8db31ca949fe2218c84a4fb17547354e3390ee38ca93dc44318f130762d98c1d0b4549de33d86b705d149d62db8532a28748a48a1527186ae1072937c56b14a139be1148d048b231a7c7378590a4db1d8439d90a18c2a4282934c8750a450a5e30b8296a4cf1dd440752518d724942932c6b50b4543d63a390f485db0bb43115263862603fc83452618ac6345a92fc26504ea00f292ec36f0e9e1f8292dc765207d496635484c6a4af144c30a91a4a17b110c7df90bca4ab144c6c74b1b87922c6a929d18709ed494634082e8a38b1b6438450618c6a312a176c7a120c10ba617688d1115222fc70782e9249145268a4924899b71d2c66d4fbd8ed23ef47074e238d661e12556c3cb155934863708357238a03a2420c841114d347671188ce9a37346c68e8d20a49f15d468b4d6f9ade1e3a926c6491c1d46c633c8e2ca0ef16e48d84791a49241dc3c8524b82ae0e2a748c25707190bb630586ff05ca0bb4748924895430f245504625887a1892922d24516812d8e1e48b62a1d343a4924c60b0d41491e33c847ea48b0f3456c511189c64442920c6790c8945de58591739cde1a7a427c079109d2cd68b98b34953b45dc1e48a9ca2ef45dc59e4b35a3562cd28b9c3c922e548fe0988526a47b208c2314b3795960f3459b512b888614848958626a477110c8cd52378ab6157427285e69f673ecc3b6523588f6390a919c6b50b7645ba918c88d111e23ac3d2876b0e261a82917c32f21ad48ae28991569a1b34342c6522989c247ea913cdb11ca94896289873aa447420c428522187962b9290ec15305020e3290dc7ad11b148662778c92a42f480c90ac06103b5484e35c9130a4231cb423f433f867e1bfa906c69508fd347635b8d1ca4171ae43a7878aa413138424b520791de1e8c3274dff826a37fa14bc2970ce548163078530a2c31a9c8b0520383ae076c08180baa40314047dc51ff89de1ae437e51f9804a00ec23051f780b60aea677c453099129ee6778a7aa3eb15942b48a709b6b36d43b54f51a012155a05ac5b90d5a02d47a84cef8ace32ba543ccef0ad62a1a5b4c74916d1377e5a58ddf168d47ce3a3874b0e922f3a8f8c61304ce13228f7c4ef1689190e2db814b0c8637bc0ed51eda3f647ae27084e322dd47a630686b70d41479e1e58a94a3cb19cc336829b0dd92a8655083cb1681478e0fc81d6a3c3033c06b82391029477604d809903b509563098254a3b708e40ec5143a01247ec8a18560a3af075c0ed81030471475619182d89f831ad445f8fc0a3a304e484282149c3f1cfc70f51cf8856125a8e6c6b91ee1241623e8904a39313bc65051c789de33128e2c22d0835465e0a59196a3871d8c14e91c18c1e1a2433751bf9b66432a2c9c1b30b2546e6215849aa36f05e42b051b18d5222aa8d7c7630c2e1cea8d6c8c111d6457a8d5c3cd159126562b18994a19b43343b651a99f7a1da28d2c7610e75468e2d4850b22db019c03184809bb71b1c8b690771bb54686346870e979b1aac5e64dc39b8639728cfc6b51031466e72e8e219c4222ba8cbc22903b946562218c80a32704d42914cdb86de47f466d518f888635228c6d18d07920f3456e518d95460f2c5a1518b8eae1cea8b3c5b10bf93efe8b388ae8f3b1e744734d098c121d247df445b8a6a18c422d8d08a3130d9c20b51838d261c428c0c763075d45f62be8776a2f714447275177879a2b4a8b9c3cb152d2a761e58a9ca2e31d940b8855a85470da415147598eb240ca8b7c7530b45457e3a4915ea2db1834363869e9c3719e470d8708a2d71ed412e51678f52149a8b1c4390c31458630786850c61457e33e876aa2bb0d74388515b8862137c24b515984e60c12870d0e10abd455e3bc875d0e75454e3b08676a29f1a045a9514d81ca101280cd0190b25451e8a38dd8a29716d422c8c72a29323043ec8e5ca28f0f241e28bd8a28b0f145fd514381ca05e28a0c03700720b7c0739272a24f038c0729126a27f07fc2014d0d91163432630c56518c21dba5efc3c517bd0e161b78384a27b15943b488e918c222a438c862304ae43ca89dc513007944e609a9154a26f0d7418551358b7222aa898c74f07b21e32897c74b0ed531862dc88e910ee3182896c43d0fc5403e3068749201d44ae3d488ae84a7094c1228630a24f0b7c01d9272a1a31d248688e42a24b19fc8869079a0f22402891c57b0aad44862b28caa9ccf19fc733511d8aca32b288dc7350e52155a88cc6bf0cfe414288bc8e90ed54456474876ea22339fc939510f917e234437e510d8e9a1afc3c5510b8eaa19b2884c6b90d8e32fa68dc6b90d8e346a883c6b90d8e2d92882c5150e75440e28a81751a7d) (ReplayFast.packedGroup 6 0x22da8ebd1d703ee075a9d9c05702b548260838238a1e310ac904439b8c1e43c2037c06d00de0e6a328c67d0ca11e2e0b482b68d871aac18245bf8d8616fc3c541af82e206ba784c0f71e1202029d8d3a525b6496a9d7c4cb09f14eb60338282a7571b6c33753a98cf23f82908c27724220e229d3d2e1007a04fc1c553a58c2a11d433953a382ae40e29d0d31b0ac14e7e3a486c70f1537ce39a859f0b1610e4904478f9be61e3a57dc77b0b5a22aa579c4e10929292639c872d0ab5291e5798a490aca291a57acaf515f6159c5254af38ad615a45794cd18e8633429cec6bf0cfe384a9cdc6fd11621882997d32f1ab9266635f8998a7331af42445263899e07cc931422384460fc420a5397879e0a141d553958f46240a9c9c27712cd4cbe1e7932ea72307cc1f19368933319ec1da938f11520f3c4688998a71f418c32483b4a71b0f8415c538b845210529b4c0ff099e41a2990c60b0f421e949b48622a37f1ae4990841b067246fa9c4c361083508363bd820ca21f443c34f4f519fe63d429c3c06726294e162ef92dc9f47135426784dd1f454e0e1e48dde870722a443b8627070614929c0c0ff07d94ce6021811301ea06ec99c807ea6ff07c483f537d89b2236a9bdc4cd11b54de6269842508d54dde2f681e705151f9e02187e6a6eb09cc15b50ab8b5242aa9b8d37107654dce144864e9023136c11e8810982b16dc60a5371879e43d29b7c413057d43362b290cc9f871d947e1536d8b7623ea6d8cdb10ed5379603b80750e531cdc39483ae943301146f28a189b2b36540404daf9b5e1da29b5c8a9117e35d49b4d24904ae0b0c18253458d560d8438552b38c1e01e403b92b2a65f0ce420b50678d5e419c26452a79bd60b7a6b9c74d1ae5372e0248dca9b8313346e0508182fa4202236c75708d9439e3469344898b02e426250058ef2387a785c6b121cd230e10388c2945703c4515434d8b4e0d32782c5ad254d20ae357932e841f20ac1074ef1886e3c12165c06d1de1058e0f3816281830b2c06044c180da401225fc4c10f0612fa408c64b10223c2a9b3c04700fd28ee0c18dc11ff21fa400c8005147537a60498de886bf0164817435186be0d44074446d8af211b258fcb7d078a2c7a9b2c75b0dca16929b1c57b12954d860328460a6bf0de41c5535d8bb6180278cc6a71e3108be36f822ea6b74d5c2d285a10832105c9acc3291ba54d5e1fb83f501d14d561fa85a5065245e25eac5af17a944868908c909dbf3b7c754817f1ded23ee47d8e54a6a716f481550fd815a43f29a8c0d301aa1bb29a7c0e301ca1bb29a6cf591e563b244098f3ea6671a9c349933304ee4b9a8edc09b0132476a9a5c09b013e162a9a4c1750aba30ec2ad534782ea0eba974c4d50b123a6a2ced2db25d1046604d809f01ae04642ce416d82da0eba9a2c3550dba1c3a41dc6930d4e20ea9a1c10101754d0630884550a6d17762d685dca67f14d4318861108c14cf64ee856b12194296852808ca6771cdc39483aca67342dc3e15337846229728c1c6a723051776956858b0bba080407453358ec619ca999c6a70d2620ec8a353319bbe0f2496252d788ba4b5a8f0c5b723ba052c8f0532f8c2609ac318425384a60b7a87cc0d321f14cb60fa904a98eb01940ad4bd797ae31d2995c51308754ca62cc8ea2a153013485452258eca4892993d2df0e194bce14092f29e8f07740ec81431e8d33461ba8d8e905f15ac668434d8b9a357a166c34d105e0b3287fd0ff011944163b091049e8f026c01e4f2583f24bac11c4e379e8e38dc79251db819e035c8ed5315813e4c52992c149044e0772816c3d907aa2a92195c34d011a40b41955323829208e2953c1c3254d398e19182da9c9f14447314d419a82393a990c3cf1f694c7e1e18ac6905f41cc41782e7068922ee02688baa63b091416e531b83fa04940bc531988324c5e0ff904aa2a303140ec81dd0136424c08f915100ca023498ac42b00794c4e5fa856517e14c4624d86110856132255dc3cd078a2aea551c3c7078a2a8a987c36106154c3619682dea6170f745f8502da0e640b2984c69b059d424e01d80370ef6412c84980e5260f49e40465305886e1252981c3350de130ee272847897af30ec1e88bd6a603158c2af52ff86ea398a97ece930e1d4be62d6851903864be497dd2090b154be62d692ad0b3e125c0e18ff6a5ef07042cf50ffa1fe47ea97acb9d174215945d547738e8e1dcc8184bed878e0f2c5f652f39f964b849794b978ec64b6c39d4b8197022e5a979c14307154bc6021807ea5df10a497052ed97da0b246384129875e04a439d52eb81a6034420152e98eca4412973c6310e6e0e22972c6310e6e1844309838d25c7050c01e52e186ee0de401e52d788aa4b5a96dc37b25b54b7e06980d50de14b7628892aca5b70df401e52d9a3ea29bc2b58c8a9f671d1c7d947bf8e8e1efa96bc15725ad4abe95791d6972f2fac1ee8b9694f729ec64a4b4397da0f145a152d79c960e341bb803ca5ab055c1c752d38eca14541be873a9c8f16dc72352d183ba076c10e904aa59f333c960d2c1192d4b3605c8e1ca59705c41d452c982920e3a6a0cd410b054b1e2b28b72a58b3134961cc3f0aca310a960c56519614afe115860297030f641ea8b80a57b05dc69f52bb8fba240295cc5b311554ade09081230e75)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3afc75a82e31d753a5677a8edd02fe3a9a540cedf15023b3c0c68e989503061c0c08e9494ff29fc540856515093abe77f8eaf02fe3b8a406c31510193a5e1b08416862f19ec304939a84830c5c1204b819d2e2e02a21c50b0e8e352c2408563087a46a2a20c5771a2d350e1bc81431a8545963bc9165080550fe35784c8a87b1ecc09c508b8e3e422aa1dc3c7165150e601e86bd286f11449e952cd8d624b327a4c6af04e60e6a794c4cf03e610326eac3351ba93c9e25991b8944b28947a482eb1e51289617782e71e4d256607e89588fd71fac5128dc7199550ce03093148b9317bc2e4542b808e3b92a12c07901d200d423c484f8652213a9e7c4cd03c606149e7801514214f3e0c293cea2e7138c1949172a7f72c2420a53cf83c6130242ec4cd10b94ebe32d86eaa61310a484f4de183ce3782070c40901c119ae7fc87c701051996332866b0e75401e0f39006a5ef16142e251d981ea063c03f51b186364c22260c4c108d546ae07c91dea34b042c1f45007899e401a8b9c073021203a285fc1e506261032816c095063244ca6c8c8231b213c6e0228ee581f20202633c0ff0df613f2619c4db08dd0c7e27093fa84830254120428d81fe0c7c1464c2b8e4221c2511ca230ac1263632c898c96871aa47294a7ba5b229ea599cb4307862cca56dc3c517b92b1656d83c315891e76355835d282919468af879d0ca12f3e9e78c3307a22f3a5e4cbc918ce0f446154e9d9d3a2e3c1ee8be29d3b0f641ea8b7897af4f3c1ec83d516f52b1e2a3853d0e752abe5578aa715620f7456e4aafa05a2abc1e88ac697033c6c74e81871dc92bd65c08bd68ca318243284ab787862ada523ca4715e934e696d8d389f8b05dc3b2855a9ec316b497b4a59879246aa526d0bf14b20f245264ebd899a17c427e494581da251271ec4a11c7a1a6c4359185090938f625093ae908f07a44234dfb81f213f4907807e9b27461c27c4a119b26130400c846a8233179c08c80e8941f0f648ec49c3988e0f0c5fc49af8a124692236c46d124a0f344e189af1c8224fa4e1c46d07860f2c48d498582ae270a236c98508d925e606c80cf057a25e415f49c5853a0afa4e1c5b723b926fe0a491dc934f13bc2fc496d81320274355896c926f026404e896c9227244c2b48a10922324442b48a0e88db11b44fa491d8b66400a236c91d127e11b433c86810cfe278c4f4860f27d6269a48bc9a7122e0f1c49b49a7878a0f3448d41bf81fe06fa48ece41137e25f44d383c7130a24724dfce4112fa27141e1846d137e1a044e149c59c8238fc4be9433134f0f0c4be495581b2035c203942488db11b44aa499388fa45cc2c641198ef6036c08c446d88da008401a8033006246c475e497984de0db24aec6b11f8911b6236942b12a911b66fd846d01b2035c0198679054239041fe89c5134225e44c98645134e25747b049c588da39041e193a9138937ee33c8e2d12a9262639687370cd9255623689a112aa38f44c449559bf62682236c46d12aa0f144d0498586ba026404e8984a2fb3c5c0c18eee9db305fc76c495d87aa0f644ae446d8cf245f440a8679286e035c067846d047150de06c80d71fba11fca128753080d50d61f98416a8670f1c48e50c98e5a4322a18c0cf00420842a17c1a3042150b64c489a0a85719e47ee54298a1215cc2ae54278a5e119291cd1bb247150965dc8e34a8470a7433987370755116e356845aa843356c261541f807600e41bf462589fe1c6431293d2a83b1ab429b541b853a0d7434682b8a83309bc96454178d5622aa8d4d1a91cb9393626384c3087a11ec72645cf891a173c29c4d478d5e351a84dc6af08ba426aa0ac26f0609216e2ef885aa82717f43c18708a823110c72e540f88f64a32a06c10710cd502e33b869882cf04440b348dd91ba4de2a04c2310bfd285e50b8620a80f08a420e5405a15e21127bfc0f326f2128c7bf540383de41fa9b3c0f926cd5006251888492e3178c4b8470b994e3a0464646e18dc21c2a9ffc35505320afa9fed3590e11164623e8590a49b49346ae4db58c1a1adc33f8db494031d0450053fb886e165c93953f9a56e00f29fbc36527eb08b420e53f387e62ee29f8cd491cd94fbe12b838e9167009445953ed8d5e0c2a9f5c2730d5e18c22cec59d00791a1636c86850d4e1c229f4c3f31cb23a0c20c841726b313a49ac53e78eba17942d053e58a224c1210bc5ef042d03de03580f7061e06f29f1c40f062620329f0c50927bf1d940b8855c920f1d043bd89069ee316f47b851d18222078c8e853998b6e4e629a1c05526854f76983842b0119342e2848d0a9083140430584430c4211f442053db9c2a16bc2b993d980ca1222350c6b90d414f5e2748ef6a7ab047c091859ea7a716dc2404f619ec2190479a53d18ec20a5c9d2803ca79f31b45f283dd17210a3626d828ca79b03b4040523983ca03f491c53cb8dce1bac27485a0865f0cbc16f53c9853a0ae26d8d3570b41202634b87768e0336c4380421b81de210c404821a9def0cd43764e979d2e063c0c18ef6a78f04540dd53c59bd60b629e1c4e10b363a229e0c1e3030601f21a1c2e7061e0d0a9dfc62d27594ef63838218a77710942698470a773008c9dc41bf847e0b8c0df53b98072118a9dbc03b00720dfc4115069812a0c3c1719068a76b1dc43eb48b781fa) (q (ReplayFast.packedGroup 6 0x145c01e4cd1886e3342a49c4d10df213f2a48c10b08260db276cc60d0d6e264a6dac7491b6921f60c3887c9d673b647514de181024f340218eb29a37346c68f4a83a6f62a0c50d49f3813a27ca40ec0931039213626580fd1bc22132a47c4a10d3d3ec633e87492351399e7d68fb122612eee7338bbb23d152362b28ae4a7f301cc02b93f8a9170e8c2234d238fd61a647c24cff99fe159c69154898b4a4d642d04f3183aa3cc48384f73812a0c3c899481f9f0e3cac7b9881f1e7d34766968d1ca45b3a6c9169378a8a339641f99450a90f1ce4286850f24be305a7dfc4431f7e3bd2a42c20109c2413401c92788cdf1cb439b866ea907138c24b54418eba10a4448847882831424a20857727c205042148488941f283c60054819bd60c0aa3fc68d238951f60fc93e6a3070d748c145d78bae3f128a7c099060534e606c81710af64f6c6b093e108524b6c69c483980ce20e285dc26304e200f269cc765217634e274ec0d9080535862848d608ca31d24328482fa29e2d521adc569105d0c7615591a706050c6618e83191e5d04661a7835b02312f2674e8bc89b571cb439287330e724a9a448c5e31b55053e3a08890828305040a7803ca8eb0784a3a49238e9a248a99cc1e126714f3e07e93cea3a7078c8e94ebd81fa3af24d7c741135d0d0e078834281ef025407b538189a24e0297cc03725f147864c291e09d37134c74d547b8d620832336c7610cd945ce0d187faa16b027c8b942cda16a0b322e7c5a70b9d4f5e3cb93d68d870d8436153cd80824f329f0c57727c14e963b093a4a8f306049bf530f8d564c3a73bc5b11ced317e2d48c5e92e31d744b853db8a124f6a838c1fd20e1484634a9210a8ef1de4393872f0dce19cc273877b20123bdc046420f81f6083a778c7651de10d7e039835e8bbb14442ee412986fa04a297cc02325f148be1fa922e810b063c04252ff8e864bfa727c77b1c9d46be1bd91ae886710a42198480a0bb417483f502f80c640baa3ac0ef042951ce2d88604a8e3091416b4f1180c210ac2598462903f192c788881f237630caa37c59b1fe5225e3958896a7e305540a290a09d233a44313500d888615949f8441188224032a36c77b1fad51ae35a91c2a8cf1aac50050258b6e409288cc3dd2231509e9fa9356a8131d4c81953fd8db23a0a8bec245065d45663bc8a00853f0a7c80e429985320a7437551378d6228026d9cdb30ed5405e2d99016a03b13a43764f1f853a0ea269ec5b3281134ee35f874d123d34de2bd855e9a6b099c89b4d318d5e0d648ac4d2d9a5a34c43638d369a5b1ae435f8d2c9a3b34d469e86b71a7529168be8ea283073c7c77d81831d5928661d8817892471834363864e8bc317847b046178c2e0b7a48fcd1d0df9235e35f831691434ff438847db80ca509a348c10b047117e61e28a968beb157408e929a832306442dfca97078a2aca28ec69108810646717819088831a9c318419195da055c57094671592259c22083890ac60ddc0c845039e263ba40c18ea08323389c572875708fe436c0c88339082e10740cf84f3856e111e19882a088830e24396901e85970fcc75d4289a8a216820c8c6790d1e1a5449089251246247c5748ae70c1237c45229467159216fc578819104162acc20c841d07e60d9455493570ea20dc48f585e3270a45bc57186b50a02235a0c8c923123e16fc5788609203a0fcc5598aa90ea222842fa85f90b7613b4279916f0d6a1bfc46888d3115235248fe87db0fbe0ed422384410a061474327823d0512286416581909143227445091fd0f72140437f8ae328d31ad442d501da03a399435a85bb11b31bfc90d85f48b7f18243a686bf0dfe234446988cf11b235243ef8faf0f5a11046e4864f20c616fc886846b063a0f3c0f99129083244cc10584f30bf1519e1e18ab2a8cb08cca2f51fd86e247f2a31c25725914ed60268449276a0292a30c56b206151663408cce9bcb3794a2c946128bf0d9420e410d86ca04326f2c7971bca518c33c83cf0d6a517aa31d0db28b9379603c80770f2e081c19a84e9080e379499a9302a8c30cd41038864a8bf27dc7da89faa8bb1e5c27493029477133451d545b83c60852a2cc797040e0cd4471809b0806076470285ad21d91c163828784a8af062c44c533983124ce2a2ad35727ce08ba2ecc75b0bb2514e37185a2a8a3106420b93590b494bbe03c92eea89f02841738e36a89b00dc01d91f908b61192440cb4508862d1a324d20b0c92397205fc56d11021ef4857880b08d6032405f821490c321842d0544b87a20f746275085831622dc84288989b4313546d054499dca13347f4544783b201740eb544580c6017c0ed539b94c24de289dc12322754af614c83ef2595241e3558906a2ff318c13e943ea07f1d0c97093070e753b763b0829d207e4b2c0b887390e661c9439b855b0aba4bac272820708ea03a45cb832701123b7415b4b438d562d0a89bcc630a61423e27786fc9cbf22a44188e5f0c451b863558271226d0d561aa86e09e1b1aac1b087109dff4b841c64e039c0614c277ac4430c413b8e22c908e9dbf259c03190388cdb185423a866c9dbb018c02c81ac877b3d947a783bd1e193b3e13789669d7f1ac41854ebb86ea259c8bf84169d6b0fcc4954ea797e63a661e18c409ba3179495e4a25813e13846e842e3944a) (ReplayFast.packedGroup 6 0x2b9c62283b905122e8c1fb83f5042632cc2c885d90441164665b8ca70b1f13bc7bc42138c1a1d44109458797f62fdc5f88bf307774904221847d108248cc6ac41b5836a31e46428bef1906320463b8c7d0a02182c34089cb078630f41dc8b9b0e9647f488b43b9803e4fa2169c371201d084e35b85011c8645dc46083b90fc106d61698bf1003e32246488c93191a325423e858f191e1d6c1e18c3f0d02182c4e983c715c251445ce83710e961b341dd86b51ab2084c22281b48777007c4e985a321ae17942f18351284d084e23e8c93221e164490c85bb1cb6322a0dac01f13a61d6c61f83c5168e51445ce8743078e2b8423e81b30b0e06d41dd88af1762322c46088c509de23ac3d387ad09563f2410985f68d9b182c23e86c90d9a1e943d58bb107763ee22c7cc93235a390a169c45f05a6163c4f889d5078632846254d3588fa110c77e4ca199420f1c1e28aed16a632fc76c49d5803e117c169858f13e21d6c69a89d519461a041e18c4128a22e7c3a5900d193217544444d3588be0b4c2c789f1078634d41e383c51db219e4340882f141a2bba76cc4430eb63b6423e8efd908249946ac4ed9803e1d6c4f78cc715d62d443a19451174e1d2c8068cab0bb236a64579355044203441008db09a6b110c6248c4d08fa1a046ac88411a1b1ad42dd8e6893e3326c65a83c3188a32dc65c83c7078a2b9c5a689f1197f19e4506c26f06b20e3c160819f083927c600f89e30eb651445d1874b13e2440490049f1803e278c3ad83c5169a51445d1874b0e860f1c573847d0a0206cc1dd88af194e13bc2b28d0d0ed216ec4748fc10b4522be00f87790bb216cc3c282312552511c6fa93571b0e106a444c01f0eb639a42ec85a1066a39c22c7cbfb17ee2fcc5fe8bff08fa110c28086811ab248ec35a89ec85a71fac34c88af141a110c1698ca1198a332c65f847d1f6235648cf911c85a7110c1698ca31b9a3272169c443111214041698cbd1982210491d85650b76158c69e8ca885a714042218787293a0b4c787858f20e23bf2444c9f1078631041e18c4908fa2222506cc9b196a32e465b8cb30a0211f48688ed90ac63a042b485bb194e4afc53948af97f62fdc5f98bfd17f211f422188898d6e35622c7c8af0f52229c44485010a42163c29281f128f21fe43cd8da91f3927ee1e18c4a93ef463c88a49ed90324c4a169c60905a627b445349f18786311a4f6c3b9076e1aec7c787490ea20fcc5d549e597ee2ffc5b78bf50e9640324efc3c5169927665fe89cf878e2bb24d5c3c715d1258e4b1897b878e0f0c564496395660f2c5ec493b90fe2fc2490c87517ed242e1e38ae291932fc41e38ae0912f523c5fb487f878630fa43ac3c3188920ce1e28b489063325493f8cb88bfb17442fe4385803e4a1211ac443187d05863ae8d5f263620ca0afd21b211d03164ae8ab280f3007c69a4077a65a077203ac01f02a64b8a016c0372659007e0168e27003d01a692e8900805b007c03485bb005a057ca5e8388805b007c713801f00d216ec01680c500ee095c03c807512c628343ab8561297a3f844e784ff071619e4098852310f621d43d0897b06e205844f287510d76182490889de82c3007c95989df1c1e27b2016c0c5005a01dc12b801f00f201d47138a0d0eae01a42dd856109fe242c4e78963127604d48c9887f070903160b0801e80ef158c6a7801f803e26ac1ac8921078e25ea039c421089100be13e86af25cd00b6a53815e805708d420c401fa95200ac03b8073106227dc2848897057e0adc062802f003e00b49e993bf0c5a44dc2314897a94610f41c78257207201dc03982bf04ee258c4ef874b1a123714a5689f0906327dc01588c90262276403b807312160afc15b856b0cf2095c44b89631f5a23a4418838502ae24ea015c9ab146227dc4fd807700e6276401589cf057e0adc13b8fc30aca19e412b89df12c61d2c7de89ec805726ac015801f280e056a4fdc9ab00ea01cca618229034d225e4d5807700ea0ea47ab8897079e4db44fd54c3a95201d403985831502242aa54ca31135551862dd8d3c919315dca5488c8a4cb16ec9324d778ad6518487a88f1079e1eb46bb8418a96752cc1c654c182ae305c39c93d2a97f055c60b87390a6552f603c8075208952ee3548d14a97316bc80154a7935601d40398229294d45261649148a96f095c4ce4d458b52351219fc6b7067d52d6266846a9b6719fc6d954b38e721202a58c6af140152be1378c16a95b1a344f24db38e921adc6d94ebf81723afaa55c0bd00fd52a60a8815ea94f05240d354a583ce085244bc07900ee01d444b8d3ea947055c9e98739071526ae4d583c312f552863558d14a40f1824903549f8d6e1bf2a4ec6090cf61882954c22d255148560329214a93716ec2c6847b259935962bb8d650e723052a05c2a72815523e1e38ae69f2f0cb46d54f9197de13bc5fe4f538d6e523c37e469b9f2e3e4434d8f52a8ab51549ab90d6a933128c06f5497a34e0c1282cc09b20b15256a468aeea60b04bc0464c2b9422345c7f287831ffa118a508c46508c213063568ffc802b284400a84c08b2f165c2709304909b17bc42646d7a92630ac26883150df21b5a107c4d1041d3fc63b2855d1fe21cc439c859c99db1ae467652258d7a12022ced2250b39146628f80510899145e3bd873b0a32))) (q (ReplayFast.packedGroup 6 0x2ff425582d30e8a0ba43d28b6e85d316ac5f8897d0ef21d2c1748b25079a2acc35887850172173c89e8bf48b9f007c38f87230ba2173c73b8db085d351ec5598bfb28d20ba23a2c2d317fe12ac5f8801d17de1d143d2c5df1cb11d165ff8bf713ca2dbc2e8874b0dbe158c69e46dfa31e39b2169d14717b2007436f947b05a51b7e5f88bef0dbe0f2c7678ab28dbf2fdc2218bff09562dbc3a58dc317f503167378a7a81634c4c5ff401d803a031405886df0d521de43fe85f88dbf2acc35487790ffa1e820dac3c516a902c600e80c5036a007c70c897128aa034c6c680b105be091498746c99d02329a326c77912ba1c7c1ae8ebf137609142c9c2df065e0cb42d2458f817213140ed847b0b2511161e48b4c818b00743bc864d088a00740628bfd139e1cf42c740c58e8a11143d280c50bf30f1c2fc40c5803a111406287450f4a1b7c3a98e350c8a19e47f18563078e2b8c2808aeb233610f43d38131032237f412b86c88f4f007c3bc87fd0b720a241fb838b071e1cdc1bb83791b2e511401e901303b64d5c25b889126551e963a88bf68f430f34592475197f62acc93b90db17f11d16222873d0b1e007236fc779087d1b361e28b52818b111439e801d0ef21a7c06246c990f61e84707469f92ba25ea062c73d0ef22f641e580c4888b00743bc84450c9b0dac5f8463b86b23afa1b5c3c7078a2b841b58b46888b00743bc8507088918d600f94508a0f141c2c88bfe8a0f12ac21f83c7078a1a04576836b105d12ae5fb868117f911160da801d0ef2111425585070b230f1c1e28aef06d62d52283c01d036a11142558779078e0f142838ae306d62d22283c3c5078e00743bc85010b2224fc54b86b10172257438f850718c22d2a283c01f0a0d16462c882cb8ebe0b2a2c8c7430a020f1c3bc858d06e21d2c2c78aeb0c1647f435d88e9114e1da470794632541163e3bc895c8b1b257455444ab97fa2ffc00f8bf30a0225f43bc84ab164a0f3455986b101722574630871f17ea141e1188dd701a203942ed8db0895725f41dc8b6f0e962fec2838ab305d21ad44f684aa8a0f25f41dc8b6f0e961d0c358908d262612ae7de94b71b5d111600e877917ee10fe1e383c515ce2d341b5c74312b906d600e81b506d50eee35880b9061106d64bd86b103690dae00e835797b206d435882d387962aca11ec3c3042508865d486811755084e6258681189906d63bc87fd228d007600e9409036900760da801d18f22fbc63b8213187a088436c83c7179a2b7a110c23d0a0231f46428c7f0c1219f43a48c8104421ad474182d3173508f64e5837107722e6a110c7e10d76230445392491c1e0b0c16482570d862b7a109c3c317dd00760da845f044216442c7801d0db239ac7419229042632246518b9f0e9608f433c9345121508f6806927d1931084e36c823d1cd616ec36c85010426331c23e869f0b1a19e444793450f4a1eaa109c501088618d41fa8e6b0b761b6474182130cf24d1416d835708fa182c2c68f55111a0b2455483710e961f821abd345078e2baa109c01f0c6a0fdc36c8e830eb634d44f78ba70e96403465585d906ae468200ec58f003a32246518c9d0cfa1d248068c990baa396a00ec58f04263254647867d0e92007411ec3c7179a2b8200ec01f1922182c23e89cd13a6274420486b50dbe17dc94691fb087e111446088c50fb21f7c3d38d750c9a193c11e83bb0a0e0074a2a91bb01a20dac23594b509b212ac0508813045a34846f28f5e87770eec4c942138a02084c6638cc10c161a7c33c86c90d6a18ec741934517562bbc1b8906d1bf11b26305847d13264a342dd88c11cb22eac1b887510fc11a7e30585010886397469a88a70e8a1d7c35d83711755084e10986790cfa32f434f86b5268a26aa34fc47d08864a3446088791cde14842b48a74842714041098443197a18243a48a17201a0dc46558eb5174d163e64d8c8d1972140465a847d0d3e32cc36c8e6b1d06163c2dd8ba30b1a22344758db90cf24d14a47469f88fa140465c860d0e921a7c35a8e830b1e2e8c1b891fd0d9223a43d286a505922b9c3b4867926891a7e23e89930d3e16ec4608e590fc20dc45d1459184423a6411081b50b2221fc28086cd1cd616ec1e18c4908fa21042c68679111e47143d286ab1bf22b223d5cdf915dd1b3622183c3189a31246238fb10cfa4b148cf85f788fa35622c8c8750441163e7408819194d08860da8bf717e22fcc5ff84430a022fec23e822117f21b6473589ed0b76148480d858c844319f4109c75d1a6906d600f8213036a31e45f78c81078630f463b850118fa182c4e58753078e0f141448adf168a3f8c1f9856317360dc486d82208b0f007c14483f726b60d449fa422198fe1d4471d86bb026249a2109c1b50b0e084c1108c89193e182c1e383c515c62d247f186450ac619e47df81311c750eee3f085bb06e239645ce4221836a084c11083bb1926274c305847d0b0e47b41e383c315c230fc32285f70b22163c64545f78cf2324c64786b706b2443c51892191915088610981b50b0e117c1108cc48b23007c2ec87530e7a1de495c8da90d65088600f8c91232a27bc8f683c516a23f8c32285630cf244ac290825710f60e3c1c487a102a61ce439b949d25c2408465e4213836a161c8f68c8d196a007c64d847d196e278c3a983c70786) (q (ReplayFast.packedGroup 6 0x55c3bc85b70e821e14180838e996715d481a4ca18b6e1d04299848902aa2f569db84628b9700745ea91e10b96451a3d0d21508c518be3d08ab28b97172c5ea801d0b6e055c4b1826f283218bc1c6436b86d62ffa317d2af0402177c6cb411b823641cc31745cb8b96451a647c699183b0af447082b88cd305540a287410ef2507c4ff8561139e215c07180e504061bac3174643857a0ae402d88e08b9700740ab9039003a289400e8bd5183a172c0ab85b70902359c1bb83790cd2190a63fc0d11bdd190e0ab85b7259209d449288eb0c86317c06880bb25a119a600e8bd5183a50642e5c1570b6e1d043bc8a2509021d742e58c7d0ac210cc9848e930cce19a4977806100ce016c90a81dd0576139c08586e5176131f698d91d6983b00749d18c1c895712ac5ff464382ae23ac43d864318be412a60ec01d0b6e055c60e886298c706d45ff4c6182d20bfc15d42d381ae038c1694c1d83fe478a5eacbd50039007e4c281570b6e1d044ae827b04d248f400f497d92e225f2106c5b30419007e00f922493e7007c4f94bb1803e41625cbc01f1fe12c0e00f935a8a2f007c28b459d803e16720a0c01f02812bfe00f8d38952f007c8174a25803e521a50ec01f2911285e00f90ba8233007c08c49fb803e4fc2450c01f11410a8e00f82a293ef007c77f49f1803e45fa4f6c01f1449279600f944c93ab007c89d49d1803e42824e7c01f24d9273600f8edc9357007c9d84993803e40fa4bec01f28a925ee00f943292d3007c6c84925803e4e1a485c01f1ba923ae00f943891c7007c5cb48c5803e318a458c01f1b6122be00f9398913b007c9e84351803e0d4244dc01f26ad223e00f93a6845f007c1174889803e4d622eec01f0bb921fe00f92e490f7007c98a4875803e3d1a430c01f25e5210600f8e469027007c97047d9803e4b5a3d5c01f25b51e9e00f92708f3f007c92f445b803e116a3a8c01f214d1d1600f8e448e47007c90f471f803e374a389c01f1b351b8e00f8a1c8d93007c58146bd803e2bfa34fc01f1135193600f88e28bfb007c7e545d1803e3f32074c01f01d100f600f803c8b23007c35e440185621c32109d12d1cb9083600f929082c331341e48b54803b0584a04801d042616ac0b086a90ef2193468a85f90419084e00f821302c20074288875d0bbe10044b88f611b6208b49384289a942277a109c21312f60832109c01d02c2084c2d687790d561e14391871f0bbe4e147b0915b1a822182109c161041a00743bc8213207a25ea109c01f1c12174438f8c1c82c3007c10981610b2200743bc85ab0bfa1d4c10683c70bf22494165864505120fd428885df1cf637c442d90c10dd6196c9d0462184ae383a2c8c21302c21cf410687790d3d084e00e85df0426058400e8df10a2239941fb8e590ea63c149c2817922b61582109c20d042627ea169c01f01ca39c2109c01d0bbe1b240b0820d003a45bc35a82d3078630fc61e8c430886312430592410c4222c48474161841a1de410981610b2114e6358900286d70f0c62641618426083400e8161078e0f14576947b16a50ba616183391375058610982e9041a00740b086e30bbe007c2d5836b14f61d742008e7b1b6202bc99283c51bbd0dae72c8779078e0f141b585390e962aa4a3d8b128a730f1c340876911d214e438985f88a7322fc2d587790e8651ec2c68aeb0c1647f427f853908f6216c35a928c8e2723a42ecd12d1a91058600e82130b56174470486e31cee17642e881608dc70074109820d12f651ec8a34213803e0ba400e82130dc6274c6498c77192a1c4c64587450ac629ec3ae85df10b6430c27387508e8b1a044e983b9173a1d2c64887690c1646a447488ef11e222fc3dc87ad1ea6423c4de8d0d191d1b8e00f821308be0ba400e87130e8a27e46428ccb106232bc27786e31f3229ec3ae85df10b6430c7cd84e70bda36c41198f208dc7007c4fc85830eba177c42d86b5062e33043718751a8ca36c23a2c71304260ba4106801d0ea2320c656911d0b9e1fac3ad89f50e8a18d43a58ba88ea31d442b190c310b6139c3ae856513ba0f1c2c3948c8ea31a0421f89cb07722e6c3a58c810ed223a445f885b270a1ad4a07474599960f1c1e286df15da32fc5a94713803a174472d8212887f1a044fb4213841a21fc174820d087e0f0c61e8c4d258a084c2e78c42887f08344fd801d05d2083470485d1078630f4109844318923974453879f1112311c91a8a2085d308343bc843f05d1176600f875b0bb236c2364c87504190ba610689df041a32341e18c4518fa32e465b89e307722e8c3a582e9194e1b243898679141a523a389c76911de23c43dc87ad211e26f435a85bb196a39a435b8cb285d308341e18c45003a174472d420d85d2502410643578e323bd2174c20d17e22fdc00e877917fa0ba45f785ab06ae2c942fe83cd156517f635888aa86af2fc41748bef28f61d42174c753248e0b4c5fa82e90ac6407a174c4431a92227446889bd2466423a169c5a70af217f2106c01d05a60ba4354820d164a0f343268ab285d300745fb82d305d22ffc5f88bef0e2617442d38e6b02c339644b4816085d32ffc174835717dd0ba65f8844305d21c4e5fa93130b9e19f45fc86d910b5173e221900d0e261c54710862085d317442d385fd1cd6158c5fc8fb117f50b4e5ff8bf7003a) (ReplayFast.packedGroup 6 0x2dbc5928c0109561d3c1b790cb11d2239c1098bf3047a158c1cc9312847b22fc36f8d4917de10f4262847b17f61ae494642139116140435d83830c3a10f42218e5f076e2fba015c02b04262ffc1e183c7189a2bbc29c8cbf047914e629c941914f514e62b183998b9a34f211ec3c715de00746678bab07ba1d3c6658cb9192a51ec93f8cc71a9223fc6ae4213842619e4255823d078e283494c8ae6842700ac00e821307860f1c2c685630d7a14e41cc83dd194229eca0c87dda92a2b8229cc563258a149429c46bd8ac6313c80b92ce8b1b0f1c3ee88150b1a2e7464983dd21de32422c6c747078e1dec3a186df0b1a1af4576895d19051af61ee8e5511d235241e3877b0e8643bc8ca895d15d516363bd858d0d79205665b8ba307ba43bc65a47dd803a32ec6668c9715e210fca3d8c86842700745fb8bf10426158c2b4931314b6149611585cd0c05084e5b7874b18022ff472a86df11d22fbc4548bfb24a2084c559402b902a00ac3f584ab110e245c1ee85250fba32546658ca30a020f1c577885b1c7638cc47f47dd87ba0dc41e3874f0cf21db47d988e70d6a3ebc41b893f072e1a041428aed0cde35a22c7cb9d0ad2295a292c563202e29ec11481492592253c0d843998ac6405c97a402b902a00740158ccf192a32e46658bab17fe328c3a783dd078e0dc42808aef10b623fc48088a910ee222c2c787dd0732057469a949b24fe189ca5b852490b71d3c6ae8cc68b1f32542808cb910ee222c6a48dfd087a20c41dbc1310b1d00ae40a801d10b623a44738faf127e32241e783b7139200ac2b4930b192d00ae1e78d2107ba4c4c0158a5a93932e7497a85690056295a1dbc88b139233141ee83c7076e325c6528af1161635248c7847b087a13146434cc5911621dc5f88bfd18022fcc6a4918f0a0237f421e8bef0262163c559925117f5322600e885b11ce20dc40a8c89198a1d2c68683710732057469a85bb2082325c2b48d209a6b158c69e8a7b1492359a690c56314fa4b3c0a488b09a1b158c9898ca1180133162b18bad25ea3286a3090409913205400e885b11ce3ebc49f88e913921d2c6448ca08b1f16e42c74c89878e33146448ae31a920d641378ebf24f533166628c9715c24d4c1ac8a311915331643b85011bfa47f4098860b1c762baa650cbfd1802283e6ae8bfa9393222c43b8b9d16de2e7c35e8d49078e14046fe85b9087a2aa4098858e927f007465d8cb717ee2e8c3a383dd1aba32d240ac23d1029245e1108ba2910f007465d9459199920564438814916316cc11581d720e206aa443c963283214e242dc76b21961d2c5d64539927614e42b4836a8a7314e4534481592c624ec71d813106d61dbc47488771bfa3a9a35ecb9d175210fc5cd423d895608f449043d187a22e141e8944b17b10f4650783d12129143e4ff8654803b1af4287801d0bf11e865a7801f879a2ba200ec01f003a1cae3bc94668a1f007c287801c8d7b007c00e877928ce2acc1e6850f1649172e2fc862e8b7f0f1c5774587a8ce258a29cc3c314b5143e3a087790b6e055ca5087850d5233142848481277224fc90b4507a796169225ec43d1b8909ee24094b30a1e143413d826900791296069833304220aea20dc5b50e821cec888852909790fde1ce82b685c7178c074401f803e0b8c7f143f58b6e352c299850f00ed0b8e00f8575003907062c4922c8237104c50e410d821a046c25184a11d85046e7b484a71d8904367638f79094a3daa057c3c514a1007e00e85090eba02bc00e85b70b960fdc0ec801f0b0e052c0ab8815028a05543bc87410a72221c49f85df270a216c0e08e7b1cb2046c2d088b126360fd42b093af0a0e043485a82e30b7d0fde3ae801d0b96007c2c3819f043e08b40a2815702aa1de42db87410a72221c1fb848908a2106c2f186bd122e00743a08779007a03a450e824d26ca4a4a35ece351135106e72c81df0ab50fde00e85cb003e161c3a08157045a02bc0a2814b0a5e0fdc2f184bf013e2c0a057c01d0b96007c2c385090ef216dc3a08785097602bc0e681cb0132055c0a2814b09121d741fb85e50bc61af444d85a50652106a1fbc75d1cb2168469083f710ad19a698b904b0bb7176c2d045878ef216dc3a0878523ba161c9e984bb09621d740ed81dd270a08b410f932d1b2e1cec80a866901d2226c9b246698eba178ca2945878ef216dc3a087850b0e1cac285850f00ee12ec6999065045232840eb407780ee076a2c3c5b704624cdc0eb84bb090204b472d401f8ef200742db87410f0a007c359449d8b6e352c299849d0a1e143423187a100c201da00fc75d003a27240a5801f0b96161c2858df70bbe4e1442d8e590cd2520a2c3c01d0a12161a650d317025a16822c3c01d1392007c2e587791a1a0d642c39435194124fe98b93e72095161e00e81450b9616dc2c381d90f5f4c5c20d45878b964fcc2e5821f045a00740a2814b0e82215c69085e30b0e1ebc1e2893e9a431de42b088911b4e2b1c458803306fd343600e89c90ef2172c2db87410f0a073417f841c93931d7400e89c9003a16dc808801d0b6e477468681db03ba4ee49964d0d803e1de42e5801d0e8202cc23183b9276d007e00e8cc50eba007a662c157139316dc9c2885b09c6272200fc01d02ae16dc3bc8cc503b607740fa932d1b2e007c7254cc5803a)))) (q (q (ReplayFast.packedGroup 6 0xca4074461d8c3a18961e483c3166118765f483c5168116fe5a683c517ed051e0a3803c8b0f0d9420a416d86fa05b226ec58709ba30a476783c7160113762c384dd16c1161e2c3867f08da40e476789670d3e16fc57e83c7184916fe33c858d853a4e922c3c76713be12aa2acc145007913fe27f8be28a730f1c56944ff878a2cf2278c375207213c408e83ae89e31e7c4b344dd878a30a225ecb8507922c4a254c513139d12769518aec846f08dca2f44598166118a1fac1bf0df90e66758836b82d23b32144c17d23a100ae015803f19722eac5ff801d199e0a2465781b506d632541cc8ca3120e16fa1ccc36b192a331c305815706e20f743a793530b7a0f1c47f878f15de22a43558a010c4a1ccc12b8c1686d70dc41ee836b19461dec2d694a10b7d0dae3a785bd0a021e3c3058cc6851300ac9448241807e0daa0aec3670e1d03163548710815f15cc6b0403f807e00ac1cc80c502ba158c120856b051202bc0a58c15093a1cc40a740af8b6e15ac2b18d1702ae02ba144d02314b509065fa84ff036716dc5d7415d82ba40c44738faf07ea11641ee82890a724d4c0d98833120e172a0d9c3dd2062239c7d7935306e220dc3a38397050a36047d984dd11e607c42dd88e90f9e20f42db8157097a1dec2858907078e42ac62f814f09022bac56f81b308f610f436383c1095213c412044bd8d6a22a43a38c9f0c161b1c8fe84bd193914e61b8903111ce20dc3a383dd072e0a147d986b511d222a4655860b0d8e47f465484bd09ff0f145a544bd89fe16dc0ab86250902095c21e8c17235219e4337445982ba40c44738faf17ee2fd45fd84bd1aca116452d44bd8c5e241c5f985bd273e3c343468bf888b316dc5fd903111d222a40ab845917e6142c240843d27de36ea22cc5bd1aed0fd65b783f5120e0f1c55443f5974240c44738faf173e3dc41e386b5179a2aa20aec01d180232ec5d68cc90e96182c3b688e9115247f422c815727de1892062c399005600fc062802b007e0e6425e85590b0e39bc0ae428987ba40c44738faf194e4d4c64d877b0b5a0f1c1448ae682bb0f747d986b506e21dcc0ae8d810b7640c44738faf11d2160c29c83f50b5a16321fac58307ba3ecc35a83710ee605746c085bb2062239c7d788e907ea16362c683dd26a60f1c5e68ae28b1b1d2c655860b0d8e47f465484ff0ec2156a29cc3dd194e4d4c29c8c9a8b0f00ac01f8399097a15643a5858d102e0f3c7378bf52062239c7d790f526a6161a2c6cbf517e240c447887ad041608a48668d4d0b0f16ec29c8bf28ab31d2c00e8c0119764b3c3b688ef078e2bc41b086ab179a3c3435a86792642332225ec399007e00ac00e8bad16de12f41e783c715524e24105822925ea40c447887ad0e8e2e845ce90cd1a9a16ec5cf85398b5a0fd66af851107ea4b7225ec01d175a4bd45d090f50b7616f45cf85ad1abe144496e8e6f07e911661e28b56873300fc944802a81632614512403f805602c401f42cf82ae261451290b88163258c8a385870e6652ba01fc03f059e02c41cc83c312c6451c9628c431b0216ec2de8c410b5a357c28892dd28320fd21ccc0b1005600741ff83d1007e0b3c49085b306e21d2c49d83c312c6451c35594a10ef602346248c4108f6182c280897523fa16ec6898e1a816300ac00e83ff07a20b3c1cc80b117ea43d42dd85bd17e616b42888d5f25ba0fd44b19419228d0fd62c1931b076f157c2ac84751ab50e668a385b312c62fec3558d150e4e1cbc3bd808d052611ec8048ddb17f23edc8d382a505520c12167c01d18020f0c627427b817216e40ec423d8d521ff201fcb8507862dba015c02b007e2ffc1e383c515de2d54110c1571c75084e1ac878b21e500fe110802b003a00fc8a385cb04260f145ab8b4d16a60f74417823d0ac6328413d8b4b029649ba11ec3dd0731084e01f85cb228e0884015801d17ee2ff45928c010956084c1e7823d0ac609ec0a58a5b0ad643ac5fa427b893a02e41fa423d879e432c47887ad11de1ee45fe823d17e609ec098871704ae0d6475f917917de2fd44de8789211d09ee2db944317f508f65fe823d02621c5c12b83591d7e2fbc8bc8bf50b7a26f211ec23d1c2a2fd211ec5bd1a9a17cc1058d7f1f21084e86588e71f5e1d2c507403f805616dc110874b02ae08f413d8213078e00fc2b194bf1a6612741fa8257087a02e46e28aec807f055c01f8e3b15d900fe1ee8371130a055c1c086811caa414447d90ef11d2239c36285bb115220f47d783b708b2142c8558c5f27a606cc215843d0782189c748823f059e204c412803f22d5116671d8ae2876f055c9a98dbd1c762b92109c02b044208f413d81570e962ff425584590ac639541db88e917e622a428593d3087a084a22cc1570b6e52fc699825709790ede4c281571caa23a447888a90f5a14246de93d317ea10f42de8e910be60de41bb8f9108b223aa13dc1570b6e32dc5fb83dd1a2e158c7d986b9196908f6015898502ae16dc110874b003a300465d8ccd078e2bc413d843d27de3712110c02b16de0f1c1e285b715522c4c0ab926112ca16dc0ab827b087a00745d68ba30442395447488a904274fbc313402b8056318c015801d228e084c1e28b57169a2d4c589882f07ba08f41ccd0ef16a108f62b18ca11bbd084e01585cb228e00745fb8bf117fa) (q (ReplayFast.packedGroup 6 0x2dbc7e48a5a895712ac1e183cb158512ae56c83c717d10fe61fc8027085608c46888a311b0e37d45109316894b4d3c203446784ee13021ecc3d91ab90fee2dd92be87f328449b08061266d0eb658783cd15490a8e8d382ba8533034c14d928a84f340dc1e584aa84cf021c129c767007d08ce15283ae844702cc99f416d86520afa045c4532839021e3c68087094a1de43af816d0116142439f846d0cf2183c8d792d3044505b63c6816d010e022e04593930f5905b604384a50ef21cfc23686790c1e0a7496993a50f7e4814508805b0579022e2528779010e11b440a808b0a120eb422e84550f5628a446287730a5a351c252808b02da19e404383ad0ef211b422e84550f5628a431588150eda09e452c416d8116142404383ad08ba11b4252877908aa1eac51488c5102a1dcc29690048117021c40a8381094a1d7c3bc873f08da0eb4045892b103217541fd944107f2440c0b68c7504661bac2718a210cd2094c13387bf12d2144c1cf8d3e84a705b4881867908ce094c69f87351a564fac3c1921684a70e8c321423388da19e4151416d82e234da045c3ad010e20541c0878d011605b4139823282db1d9c2c180870cf205b414c933f00c2094a14cc58d010d094e043867904660c24185834f04a509e631783f321ae0a64321416d88a6119c28a877281170eb404384a50ef21cfc3b3846d02da09cc13c82670c56167439c87ab085235046e885e3011629620b6c78d075a021c40a8381094a1d7c29a846702da469c1dd82328a6b021c25286790a6a163635782328a6b05c43af87790e7e18c499f8d2b2676019402d806107e60fe40d382c1254e0c247ef44678d5a176a151c9710546119a1d6c4a50ebe11b41d68635010e1abc52c43ad810e19e429a85370e6e184423687bf094a1d7c0ba83ad07e609cc52c4223844648142c68704844711541114815810e1294236875f1e9218d452c46db8baa1802252c6db0f1a021c9c984a50f5b2d4c33f8b4e8a6309dc29847a1878a296a36dc7a10cfe1e3404384a50db51e863c683c517f91db62bb8c6b0eda1e0c9a04587953e0f1c5964233893a19fc3d0408b88da19e495e80e901160d941198587073a0afa252c7650e7e11b433c860f053a470c7d593a528ee11dc96987ad0f7e129437647bf84f2099c01e44a58652481427884a48f5b19e43b2829d1f5611dc8e18ef7259514c623686790a62380c3088613028d1c1639f846d0cf214dc3be87830e09088e307845d04451e3e10385e68f1b4ccc04347738eca4d223b6c50922e230ec9ef47118b7a32722edc46d0cf214d4229845a87f71d7c1fd85da8dbb2d3c36dc3c517f119f61e48c4689ff111427f4671967e0f145f2466f95aa0f1c5f24539a02a4b4a255c3c717c5021e04384ab07920f0c5958ecf07962af2255c4ab17c60f1459e8ecf0a71169e1e183cb157d021e043867d0956270a26ec5a70f0912ae255928909561374338866f010e1d9c33c836707de0fcc3b286db0de24b7c27384e90bc20e8c94546db8cf20d9c1f783f30de24b7c27384e90b064a2c1d1855e8ce339bc255466f895619e40ae45e18a1215822cfc5110bc113768c484aa87671d0439d877f0a650e863a0877b0a161cea111c7410b22238a0acc739074215820a3c159028d03169ec8532811311b433c80c4810f12ac33c829d0112021c1b382b9138a05bea06841c810f12ac0b780871bb105be044829d0cf20dd426e86d91cd642b433840878956022433c829d274a11b40438563079229a42b58569188630fc9ed8d6108c603163549167114251ca043c4ab010e51fc3558a58810f12ac0448679053a4e943b183c9189e1d1c5348087018a19bc33884770ee605bc5108c4122721db461f416f913e1c22062c3c9010e12ac0448a69189e40c44738faf0e8e19e414e93a50ec611b435a86db0f1a1efc1e785bb260e03146209139187e1d0428493db0ae635843d589cf21aa156a062c6dd0db6169c1a68a21092e180406283691761021e62784ab011219e43b1829d0ece310c043929d0cde19c439a877302de160c2a483b3079e43d42de8c410b52439c111416f8ec60a742558679010e19bc338877308ee4a7439a846d1f8a0a8c3874087988612ac044903111ce3ebc3a38679053a4e943b386b50f1a1efc7b883cf0b76310428880870b0605bc2cf40878a221b6c33c829d274a4c1c2368fc505461c4404387aa8edb15cc3b64781a7b615cc2318d608ee716ec2a993708edb0a7433c867108ee4a7439a876308da156c7e281750546274427881551a651c46288917b0cce1e043884705952e12022cfc5090e821b6c33c829d274a11b43bd8c5f0cce125c881914b113913c603391f6810f1b7436d829d08da19e41d4817701d20a8c04389c482df11b43d58679053a43241bd87370e661d043b18c5f234616a48ad8ee327f21c1415d4089853a1d8c236867902e2496c4d592cb02de19bc04486d90dba0af49588063034d137614e87630cf21372111d13f0b3d05be33c8367138a4f2402c829d0ec611b40b6816f0446022c4e883ef275603a226ec37507560ebc975820323324a2a0b7c29d0ec611b433c83ab28460ea433784e702de1b7407482a301162712255c7670fd61d9426e876708da19e414e93a509e212ac1e2882e8d7b0f24625462f9cb213a4741462789d2) (ReplayFast.packedGroup 6 0x33848298ce88f7733e45348cf287cb00fc3a5876911d20f0c1f247a3986e30d48298c2c8f171084a2443858c9e0b94293889f04da0f0c1c246d7a02a455a327c2e5113621fc1728c6f0e961d9c293889f18d2193c632897118e244645f3464f913e31a401f876911d222a4a4e843d2946316436f87e318a1149e1728b5105ca46421f2c887184d0e16a51843d184e373461642e5807e094c43f82e507ca227c1c2874b0ed223bc3dc83c30f150e163b3897104ee09b43a58527070a1eec64b452784ee09b43a587bb19fa209467a43e5966a0b9401f887f04a61d2c1e18f4904e61da447787a3079218943278b2c85cb00fc3a5887f0ed223bc3dc88e904a6232444f826d07ca149c25585a7177636cc36b82e5273a2ac2293c03f0e9612ac1fc85a70c1a1adc8688bbb0dfe11ec172938515622b3c28091fc87cb09b413b874b0ed2239c7d788ef0f721e8c47488770ece0b84357897107ca149c6a843e58e96317462d89b11366315c94090ef239a0f944f89369293d26d6357893704da09dc2c18d5110c20e24214872d0cf925c6357893704ee09b439f875d123a160c6a88861071210a433e48c9966a00fc3a5887f0ed223bc3d1825304e63d243a5861d0c9e19c243fc2530d261a9c43f8fad11d221dc4b882771fa23c6421e8737247e0e3243fc25312da21fc4b8826d119121fe12986a70d2625c413b826d1e3226d443f497184a62cd44b6c2731e922a321b8c3711645099e13383c307962ad2431c7790479205649585d5102a039443147a78b06348a117ca9512e21de413786ab06ba0c2c4b6874301664a9405681d313ee160c11785130e1a0cd43d34aa38b06394254fc6df18792a563bc94a0951f1adc84745e5801a0232171c5e505c52a361ae86ab07c129a68298cfa94b72e945d48db323d20ce416194148a631a4c2984a59974a00745d1936b0d8e2eb23c5c78b17f11eee1c78fd3026210f43dd487f8e6e21fa52bc3c9168d0cfe5e38aab067e2f0a520c3c923cd28ee7de860b2352245e12b843d122d0c9619282a0851303f4144487fa43a21fa512c7432549283e21e94a293e3183436593728ab31abc13985b7287e419c8f8861102aa15623c5cab3067e2ff2136c27704d90ba66da82e91b650f86182830b07c21e2a327c60d1b6a1adc6d982c30c9e0ce418182850f15051e39c814682b31cb40ac45cf8aca173a4f2c0ff2925256601989588b93133c2e448df81fa237a10bc0fd042d1f6607a8a3a88b7022c22d426d8fb2261413649df864e5242448c75d1121273e01c92f893931dfc8a849bd803a32ea045c61101151436286943693571df43cf499d899638f24bec06b1b2925d601c8ef0908f04544234969808e4e6a4b2c339289d256601289e481f703ec85f493f83ce25622e4c1e70b91237e26688de842f079c10b47e7831a1f9a49dce3f13e12186430866892430f34553491787764a54262489f913e258a480c3cb07862902479d2a1079623ae61f856914d1149e21e899d0a4d238e30d825287f30fe4464c3cb156d22863449204913f3b3c7a48252910f0f0c01f8c1f110e173c6a4912d180d1f664c287d89137223c56b83c717cd223e1e583c31581119e3448466910f303c1e18c5887bb0f7444386df18120f0c629488798220f0c62d43dd87ba1b7c44383c316e20e1460543dd911e31741ee8b88911f0f0c609838516e51b6634686d8910f31541ee8b868f3f0c2c3cf830890270eec75f879f869e0b7a36cc6ab06ba14b20aec6d902b9099e1338aca8573398c15c462186ea1d8c14e83af0e8605d492a879e87eb1884964427584ea01941c7414786ee051c771881287bb1d2c3b488ef0f7223a445f8fbd0c1643bc35c92810d420f741fa485b8d72234447f932f0dfd0a0640982809067122c8f245e3a1ae178c44d482fa69e40748db43858d72399a140c88f006e0e12136c15729824f4c140826c904b1b1c733481785fa361240ac92b18062062370ceef030e3a8a059c0b30dc10aeea4b82ba8f5b2f5c5e747a78eba03a449885e50ab519be4b8897d01a208b43d3422fa7ce08bc86b45a78b4e19ba3c6ccf10ad22a323b9ccf70ad22a3a3b6c3670dd30b0415f86e90662105a39ac3c717c11c165518d78875b0eb41e383c515291b5e9768adc8c6b19a413a82650c691af62cf85111e0a46da33ec73906f24a6a334c389071e054c409407580ea0e3231ac07510260e2a317cbed263e2b7229ac53507960f0c552453596da0f1c553444181fe1b5a1fccacd078e2f72133c3c717b5088e031803c807f1d9c33c8267044600fc3f5802f04ce00fc1fc867f13b10fe657483c707f100fe11180870ece11b433c803f0d4e09dc43f84410e6e4872298c79d04de0d749c64223810e1d9c33c82230056172c9f5872f2961088e13380870ece19e42e5853100561eb4139822306b214d433f86bc8a6b099c33e42238d5e088a298c5350b95088e75f822306150fe65fe867f17f1099e1fc8f4904cd09b6136859087f30fe40438767005614c42e545db84ee4b22298c46d0a6234bc827845506ee051a2c6cb21078a2dfa29ac6ab0cf24572296c30b02d20b02260cb8f07862de21fcc2671e9223244b185cb04ce09dc2e582670cf248147fe843d0d5a402c1fc808725920e3c8fa81310a4e1ea447884c1078e3eb455444c197ea))) (q (ReplayFast.packedGroup 6 0x4bf23e4c1df26be05e21efc1b314f60f7a3ddc54122b6317a3d1d009253600e47a84735a28600e424d4701a20a12a401e45d9a81a176237ed45f04210b4e10382d283070e340c14147930a055c0a346df8d5a1ff236ccccb190a13bc65746bb8b6e16e422f46a794f229b42778a708ce3433c20b464194f229d4539899914f918fe24880e887eb3ea41c6c3f507190a365328de10f92439431f864102fe3bcc776828d1df5190676d8ed7051a3b8231fcf331e5e0d0c75b41879e7e061c7744625a356477c0768ec68c3b187431f86411eed187679c863d1e8918267c08f6d094e3b2a2ffd0db097917660cf838e8b1f01942324535a81a3412292c0ef21390bae7918eb705d63cba27fc4c723f513ce35684531aa1129619a84a48983007464b89bd190e44ac65243f5a1660fd210cc0f5043112f62798416859b0b3420b44118d72247a0a3c451028d0fee39b843a87eb442466643d981ce43da1c6d0b119910e0e33d86091f7d0dc688e8c9286af23143d58a288623142c167842b0b150a0600e8b5684430f145a8414d8666169209fc14d027e0884a0c8534829b12f409fc13f11360884a0c814d027e2cba0d4c35707050536624813f8442094c1fa814d0352088409f9146846b027404c8308829b06a401f82210e9608d4a0c84fe827f38fc188814d027e24ec2298280862309f4358838d06221cdc677431184fa38fc1c689f70e6e3c2a11ac76b11d222fc454822b8c16370c48b8e0e835308841b883d9046a15ec11585b3029229740eb9343035241c42bd8524846b08841b883d9046a08ac2d993630af61d2c01f918d15420fec3b5423586e20f64110857b0e9600fc11585b326c617fc2dd82350ed6239c7d78311231908d699990230e962cdc11a8a9c87b3088420885db06e20f6426084110d5e1cfc48e874b007e1dac4738faf1666484c30e44c1a3061046110941907b200fc1b882210bb21d2c3b588e71f5e15ec11585b3134617fc2dd831114ae321c3a5876b11d222a4a088b6287b30dc43a58221007e0f64999876b0af616cc115894b1896313c1fdc8e71f5e0fec90543d9987a17643a5803f188a08d611a8dc286e30f641b8822120460f861fc8565244213021ecc22128320dc4110902307b21d9c9c143d986e2088481192c286e30dc411083e10bb60f621f0cb3506e30884a0c83e106e20f243a5803f08210f8612982212046163a1b8c2210c4a176c59a86250e96088401f902306e209f40a4838d0e6e1da4a1f88e9087a0f8443b8c3f0a4231021f0c27d02920e3439986af0e7e3f5a1b8c74b007e1da4473862504420f841b8864f0d4e140435d860d1e9219c2353cbdf1675193e357873f28d90f8681183e08c4b00fc2ec874b187e2a7c62245d9a04608821ecc03f07b209e22e7c72d065e3e5c2d2458f84e61a9c34980b3267d10461e1862516523e4420887008117022c2fe845a8a631efc1cd44c18e6a2b421fac5db16690f663a5876911d222a41fa4147828e0e2a167c50b25f642aa110c2cf04424a7c11082cf0ac606cc5a883c909810b3e11082cf0b1e08842b182cf036612f2167c3d9059e23cc11042cf859e0f6411085310ac606cc1e583c9147d14c61ec82cf148608842b183cd0366293a167c3d90442158c2b58531078648841e482cf164914c61ec8ac9078e2f621ecc74b007e451c3a184c10ed6239c7d785cf0a62094c3579333123a29e41ec8a7c8a6308842b18531228d173e260874b007e1dac4738faf0442158c8a381b30e8615a42e782530d5e24749998c9307b2325a2e7c2210ac614c60d992d8898308842b19147036623aa1f2ca530aca29521f0cadb16710dc61b7837087bb11d41c2c58325350cfe0aa814511890ba63f1887b25990b9630691fc845f3d2413986af07c108861728221045e00fc5c9876f11ce3ebc3b382e9113e2f2c19f8aad17a22e4c4b88bd325562df219fc74917a200fc3b788e911522f14a4e843d29462edc36f8bb30fc62ab2117c2e504422e4c117896d155908be172822117262f14556835d05ca088401f876705d2227c137822f17963afc5e08749176640346e68a0f176d0ba61728dad04430b9429a83e5070a088444f82e5007e205492288e9117e0ba43578a5a85d300fc1708815248a23bc3dc88e71f5e0ba447488bf23e636f41e18b7914760f72174c95f12c22e542938b98845f36f43a1826f207a0d74355822f0ef63afc1ff90fe84430b9429a83e504420b941c2889f007e1d9c13789b5067e0f0c5bc8b7316ee2dec5bf85cf05d22dc219fcb9517221d245dd833f05860eea1f2c2e50a6a08841728385113e00fc3b3853106ba1aac117924514b223a219fcb8d17122e3c8068b8684430b941c2889f007e09b4a51843d07ca08843b788e911de22a43dc8e5d067e2e3a1f2c2e5007e0e1444f8535294610f4136872b098247cc8d4438585ca0e14520892116210e1601f82e507ca0e1412982730d5e3d241f08339175236cc5d2438592da0e1458d43e585ca0f9458845278d724a0487791cd24c61bf21f2c3c516d90e1630582ed04ae1b6454642e58c9e0b94447864f05ca21fc01f874b0ed2239c7d787670a4e227c1c2897107861e8a1c2c527113e0e1432782e510fe00fc3a5876911ce3ebc47483e5102a1eec44386df0bb22092443cd271a4a414c694482599ca) (q (ReplayFast.packedGroup 6 0x2c4149832520ee1c9c8194325805e12fc01780b1013e18d409f842b29462bd414986a907fe160c53d8e610ff90a4e017809f0c6a04fc247803909c61bb43739351269e0ccc1c282930d1e1d541924293805e0ffc57a82930ff90e1682585b9096e37d4991807685271ccca3b829305660e22058c02f016248441c288092066158c3968d6907120e2c12b813102ae11fa06cc6351fee0364378438581623f84058868f0dcd0b3606980d50ddd06ce35d8784816313cc01780b1036629ec16640b1805e0e1431a80b104de4b542c14385827e50b2058c385004e00e4017858302ae528c2db80b107161064901872d0ac24b7c1008def047207721c2c3850d6a18542604419883205e463f8f30898300bc09f8af50d1a0ffc2c187612666055c96a85b7016219cc63e82a50ac216ec13a8a911496299c5458a9305921e421c2c02f07fe0e1404687430b0609b42db8e22870b0e146b3872d0982407c260857d070913ce2ed84dd805e0902260c02f070a12fe2ed824089530c240e98d1488ff09e41fc889b217a099a1c2c7431ce6027c31a8385071209dc017847f04811246013803b013e145c8fd447f886e10ac23f87570ef61cd21c2c72d070a19f2166c3ff05990e16396809f0c6a10aca51843700720e141c1848ba1b61b9a23fc75725050c9630a900910650b061608325057910062008708887f1b847b1443b871a3d9a20cc1f70f910fd63bd84dc87bf2bd468e8f6687bb0ffc1e88a4514da29bc3538a7308863e321c7c743028605a408480d302350e0e7178582859b0f447b142cb8ad22a22158cd090ee50a3642c83d90f1e158213eccff1525090e2cf863f0bb908de24584910e69050e433821100ae0e3a08dd2a7060500be017811b0452253c964411b9c8218d4013802f0bb21bf2017c02f023634441f783f1046d046e01793a313fa40e44b381430116046c7ee414382864ccc0179039028604c44b382570eca4e8c4fe82432066341453d81cf297609f2121c143005e1d94819802f0eca050c75d93a313fa160c146802f0eca0dd476f903912ce1d0c682836711920994447948b04850a3601787651d760f3c33c802f13fa4e8c2c18a7b06ea1d943a1814312ce095c81c86351a0a232428989ff1cfe082c0e781c721c2162ca5d85bb08fe130447d8d6f0e9a33020a1c02f1d9e050a13ec9cb13c6274c85e89ee828700bc9c9802f207204c43b293a313fa0dd476f87431196050c04c809f097e09f46a790db0ac627d44e589e913c60e0c4e9427d8132027c3b288cb097e29ec4fc89f51396278c21f89d2828700bc76f83750eca4e8c3a188cb059640e40a1896713fa18d4310827d1fba0ac420e81cd039e10ec3c2427d8dce29ec2c184190fd60fd2017c02f1a220b4c0178a311a220c9c11bce05046e069e07485d31cb500be01787331ace0e2c0ab808b1fc20e2408dd05f039a0ac4166408b8b060f7a017c08b034e046c136827d1a861abc0178fd31c7e1744964838f071219a487e84290e5a0e1434388ab039e221a0d3d4a106c20a1c74b8e1903a2385c10f832d0cde101a0c8c09f013204344e5411b9c82022ca0c808b0c6a09bc6b48359141a00ec01c851325aa1cb40c8408b8236484471a811b10c200ec2e8826d011608a40a381a704ee12f20d3c11b04da38d41148583043e1f241168353209e03a43968a4909ca19f2045c41d1c6a046c430802700721744146808b07ba052496481a7102e3cc21eec26d028e0d4c13b887e851b046c6978e3502362184308803904da05242c1835306ca0ac482784f30e5a19f440a915b0992177498c8e52828f00e43b083dc8237046c717802a82370a340a3838b02a6055c0a18389023638d43a184190eae107446581cf039a22ac34f843b9cfe12fc35944198e861a642548634828f046ca038147051b3f840154147828e0ddc1bc872d0e72046c71a84090c6a064412b8387054e106486d841d082e087c11687c920e610ec35d845f102a22ac2b093d70976178c320838d1d2a0a34756443b882e353c39c843b07b2228c2ff864108621504956838d1d5e18dc4ec88970c92330c5789277199119264cc87108c6f32b46588ca7133232a221dc7370e5a1ce458191eb112210ea2ffc0270e6e1cb439c932b0ac227842f385ad091e480a20cc38508ea1a620c8c5ff056e0e143308698828f18dc015411b86ce38d408d81470322106223fcc991916329c8958c7a88330e2c0a981431ace1d0c31a82b109523f8453d87a68323064408d42759d663bba0c8c72d056211fc01541478b6e055ca51838b04ea051c231842b06a60d941bc88170bba01da08dc36707121cb471a8669071e00ac23f86790672436c1a98365023611cca128b03043e10641e78191071a276437f88cf1f5e0f1c5fc90631801046e1c4872d1c6a4b24334838f005611fc1b2835321b619e46a785630e6e1ce419c88870416087c0ef811b01d2158427085bb087610f41c6864911b22762324c8eb195632c46538649174123ae68c8d1b18422be48a48d1e910f106442c8561117a081c2f1888689ff1dfc3bd877d011a4f7427f4887910e1072464c3751a0a1a3414e888e904b1b9c412488fa6de0eaa443cd7d083121fe1c482bd06ee0a82412c38d1f1519de3b089d10ced205613a92ee84871d941d78243172e275415389ff0cca) (ReplayFast.packedGroup 6 0x2c2172c03f0e961dac4748f4900522ff41e282e516a10e0e16f91f923e10de66da8377095a12bc23e84ef1a010dde4f388e71f5e23bc3dc8a0519c6337466985650a4d0da6256847d193902c689083370162335219bc6f3095e471c65543338c9e0d3a00fc333078a0f3455d801f15822a3c55a433396a20ccc19b8a8f0b0d0d3e01485ca80df01bc2b19017027d01be99985b30e7e01bc357891d069e04fc988878506ab0234252800d86b200321a7c64f00df04fc118806f0b661b6a037c13f0462102401f874b0ed2239c41b8faf11de1ee49998029093a0d3c1b7806f078a0f344dc87050a4e2b021a7cb51237e1c1219fc5b7287e0cfc83342e596ba2d7c5988b650a020b9219bca99078e2c9a199d43b1535051e58c8b21162a2c745a88147162d0c96084830a85a70d647a486af0e7e358c1fa94b926221b9c2f242cb8aca0b2a03ac7370c22184c03a42c1992e15a453e429383e24172137c823037d099e01980350c3109967f786c928e506fe7fa8a0a80bf017c40b411996ea2dc40df811916f9051e306814682ef1de46f5859282bf337c66b85671509051e35b847d09de443a08cc47d21a102c62908cd88117057c4d340298232436c08c802906ea1d0c0178761053a0eac8c0817722ca4954045942d0c6900a60588119011600bc1328d690e72099c014942d028e18d2014c02f005224ac137881a84cf055c045826684df0b4c49540b1811600bca0c80b084cf38ec13341ff80c21e7a08cc02f02323b3c4b141198232484400e802882a714448ab414d854a054c1084119823200a47678264823300bc3bc82931d9e09bc6b48e3b2832046439c872d06ee0e3c2e7814d056e12a417f834f0a0e0ff46e781ff1be90a4e1329211003904667678d6902320a4a158c4e30b450a8628a86d685271aac3ce83551b5509e67688db6829b0a84223814c84db22cc411861884cf00bc0584265805e02c4045c02f01163b3c09f4241807a275408e855a8117022c9c98240811700bc44f82412746022a0a9d2eb0755022e017826d0482021c132815307c2022a0a9c7650d520dd401789fd2072218c1c48a2502a6099c2008211208e0a4415383aa8117090413682650d52021c1ba876713fa0e241c187fd01160acc745426786d24c9a132c241274609040438375005e1d0c149825704ca00744fe9039026211fc13c862f07f20f842d3889b04ce15a415886c7088624042fb8a6a8563393c8b18a208527259c120426d84824e8c017889f048200bc13682c105261d941ba874320720e24098825704ca0c9419b82b109560ccc2d343378f1a1d1c64d8a7322aa3232199d38f272e35ca192ce4f22c628841f042c184820dd4586829304da09041ba838904ae0b044898d0912210b06120826d06ea0e24132875f0ef2158c01787430c6a16744ff911b0baa0f82149c9fd048109de217861884db00bc44f824106ea0e2412b8087005e445445484ab04f20ed42d34241805e04fa0dfd2c716ed05b66638c8508fa328a0a4c1bf0dfd03666768ce6816303645624029805e02c4713802904ee0902014c0b10b6600a41c487331c3e0e24396903309b9050e7c28f1d030a3be2014c0b11c4e00a4373802f027e0ffc1ef40d9878e0f2c5f540298052413c058802f1c4e0902014c76101621ce4136814901621d8406c83771c4e00bc14986350052033c0a18979066e04fc0b642938ec21ce406c83790cda11d49d28333105d09b62d9934b1442173431a843122461af206cc02f0162389c06c4149829215ec458402986ee1ce42d98635004202640148a2310e908f6073914c846f144c8c5416d88da027c04e83ff146e2bd434d40b1816218d401783850f0624dc4b140b1805e02c4245903302da1cb4925416d901240cc11b838282331a3420c40b18162046401d8293047a09b401783ff02da3d9a136c02f023204fc57a921100760a4c11e826c852709bc409426d97921eb455784ab24ee226a11ec0b10cda00bc08c868f08ce090211bc72d1acd04660178119016211d41e883ff087506ce9ca906282db12ac44d86b70b4d04660b6802f07fe0464046813f01620a4c0d9823d04da48442ed8af51a3a08da11ec02f07fe046404682930e860b020d9c7431312413c6b486b3036505b601783ff02320234058874302da08f4908829305831aec22f81571c76388a149c119005e0a4c6b4896285271ce41fd423d805e04fc1ff8af50d32347413685db046f160c53d8f9482db1a3c30a816c823302c421c8293047a10dc01d802f0232258c6b4826f28321ccc396838f0581046614992110856528c21b802f064a35a41378e3b28321ccc396838f086e10ac39a82370b3e1af42d6885702320adc18e81cd07b90c960178962852710e4058802f027e2bd41ff816d1a3a1b647c9423d8d1e442a0b6d099005e03663448240816300bc1ff80b10526023406c85b9070a18d411e832481b302c4149802f07fe05b431a8033013a00840188029066e0e143c185ad126e04fc06c90db146e287c504892f13420e544b94385937e476a0b6c0b109ce00ec19b8385091e202481986970e5a1d541c592df0de245cc0b6448f805e122e9998240883309bca0c8a8c870b02c4192c4750dcd0a4e04f84310c6902c601783ff01620a4c046823d091600bc1ff8293011a02c436f82408527))))) (q (q (q (ReplayFast.packedGroup 6 0x130479c43f98b3641c21ddc4630fb6127c1d8c8431da90e567898ea10a06062442b8ed480eb01d428e4383817239321b4d3f70706105a174c6e71f150b56139801e843b1eac1d8412f8d5e1cc43bc87270e5e1ccc3bd8f49230609cc9f586e7099200340468f27016b0c2c15a83d6801b1ccc3938779001a45941ff812f22e900b6357873f0b7202e4016895d1f8e0e54845872f139209cc264402d8d5e0da410e8227016a09cc2dc80b903b638741dd8ebf0e461234016879e816b0da40c981a1044e02e43578e1d0fc6114c2dc8e11027a09ac1dd80b505d20b544f6821d1d7e1c8c26f84e308164c041fc436986d200ec01c802705d10da6014827306d200dc05c873f135640a21fcc2ab103d0da605c86af1c3a0fe405a85b9095a12343f184571fee0da401681da895b1abc39f946d15710fe639f84ad07f24ad405c873f12ba3c9427f44dba24e4132208c4db186105266ae89030f7243a492681490821136e1e2802916cd132639f84c90efa1cea24ac59b15e506f60248113012601c426d8315037a46cc40186f7037602942c2849f092914460d185078a5e31d2279c52908c913be3a4920722bd137604a88e489b3230c6f242a988d2136415a82a9055e18747968f4310223e2a26ccead0c7a192c75582ab1d41131e36584848983236c2378f6f0c963cda25fc4e90c0112be0aa8590895b1de481444a989522ff2255c3cf17710e5e3a78397257640aa254c0290d990f5640486971a0a06943b6425b9626096c55442cb96ae0f14600427f999e31341ea8bfe84d709fc135803c84fb0b2c13e412b8e763fd40958924894b03f410a449d80e2025c2699132891f04744118a968917259c63a447f83ba076408f93b283ff019c0ff447d8a961952141c24500520a0a233c03f0ed50e1e2538fdb10b908de95b8d9f0bfa0e1c11b445b899612843fa444389ca30ec80091c08877011c03f936701ea3c521fac1dd07ea076a21cced31d3e05fc773443783de477a15cd31d05710d06274834088373ce426c8f408833144c995856109c2179a205c82b007a09fc22d43fb8d5e184c13584c887f309cc31d43f583ea1a421f8ca1706050f7e3b283de87cb17cc6b6910c87c310a43df41b38366248a1efc37d268d0f762db8155242a4f4a1e5c37d023a0a748c043c78ece377a1dac06305050eb6a0280728743185c8d3933482eb0a749d28c1d0f5605d450b43958e661c944ae417582ea46021c7c29d0eca15ec0b892cb1f76156c2eb85d51d3a27321c4c2a7234e1b0a1c2c0e301ca1bc21c1c3ef01d10de604e914e86ef46749e642cb85962a1a158c9ed05610da663a84c686cb0f942b4856b16b50d6e3b3835b14fd0d5e45993b912f50d5645993ac86a70074643433f86ce1a349e44243806a090a11bc73d046d0c462d48310859f16a41674033804a00ca19bc77b20124294046877909ca1e3c3bf926a825f4594072877907fe0a74981840b025d0cae1d0841a86030c04630431da2d24f12172c0fd200d01e6211899c806700cc03c4255854e0c72114c3c5181906a64548443035106c691c846a834f19840ac401f803e00a48a3406f8ece4cc200fc06f003e3a0c3af83f3066e01bca1a801f83620d6400f856303624ccc80b806f007e398c11485b7034e4cf44ca8d1708ba11540a287ab10820b4c46282550efa0aac31842298ece0dc48908a7b259e08a48df42d388ba11541ab41b1803e158c16985b703621abc1858d17039a10720d8c5b7003e158c03781a714624cf44ca87651a2e117422a81450f5623141ab83a10efa4c4419593f70421069e0a58229034e4d0c0d842d385a61abc182806f05ca2ee2169c01f00de00fc3b382d3224229ec3ee931302324e2c164934320e638da169c56322f234f471283cf0b764104160401f80de0b4c00f83f30ebe3a0c19bc32906ce0cfc9e540778b6e008c0aa8076834f16dc8cb401f85a60d6499982d300de0cdc99982d300de00a401f836506a6007c7028d1107e2069a00fc705244e007a19fc689053a22849658642866f1d8c344829d23860d4c7d584770dd90b4e03782d30d124f22199c701007a1ce423a856085a70ccc16986af060a0c2c8d382b7204605a2199c06f05a61abc182830b05ca4e2c0b491a7056d0b961f7838285a728c49998029007e1dbc47787b9003f007c24e42c3a34e051e98683aa8233158c53d8229035d02c639f86af0b6e400c6988359045e08a49fd902480df00a401f873f00de04642db813f266602c43579003028e2c7c2c68b13078a2dc45bb8b830ffe47fa0a3d33305a504660378029007e0b0c99980b10c9e16347a48147078a04645bd42c3827e1cfc2d99333058602c4357878520064c441aa42c380de00a432783ac816301bc01483ac80df00a401f873f0e9601bc1a786af027e0ccc05885b72666400c3b588e90f9e3d2469890f312aa0b0c050833f087a0b9419b8db506d22d641e28c04866f2d4419b83c5180d0b963a5876b11ce3ebc1728377078a2dac8838e1286ef30bc60d8c2118721b1c7b842e596a20f1461a40b1866604fc204834f0d5e0b84037874b005200fc7a48d31107643cc16180a1070648bc3b588e9117e0b94058943f0c0e0de46da86a10d4a0ddc23e8d0e86f32d4489083c519b6303c2808c1881633d24170803f087a23a443b87cf06f2) (q (ReplayFast.packedGroup 6 0x3ce406880d301aa3cf47a085ef1e261b2475b849f0946456c79d422381a2034c06a8f3d1e8217bc78986c91d6e088c79d831f01a2034c06a8f3d0bde3c4c3648eb702163ccc01d80d101a6035479e85ef1e261b2475b81071d420ddc06f42239e7a17bc789810b1e66034406980d50d923adc0838ea1044652643e883bba2524de2111c0d300770b8417782e71e462efc79740039e82000c79c803b1d6e088c7898107070f0d241dd8f3a8693041c75080411e7a133c442831f9e7a035424f84a7063d088e04880711e7a133c07580d5044624fc43484f7093e128c253831f1e75088e1118f3d099e0b9475081091e660c3c797834910da21ac89486f7070e4de479d43879e7a0be4515917d1e450be624f84a705f10d2679e80eb01aa382c27b84fd18ce127c25186f31e860d2479d42e584463cf426780eb05ca21b427b849f0946129c79d82f99e6e10aca4142e5808201ec1058f3d01a2033c7058e0d2252415447691d902f6140c0c483951e7e3b5408e87650a7e4deca5a8f37083e14bc54b848a844701c479e84cf01d63d141118f3302163c4c1728f3b084a128c27b884d10da21ac17c9185098d0b967a282231e6604240858f1300e23cf417283870fe621b443482f911261b442e4438784463ccc0858f1303ce3cf426780eb01aa1b0436283871e6e0be4436889509ee171c24f85851d110be68948c3285cb3a840208f1303ce024479e84cf01d624fc89987c110d244a447691d909ee062479f849f1daa102c032852f1aa5088e04880711e7a133c07580d501a2382c70683150df22794172886d10d621a478990550dee1034794881d020e0cac0f88f351e023a841dd8ee9008223b479d8125014a05ec24f84a702f23cdc1d393e51fea249201dc0031e7201c47a08f3d020a040c7998f1300763cec04b82231e8a0c5437c82e484473cec0808ea11e7a3d0417c82231e6d0be62678047251d088e79d809702063c4c0f381051e66040475080711e7a035406982231e5e0c3c36a82e50c721bcc375422380c23cec08281011e7a088c19582f910e60a0a195cea11e363c8a111c4251e7a133c7f4403b820a3ccc79e84cf01d600ec3e087cb215e1dd411184f713ca107c24f94831e8900ee0818f1303ce041479980711e7a133c07580d51c1600ec27b84fd18ce279424f86f31e863d141a48f2f1ee60cac8948222869339cca4183490cb21242195c0d508420c7e8e78f3684473cf4267846a8077040c78980711e7a133c4368869225200ec869893e8077041479980d5062a0c3c7a28f2f0446125c01d832e84470404750832b1e79000e79e8f41099e000c18f8f3b0862088c75b8101020a3a84799831502a63d14436948320aa0cae25984c884473d04001831f1e763cf426782230fa21f5c82a877502a63ccc085810909f5088e7a08003063e3cec21880cf06563a8408481071e663c4c18a830f1e8a3cbca41849f201228ac42185ab1e463b549ea824504450cae18f8f3b1e7a133c2798f3302160caa279c15310da0ec682a93cc86570c7c79d80c71e7a133c075832b0f821f2c449877509ee127c279432b9e26010403d832a863f3cf4267831f10da21ac82a86f707623ccc082810b02123adc27dcf131d420104195c8ed23b20caa1d8cf3d1c1638341898315061e3cd47a28f2f09f63adc2518a2b1e46091445d8f3700ce4f34750810709fe0ec478944ff81aa033c214803d08f2400433192b689f73cbc79e81011d423c6c79182f928e11326a158f36863f3cf407584f70946128475b8f37020a3ccc18a84c880073cf47a084cf063e3adc080810502063a84799800313ca319c0a98f451e863cec984845b1e6d000e7508f131e7a03ac001818f0657140c166c5491e7d054e79e80eb09ee127c0a9400380d621b44349055127e000c03f41539faa3cf40758e0b09fa279463386f31e8a3d0c32d8e7302a60b3218fcf3d1e82133c075809106563ba403681f1063d13ce97b8fd486573cf47a084cf01d6035406980cf06563c4c08391a51d423ccc0208081110a1f2c25387751e6e2794264cc671e8a4c247a143bb9d42010479e84cf28010cae7a081e701223cf426780eb06560c7e206905b10d2161427b849f09460c7a195c20b13ae1524301431f9faa3cea0b5c1091e6601c479e84cd020e3c4c0808eb701220eec3e680fb1e6a1f5c3ba87b101d613040b58f41063e3cec74d8585218a4f5c2f486f31fd50c7e0848f33020e3c4c0808eb7012203ec79a8e0b1c1a10ac18f8f2f09920caa0b5c1091e66040475b8f3d020e3c4c1dd84c10fae1dd426680eb0bde079c27d86f302d50c7e7cb831f131a3a3a264c04b01223cf406a830f0cea24fc7808f410b3649ca260cf3d01aa127c25191cf1e750eee02d84ad093e128c79d842b077611842978ed4895b28ac195c2b31e4505ae79e84cd00e205ac1958f3a87770eec6e5862d1e450cae02d81011d6e02440838f1302123ccc1598f2306561f34104432b885603ac7058e0d01f6103479a830f1e5e520c1a484b11f2e196432986890656232a0b5c05b02023adc04881071e2604247998f3d099a01c407580d501a6382c70684a305663c8c0258a2b05de1f340b580fb061e3cd47978ded0dd63e5c3c98689131a208c279448d85063cba22bc5531e71114e2a2850288173a8447685030a92) (ReplayFast.packedGroup 6 0x3cf400a84cd1e72154c77485411e7e13447a293091e8603ac0de8ea1030e04ac0028f130ff243ec2f88799101615bc81d808701c100560018f3d01a202140d88f3f0a82151479c8ee905e2005475080df1b823c4c7fc85fb10a63c046cb8227045a177c792401585e23ce400180eb01aa03440698109020e3ccc78981e3002a0c541878f451e5e1e5c0b5825105b2340c78686ec85e3000c1af810705e23c4a1afc17b000603440698ea108a605fc76a812100ca14bc0ad822d06ea0ff20d8c0850006158c0de8ea10362063c0c3818d1e260e7c0ef8ed4837b158c001872d0e723cf40678109020e016c7998f130be206f42ae84290f5630ec46a86390f0e1e5c2208f44837b040475b81091e66016c001872d0e723cf406980cf1c1638341cf81270aa64a6c79c81951daa01247bf8f3b085621ec1af825112ca0c0c46a820d15c906c604280031e7a0344750812b1e2606c4774839f0aa63ce46e08707116e07847808e871b2d06c60958f13000a3fe401dc7c7239500160958f1303c6000c79e80eb23a61fa44298391000a3c045318409007504ae00180d501a2034c3648eb711da1f0486f812b1dd2214c7808d97045a177c89f412b80060e7c093822711ed021600187370e5a1ce479e80d501a6033c7058e0d1e6a021475b81b11e26041c38f8ea11e660c4c0de8f3f06ee07ac0f78f011dd2154c79c840511da1f0485794b526f2107c79d84950256127c2874405831a071c76a43779d42010404880eb23bd06f679a80cf01aa034c0d88f130e3e3ccc18980851d6e041c7508041012203ac2a284371dd106c679a800301d6082c0f281bd1d42042402d8f33082a0c4c0d88f3f0a82151479c8ee9002a0bc60be8ed5043300a40908510836306f475081091e66103c18981e5010a3adc04880031e7a034406785f1043205ec0c581851daa3ba42a988571e721eac038841f0361086604889a90a4906f60f280851d6e3cf402080df1e7e17c48ec81538f8e1c1c14540859e7a040408281031d423ccc789840f03ca037c0428f3e81bf15042458f38807717c40c7911323b1000e79e80eb0006037c79f81bd1d4200ec75b810502063ccc78985f1031e054c79b837704320bc48ec8f350f8e103c0f293bc86ef382c70684d1099a132c7a28f391e76152c2a884b31cf10bc601d8eb702a63cdc03080df1e7e06f475081031e26063c79e85f1020a3ccc00180eb1c16383410c91d91bf61f2c37986f90df61dd47a28f4309ee22f424f8de7131908660a98f3700763adc0818f13037a3a840018f3d019e382c70680050086011476a8f2304323ce43ec8ee90aaa1534247421980763adc0818f13037a3a8406f8f3f000603ac2a98ee903c621f20a9c0df1e7e06f4750803b1d6e040c789818f1e7a17c40828f3300060ddc21d87c70f961c1c3ba89e508b63d1479d815301920864204840f1e6a1e5c8568404807706f475080df1e7e000c79e84c71e6e00ec0c3909708ad00ee25680cf01aa000c06982f11e261c7c79981bd00763a82263c4ad019e035400180d305e23c4c38f8f33037a3a84263803b8076251226cc4cb1e75131e25680cf01aa000c06982f11e261c7c0de8ea101be3cfc79e8e0b1c1a061c0c68ed5023a15542a68823152e143a256c0031e7a127c27d42f1837a3a8402080df1e7e000c79e85f123b2063c3e187c70dee1c1ca3a8f01095a3cdc178849f0946131a256c1bd1d42037c79f804123b21f0c37b831f91763cf20dec1011d6e3cf418f8f37094e06f479c80df1e7e041c78985f1000603ac45d87d30fae1c1c3ba84f7019222dc0c2847d8aa63ba218fc1bd1e72042479980031e7a03547058e0d085230ec23e854b1e86199c37d870f095106f60808eb701be3cfc0018f3d037a3cdc18f8491893e128c8788f3a863f3cf426681071e26037c79f88df10da21ac89486f7115a0be60808eb705e303ac05241bd820e3c4c0808eb71e7a129c17c88de81f744a49bd40df80060c7c79c84911d6e037c0de8f371e7a129c0848f3301f63d1437c9381095221ac38786f7095903ee0388f3d099a129c07d8f3501d60bc486285e909ee0be67ec937a81f7041c78981091e66024479e80eb0626079407d92430f9a1bec2568f4285e33cf425384cd00e216141788f010b3648b479d42f1809a3cf425381071e26042479986750626136479a41bd81be041c78981091e66124475b8f3d063e3ce400180eb01aa016c178849f09463cec215849508c23c0429781e11daa06f417c8f4485e3037c0848f3309223adc79e831f1e72133407582f11e4628ac3eb8775270213e47a286fb02d63d0a178c0df0006382c706805b0a86151429d8823075e1cec31588cb08c61f6c2da924f0055037e2488eb7063e3ce40018ea109e613fc06780d501a63c4c38f8f33279a1f0c37b82f101bd143e7998f230656467451544ff893e000c2488eb71e7a13ee2518f3b094e43c479b44f39d42122c79e44c99e02131e9e18f3a89233cf4001831f1e72040475081031e26122e2a287d91dd1102e1e7840f01f610544d6437782023a8479c80eb008e01fc3e08f3d215e4dea18fc54100073cf406a80d101a6382c7068f41099e000c2f785eb1e263cfc08386c902163a8475b8f3304463ce418f83770a8e14f428743779e7a03ac7a193cd0df6367218fc0030446))) (q (ReplayFast.packedGroup 6 0x5e408780370002034479a81eb138e3cbc191800481a307dc0bc8031064e104c371823d0eba0ac2007c0c900363cdc75b80151e2605ec3b283df001e3b5402480d11e8611b404381090dc62854713810b1e72041414b8f7f08223cec271861c8217389c2e98f430a92139c7a294130dea332a084c0d11e8611b475b801b1e6e03240078ed500920f7c00a8f1303ee05ec50c837b020a10a42a4821d1e7e016c0c68ea0820b3d0c23680011e723dfc79d887b00b63a846cc861d02070ca427183e881a33adc00d8f370192003c76a804901e6024400a8f1302f600047058e0d21223a84035818d1e7e152429f85451e723d0420d8f7f1e76027c21580d1015a3cd410e81f30632019c20682eb160d02b650a88c71c2a18a4056849f08bd034675b8ed500921d9400a8f1303ee05ec0008e0b1c1a0c8c3918deb09c603442098a1510324ac2068cf3503e60012007c0151e26032400d8f371d6e05ec00080d12122038407b809b013a027c7808f2f1e763a8402080f31b46003c3e88f4522524c249bc8f3881c33a84020842b01c1034600d8f3707be032475b80151e2605ec7068f4308da021c07b842d085e10ac97f8f3b01a231d4251877708a2321207bc06503ee08741938413142a00a4068820d080503ae7058e0d12ea03862148f3b1efe3ce2069c09f1c1638342ab8a970a1e127c87840d1823a141a064c01b1e6e05ec00090910191032e0798d930149032600d8f37057e0adc31680671d423adc056849f0946032423140ad80823b943e186f701e6029200dceb700363a84a1587c30dee22ea00dceb7015a009c02c80571e463b540658f430c3e129c02680d10f6a2124225801b089d03463e888ba8197129c15a8f3314561f443eb91290eea4e047a2909f26f63ce2056c17b00020842025c4d1099e3d144448f408037006c09a8260802b05ec00080151d42012c774817d015902a625393b480970054750817b0002012c7a18f3d019600048488f370a920acc15a8f3902d23c8c7998eb705de2a0a025c17b0096005475080d101523cf2068c17b002a3a8400080cb9e7e062c056c7fb1da902a607e81fd0002152484885451e723cdc7a0841b26f617bc894886d18ce1fcc27b8f330dea1284053cf45216a3cea025c0151d4205ec025820b02d20752025c0151d4205ec00087fa802b082c03d818f0a063cfc2a4807b0416063c79f845308363ce40c48ed50a06047407a817b0052141c79b804714c2236a002c09105b20cbc1708f4501460c848da40038052056a000c00300023adc0808ea1020a3ccc79e80051e82133c00a8f1303ce012c38380f71e5e094406980ad05b1012e0008eb7019604147998101000a3d0400a8f1303ce3cf42f7800301d6034410b8215081e05ec79a839f072900060028f41002a3c4c79e85ef099e03ac04880a709ee21ac434886f0dee1c1c10b80a50002012c020893f1e463a841578f33067602a2053cf3d094e130479b40158006035406880d30d92042c75b8f33002a0b841738f2f04a20b6200ac0e10fa2034406980d50d923adc0838ea10082005479e80eb143652640538f371e76127c74440e181c23b5406880d301aa1b2475b81071d4200147a0912920aa23b40bf818d1dd23cfc2a48f3904464de408440e1800a3d040e38f0103da000c06880d301aa1b2475b8091020e3a84020810b1e663cf40028f41099e1894189830f1e6a3e5c79740158b0a3cf40028f4102063adc0708f13020e3a840a985eb04463cfc79c816b0a923ba40d893c7002a3c020d8c3b1100100560858f33020e3a8400a81c70b3206160bf8ed482d700141118f391e823cf42f58f3f03e21524774415381c23c4c08381031d6e00141c38f4082130d2479d40e182063adc79e80051e82133c00180eb01a2082c2f781e702123cd40708ee902a63cdc2e288950f3643ec4079081042a3b54281818504323cfa0a9c4a724a622ea084c0051e82079c79e85ef0416040c75b80eb02a6085410b840f1e660424750850326ee3cfc2a482e51e71054e0028f4103ce3cf42f784cf100e203c44987750b8e1fcc3c387890de64d447a2412b80e23ce2081cf3d000a3d04267800301d60344080810502063a847998f1300d617bc06580e11e6a103c10b840b100d038609381e7073e05e42e2817b0f36203c10a40cb9e7a00147a081031e2617bc08080eb1dd2140ca2d880b20aa0382064c42b1e75021699c8f00802b000c396873901a6382c17082e702a5001679e80151e6e02140648ea126ce1f043e390af21be1c1c9bd8f390a82154c79f8ee9000a214c79a8f01280607bc76a80cb019f071c78940cb8be20a2a064c085002a3cdc79e80eb0202041c0648eb71e263ce42a085531e7e3ba42f8831f0fa61c1ca2d4085810a041c78980c91e7215042a98f3f030a3ba2064c0151e6e040475b804d1e7a129c9bd88510dee0be2042c0151e6e3cf475080851e72011c3c540858a82154c0c340159e7a005406580c909a213347a28f39261215042a98f431e7e3ba404283a902563a840c380ce82573cd42148f3d0212041c79984151e2630ec20786fb20c20f42067cf4300061cb439c8f3d01d6035406880d3019e382c750812b1e261b2438f8eb71e66010437d887d1e12045417082e71e02054e18e8f2e82573a8479e85f102a603868e58ea0810b) (q (ReplayFast.packedGroup 6 0x65477481e300da006c23a80d3007e3d0a00dc469259e16ec6578ca90ca24494653933306e100260228f390002006c0828ea1001206840cb8f1302163ba2004c03b0002006c082800926c210bc01a845f01d600147058e0d18ea160c3ab823700ea04563538f3c820b068c84840099d423cf400d80451e7200140048f1301be1f647a08ee90bde065c5384009800a011479c80f9099a002200dc0451e72001479f81151d42006c24f8f3d099a048407c8f13001300248dd87cb0209002624f80451e7200ec002937908d63cec0048d5500fe23e475b4121899a237c436912920aa11ac00491d88037011479c803b000a4d842158f3b00364de475b8855039a072c3838f131e02078408fc8b71e79045679f80451e72019401d80050002067c10881951e263ba40f1811526c210ac79e8f3b116e431c9bc411583c63cfc0228f39000a127c79e88df24ce22da075c0451e7200ec002811d023e402c7748f01093e214c3fc8ff90eea03ac79f81151d42067c78988df1e7904560028dc11e7903ae08e8ee900760b440228f3901d6160c7f381a31e263a84085c7d91e7903ae0008e0b1c1a15f43ab87fb256e18a431582bc808b00ec032842908c220d42dc8e290076019441a842908c200b40028e0b1c1a011409e80eb107218ac95b900109be139c15c8109932229da075c001027a1fec01d8065106a03ac31482bc81d7048c0908065106a10a423086ad1c16383495b86310cbe4c247a2915726660e32022c03b00ca20d4214886108c200b40758f010126127c002803d118a056c0848f3f07c225649848f45008a067c0ca82b51e261a542218ee91e661f747a0806d062a058c79e40458d5a0f844ac93091e463cfc214849f1d42011429884431ab63d0479e8fa30bd62212084c0eb1e0200140008e0b1c1a45cc0cb81a11d423ba478988470212091c56341098f8e03d4002882d1e4503ae01d807380ca20d404d811f0852118435685b9039614c4a10403b800a00ec0a58a7080773cf40758ea100e63cfc01d8ee9000a17c478981c71e02214c7fc87c7020b23b40e68eb681ef00149b387c70e3a15b2075c00100ae03960a5821081a70ad484f8f331e8a279426883150f6d00ee0398f3f1e7a034c79c85531e8217ac0028a71032a3a840398f3f1e7a034c79c851b000a154c7a085eb14e215b40c9871d00763c4a069c0731e7e3cf428d800508d21424082811d01ca17c42f58f131e82067c0e6819303be15547508eb7121a0134020801b1e6e03ac79d80f701a5041628480731e7e3cf423480011dd2157c2ae85bb0eca1d740828ea1033e015c1088f1302a217c49e78b4b19622e841f1836f072d04160028dc10fb23fe47898853038e3c02072c0731e7e3cf428d800514e215b40ca871d1b823a82040c0811dd101369bd804d094e0eb206bc5f11e2501ce79e800500e6127c2bb80d70d4d01ce2bb8f3d0a5e3cdc28d8005000229c43fd8ea1008e4d9c3e087c321be1b3c0398449089e3ce400c861b003a150453e85491e8217040b28ee881af14bc79b80050002129c75b81cd00ba02ec0ab8287149902064298f00803723744764005800a3cf200ad0750b05001e7058e0d0f09001600d8f39099a01c400280151e2605ec00081cd0392074476a8f0101ae3a840bf818d1dd23cfc0fb8007047203940408f370842010ca2440e583da15147a0408188123a8407c8e0b1c1a1e140308001104212ec7918def1b0e0bec79990691e5d001e00280151e26073476a80d71d42063479f80f903923c040e8801b1e72133403880011c1638342fd8f410f0a07b40038f3700c2208425d8d8701760cac79982fb20aa3dcc7974007800a005478981c91e02073476a80d71d42063479f85fb1e8207b42f4817f1dd207dc021801b0226024c79c842101f2133404091df110a25f43e5830d0942001c3ba86c91e7613f427186c11e89035e0db800481a301c4000909105663cdc791842100a2147c9bd88510d9e420c32e851904b204ea00dc00502f605a400280151e26006c0e68ed48037006c75040318dc60afa00dc17f031a0b34774400f89723dea002c0151e2605ec7058e0d00363cdc0028ee9001e035c07281f901a23a840c3817f1daa019429780310852163c80084790a7a183c4c992b70a0d00c600d8f37002a3c4c00781f51e0207ec7a080e51d6e3ce40188f3b0856378a068c01b1e6e05ec064c001212100c625181c0801f001477480151e2600c400d8f37019200140078ee900da3adc07980151e2605ec0008e0b1c1a4244750817f1daa373c79a80d10d22071c0e785fb1e021e147a081150209034606480151e2600147748e0b000205ec00d8f37001e4244750817f1daa373c79a81ef00da3adc0798e0d038e360c780811501a23d04082c4cf138e3cbc19182f705b5034607980910002150479c84cd138e3cbc19189f313da3d1479d8321236a368a007cee902f600047058e0d0e5200a4007875f025203448488507030a3a82068c17b0002061c8488ea0801f003c1d440319e7e061c0c08ea1033e3b52007c01521463c4a002c0151e2607dc0bd8001001e05e442b80231daa00142a48f3f031a084475040059d6e005478981f702f6003c42b8ed5009203240bc8031009603cc79c8071000a3dfc79d4005802a3c4c0fb817b10ae3b54024931b1e02) (ReplayFast.packedGroup 6 0x154c0d540ed819200044f690e71ab5032679e86f301d63cfc79c84cd00063b5402480cb09463cec21580ed1e2600140858f410abe17ac6fd8ea103320322085c6f31e7213340018ed50092124406540ed899a000c76a80490196128c79d849f01e600142f88ebd10de1c1c10a947503ce3c0424a8f4081d71bcc79e80f300063b54024800101d603bc79c80ed1e6e0f9c84880ad1e26067479d8ee9020b128c8408a5f014903b626680ec81df03cc0018ed5009200142a085491e823ba404081110fe21bdc84188bb014a04e479b849f0a36016c45a40ed894e032a075cf3d00063b5402480051d4223f479b8045094603960568f3a8103000c76a80050a92020206fcea11e46001494b8f3281a7037c00180d281bf12cc030842b000a36246aa83570aee4ccc08a40ad8856000c76a8005000202b42a085491e823ba40f8907f0fe23fe437b87c711da3a8402d83e721223c4c2bb88b9108502b679e8001015a3a840198577212102b60798f39099a000c76a8049085600146e0807f10061f043e187cb215e1bdc3ba846b0032037c77485451e82038478980ad1e0207b474280a50b0a127c8dc40e18bde006a056c42b1e7203cc00280031daa012403f87cb0eea13343e090af08d6006406f8ee903fa15147a0853f00e2024404f800103364c6c05684e301d2242c1868f291e6902b679c84cd000a000c76a804901e601fc3e090af08de01c40488f450c3a3d0c0568f3506423ca2056c00500063b5402480f300fe1f2c3ba90551c16383405688c71e6618a44f28dbf003a170453e40df800a37047fc84cd013e000c76a80010fb2214ca01907d1e263c0479a8f4113da12543268327093e3d141f68f3281a741ac6aa40339aaa3adc079842b1e7213340018ed50002016c1088461093e00cc79f80d303323c4c421918711bd034e001800500023ba42af81ab13da0c346f4946f1e0100ce0018ed5000a0f9c0ce8f131dd2210c0f180330f99033e0e48eb681131f0c84183cd026d020e9be9223113102069bf8ee880fb3ccc79e8f450df212a4349870d0d52117a03acf4300b617a479e846508c2186c24f807500fa13d443687c5007e1a0a03ec05b08c216c47a1846d0002084479e86f50df63d147998329055e03a4508822526ba0e1203ac05b08c211943568f431e7a382c03a84a90dea1bec7a28f33055e284484686e680eb16c4384808907ce12fa032c49f094611840308eb680bb11b400084fd18ce1bd4799884f1e89015e002820503f63ba4a2d8f1280134d9c907845a8007000c75b81cd001216cc302800500ae3cdc79e80031d6e073478981cb1e02078400485e901fa0854405905526ce3a84000917280af000c75b81cd001216cc00080571d420414302405780063adc0e68f1303963c040f080090bd2001479e80fd042a202c82a91ca8083127c25984d909ed000e00485e900063cdc02b8ea100823c4c79e801b81da0014476801b0f8e3d0438394a48083015c750804100063cdc0048005038e0d3479e80e1008a127c251849b1e75015e02b8f3d0012000c79b805d000202842d985e9000a082c0ec80651e7213340398ee9032a4242039c1e328b600cc403406580ca0394039405d81e63cf2001c00301da03bc7508057833e3c4a001c43d0012015c774805d00063a8202ec00511fa3cf2001c0af0005015e02b87d3063d015e00485e9000a3fe4383885328b6033c780404591da03b447c403b861a03a2019d0af21be11ac00c8164803703f4002804111da1f0c3e386f70e0e02946d19475093e1322001c11d00ae06540014009800a00040048f37003645cc75080331e263cf49b387c1215e437c9bd8f390a920112019c001003645cc750803300123cdc0028f3d007623f475b403b84160004706805d0396074c780803b01260784254942f01fa00140008e0b1c1a3a84035804726ce01f43e087c708121c1c10a84ed081a0c3419e8f3306da0bfc3c2403b968622aa019c01b00123cdc01d85831fce068c7898ea100661bcc02380f5000a01fc3e587751e7a037c3f98f408067002479b801b0076160c0d18ea1008e3f9c78980f5032e3ba42b18131000a01fc3e087c321be1b3c8e987e90032045c019861b06e6113424f85230f523cf44788fad0db100ce014839104a62d541e493c08037002479b803b000a3cfc6a78a7b00363a8402380330052020c6ef87c121be0f3403a87dd0b32094c75b80b9106101d600281af02e201160e38080806700ec6a7801b1e7e00a46ef83c9079a4b143ee835926e9006e79e819f1e263cfc01d8d4f14f606542f88caf0036292492d803311c61c2a019cf3f0076353c0048a7b032a3ba4036819f1e26078c79b85f113ba276c00d93011fda292402292cf24b64bd47a08caf00661d846548d5b1e7612844268c7b07c61b44a0e86791f6900ce5248fed033e3c4c07e8f3f0be23ba40f1806d00ae382c706855b256e27fc01989d4808b067c78980fd1e7e17c402b8e0b1c1a1d7400e922b256e0904019c0d30065006e79f819f1e2617c44ed89dd01fa00ec6a78a7b032a3ba40f1806d0002001400d82e3061a4f3c79c88a509a2132c7a28f3b0dca356a00dcf3f033e3c4c2f880091e6e00ec6a78a7b032a3ba40f1800500363ce49bd88550e0e129200dcf3f033e3c4c2f889db1a9e32bc07e803b14f6)))) (q (q (ReplayFast.packedGroup 6 0x3cfc0038f3b012e000c76a80411d4201ac02180f5008b43648ec404180123cd4190801b1e7e3d04105800300823ce40388f3d03ca001c79d8097000a03f42f888a48083042c0b4403381fa3cf2004c01b1e7e3d040038f3b00063b5400280011e7a005c07e85f11d6e02643268f4500663a84021800923b237ec79b87c10f961be4030911f0eea3ccc02080bb1bba017c1708f2f1e4608fc8d84033800e3cec7a08f3d01fa006c79f85f1002e3adc0198f39084a01ec00080990c9a3d1402282b505523d0c9dd86f5225221b475e40458036005c75b8f411e7a03f479f85f100663ce40388055000202643268f45000e3cec04b8f330776083a019c001013219347a28207000e3cec272803301d21c4c18683271e5e3ccc4f286f910e201e43908f370da610a4466403b82d2042c79c4033800e000446182070e26264200dcf410a823ce40038f3b00063b542a2937900663ba200cc46d00021bec37a8f330c4e3d12005c0171d6d001e79e801b1e26002c79b800700063b5400c85410a8a3ce477484cd11b600ce7fd90808033006c7898f3d01fa00147a081e70bde085400c88068037006c79e403181c63cf475080f900d600040188f3503de0afc0258723205a3cba00dc00b1e6e001c00280190f824d9c7508011834a004200cc00b1e6e001c85790df26f63ce42a080811e81004600b81691d6d002e00380d3015a3ada003c003002e3adc00880550032001c79b84b301d5001e0058f01000e3d040018ed502263cfc002851f11321fb43cc80ed1e7900660038f411e7e3ce40018ed500163c0408980171d6e001404180d31e6d00460038f4108f6006479e40078022005c75b84b7096a001a008d0f11e6e165c27080031daa002c7808113002e3adc79f80051c16383444c87e50186004478981d123f6273c6f98585037602f40f481eb0fce3ba479a8ea1118e0712008c0031daa3cfc0058f01022607848428f3c80173cf479f80171d6e002c7a084e10b363a3479b80031daa147c02880111dd2072478985f10511004600583f91e81002e79e80171d6e3cfc23d80031daa00142f581c91e26079c01980fd042a202c403880f21f61ef43ba94791dd207f40058f3709661fcc24b84df0256006a005c0fd0bd600140f38215101e1dd440587bd0f66201c04f847b00063b5400094570fe6002c008801b007624fa00ccea101f20062019c5ed00063b54002841f085610c479b8f390a3e02fa00ccf3f1e76000c76a8ea1008601ac0028f3d0bd6133c03f8dfb0f821f1c38e801b00323cdc28f80f68037224c85784cf0bd63cec00284df09c63ce47a286f51866191c35f94b50ade1b043b585c3084e207480c40199e7e3cf42f58ea1099e00140018ed5008601fc3e5877509ee127c3e090df28f23ba43e3871d013e01ac0008e890b0a352c00c80e9061a2074780812508be47e449280c88033000c76a81f703fa021478940178032006c15f801b1e66006475080a9002e019c002862d0b320b84173848c8037006404482e11d4202a400b806700063b5401981131e02026c0888ee90016043c00d8f3d01e601240028001008a23b424f84a320aa3cec215887b092a09147a08f2f099e0384789810313be3d1479a81f309b9006600b801b1e7a0acc7a182af1e661bec254401780063b5401981111dd2044c78081fd0152006c79e80a100023c8c00c80c7002e0b8417582ef1e660c8c1b684091e86000c76a80050c8606740cc8f3f1e2617c4254821b0dea128c0534017818e3d0c00c8f2300063b5401981111dd2005c054801b1e7a03cc024800501461f443da87bd04ba097c0998643033a3cfc25486810332035c2b840c780323c8c0018ed50066044c780809b02223ba40548f3d01e601240028001056a4244799819d03320bbc1048f3f1e261f542f88a3527c6439406381e71e6a0d1c7a0864d01c9006600c80899d4200142cc401981be3a840018ed50066044477481131e0207f400c8f3d01e60124050800500020bac391807f0f821f0c85786f71b463cec26f94b51e7100ce0018ed5009200140198ea1011223b2064c01f0add00ce79e80a90192032c00d800300b600cc6ad84a901d612c47f288350d120e6c7a182af0df63cca075c42b20f63f52019cf3d0152032479f80cb00063b5402480050066127c07581390fda1e648788f4101db17ac2b640eb819602a42158033093e016c83740339e7a02a406580f300063b540248005014a1f443d981390a3600ca065cf3d01e6000c76a8049000a3cec25180a50fa21ecc065813881cb1be47a240cb815200140018ed500923cf479d84a3008a3a8402d851b01423dfc79c842908ca11843568e1c81933cf407980031daa012400280c91d42032c79d883f1b45032e05680a8811302242cc40c981523cf40018ed500020f9c8488f13033a3ba407280f300920412054cf3d1e6e001447e8ea100063b540548f3f019203bc79c40c9917603ec3e840a991761f443d980f30a3e226400c80a880373cf407980031daa012400280eb1e7e006c79b851f117602a43e880192879006e3798f3d00063b54024801b1e76128c26580ca8037032421480eb1e7e1bcc79e80031daa0124002801b1e8217ac26780cb1bf6127c7508fd500b641ea00dc0c901d63cfc79e8003000203b478985f100363a8402d82110217) (q (ReplayFast.packedGroup 6 0x67c0ec4019998e05b46ed8cce802f151451940118b721ac41c1400f8d720522005c16908fd002601682d4800f05e409382a0800b00a41148b5a80072bd478b400180163d040018ed500223a84021800f000a000433580808003000479b80071e7600242508f3c8013001400180011daa3cdc79f851f0022001c79d800b1e82108c750804300123c4c22488450ee21ec43e58da111da033c780400b80023cdc008800f00063b5400285530a82152c0d68f3f0932147c537400180063b540088ea10086003c0028f3d01f2006c000800b1e7a001c79d800f0852001479f80171e8217ac63d801914e1005e79e80110002003c21480071e76000c00285530a9606b4536927500c900060088ea11e7a03e40038f3b001e005c9848f4509ae000c76a804300123c4c0028001093e00c479f807f0f961dd49c084f71e6617ac7a081fb0aa613940d68723021100c60088ea11e7a03e40018ed50086003c002801b8a823d0441380808017002c00d80091e26382c70684bb1381006e0088ea11e7a001c79d800f002e4c247a284d700063b5402185e9000a006c3798dfa8037006c007801726123d1400193091c2a389c40c84771072117c00f8d1c80373cf4007801726123d1421480071e76000c7e78e151c4e2064032883908be007c8b080d919d5005e79e8f4300063b540088ea10086003c0048f13000e3cec00284cb01f201fc3e58775002e3ba40fb85530a9201747a085eb1e7d005e00280111d423d0c0018ed5008603e403f87c121be4154236800f00123c4c000907f10a607c47808f4109ca00c45d84011801e001c79d80011e7a005c02d84290422004400cd02300c9004600780170852001c79d8f3d0996000c0088e1500ea4c2415a807c8023003c00b801108520024789805b000e000c00d8f410a9600646a58461106a2bdc2d586ad0392130a00dc01700223cfc0048f130002016c10881991dd2001c79d8f3d0996000c76a80050bd651e414987f90b121dd478084f701e6033a00cc00f002e10a479e80091e2607ec2728c3b0bce00743428689095200647a1401780063b5479b8051000e3cec2118f3d0942004479f851f0892212c1df80091e26001400b8a6f03323ba40888898802f00440018d32802300240088f12801f002478980171d6e3cf4007801b01f20a3c750401b800e3cec79c937923761f2c0048f131e7a003c0018ed5000a00049788ea10332006c25090911e6d006e0048f13001e00140018ed5000e3cec79c937923761f2c9788ea10332005c75b912910da21448c281c91e02044c79e81f709a6025c97484f91e8200642a28f4301a23cfa007c00f00063b547748111000e3cec79c842509a601c40048f13012e00cc3f891850dee3a6c242801b1e82162478081c91d6e012405280f10156197479982e104760b1c8ea8f2e80373ce40038f3b1dd2003c01987f1230a3a6c2c286f7216e006c0048f1303f600044f98f2f00063b5408880411e0206e401d8f3504624312020c0091e26000c76a809b0392222475b8f33009203c4052403b80123c4c0fd800113e63cbc0018ed5022206e479a833510c9006e79c80071e7610942698ee9001e00ec23880330fe2420c00d80031daa0444002861d1e860acc791804f12d500ce0038f3b1e723ba4007803b084a134c238801b00063b54088807100123c4c04b80050002382c706816720fa214ca0183911e823c0479a809b0c9a18747a182b31e46013c019848510be1a2c11d823f1e5e04b46c5832d16120b5c209879502360bec4e040338002026c32680071c1600ca01dc0031daa04440038f3b084a134c00280011c16214442a91851ff212140b3907d10a6500c1c88f411e023cd404d864d006726440968b090f2a05da00dcee91e72001c79d80031daa0014750804300364de2007cee9001e3cf200dc85523763fe43e594ab20fd003e24f80031daa04440038f3b1e72109403880091e26025c00280010946128475b8f371bde072478081e9001e03fc79982f505fa3cbc7918fff047e1a72007c1e900063b540888f3900123c4c0038f3b001e1fc487d90b7093a06ec18685891e8207ec36484e91e8a0c5418d8f3305ea3cba007c1e900063b54002907e8013005c75b80091e7a17bc2dd820b001e01b40358ee91d4205a40ce860313ad003e0048f3d0bde03f40038f3b09aa079c04b8005114a005c75b801b1e6e018404c80090b76000c0008e0b1c1a0c340198ee9007601140208f45062a003c79940459e72001c79d8425225252d479e40418852220c98484e70ec2198c07489310a92153c4c9873b1f8a05cc615824706fd00ee0048f3d0bde03f40f38005211100ce0048f3d0bde03f40f3800511ea000c8408ed4801f005c75b801b1e6e01847058e0d06363cbc0078ddc8037002479e85ef000e3cec26a81e7000a128407e84f710de1c1c10a4009800e3cec00484cb1e7900260208f4500123cd40f2801b1e7e3d040038f3b012e000c76a800100663a8402180f523b201143e383190e0e27cc02b85f11e7900ce0018f4100823d1400080091e6a00cc02a804b063227cc1028ee900363cfc10580051e7a005c2f88eb700e600ea02acf4100e23ce4036847c8097002479a801b1e7e07940038f3b012e10344038005023d0106020800a808b01ac022404180123cd419081e50036) (ReplayFast.packedGroup 6 0x28a47fa9163098a02bc65985b70096099c8b688af0c0e095c33c82a70d320ebc1d5872b0a8a0f3c0228c5f05da00642084017a746003403185090b6e45b43a087650042011c0268ff5006a09bc514916304ce22bc0df84350a7232cc00b8051010e058200bc16904660a940ec83ab002e4c5a028cf1d1d563dd47be80711ed901363bc805107ad00d60068271006a44dc28480210e8200d46c78765001a011c0318cb30f02118c2db848102620f2c54b89850102476a01ac00d008e14243bf916d009a018401a803907ae0acc152889c80c31cbc3b28077260e019c030942880ef035443383d680cf1dec39787790eca4c1c3c785e100c30e8c1eb82b30ce501363bf800d00421d94284847508ee01340338488809b011c026943107ad0136284800d0efe45b40318463260e1dec804877900421d94026878f00c2019e2a4823307ad0186284800d0efe45b439780210eca0ecc1318240809b14243be85730bae0994193832d1375011e031802127c215dc68584e5008e11d4026877d0ef21dec983878f24f2081c3c08aff04c901369f085090e82199492d40479a164f84272874118d611e43bf87f6801b408c2848047009a018400684810f060a74109400d801a013414e864280c3003402680630042011c70a85090e82019c3be87830d62363c240846300c20a741fa84f080cf142402393d30b6e0034296874100ce05a48244067801a013403187410f0a0c24191877b13560e84459900909850036026804700c61424033877d0efe120405a80770ef23c440469165001a506c9a740778efa0d64185816907ad019e026804700c600843b285090e82363c03387830d621204231806100ee0d645dc83ef023501de02385090902008402687411b1e018c23180611c2a1d940ee81db21f207d4348811a80cf013401085090e82363c0238063046a019c1848077010b11649e94077804228a432b87650a121d048138ee307be1d42033c04d004228a432b85090e8246bc0108765028d0136010804700c632cc02686990d560d74182830b02d20f5c3b285090e8228a46f5861910464f4a026c067226e011c28480671dc6018c659804d00ed019e023850927a6019c355804700c632cc01088b300fe01dc0ff804c80ff1d943a0826d1451019e0238063196600843b285090e821fac03380778a121df43bf82910902016c03e4067945209b49e9404780c632cc01087650a121d04033877d0d5628a403b807f049a021430c916310461fac34c801d008e0e343738fa51f3e12847d3407f80fe021603180670d621424010877d0e82363c73e8a29032227ea041c063003901fe031806719661aac0aa8c8e80ef1d0428487650042018c033877d145201dc03dc9ff049a199430c40778a121d94010806300ce1df43588a290f061d044ff8e7d09121524394407181ea25a2026c04d0fd5019e0aa807d07ae2802031c5b7025e351a026c6ab06ba01f415d4021804235ac1ba914680430dec3b2804d00424f6c03d857700e2018c03f806700c2164ca3e8303143a104c348407181660132031c04d00c6018403f406386f60134031808500f615d439b909b0d3215dc9ed850901121e0c8b6807f00b601dc2cf807101061a42044c37b009a07fc03f40638a121ac405b8ee300c61e7a042c04d00f615dc9ed873700fe018403b87bb010a09540419153256a43e43764085a192262414f81588107009c010837d17720d647cb83f080ff013428485b718e501ee28485b7018901361ba804d0462451a02ac7eb0d322092026c37b00fe01340418783028243e4127804d01061aac1bd807f0f06050495a86af06ea14243a0807b00aa4ac437680850fd61a647b28f8b1f121e24599408586f60df401e84750cda069c33b405586fa0dec39b87330eca168c2d086eb118e015203dc0830d5e007404186af06f636ac026807f0f06050495a81fb0d921c7c1819209049e1aac1be803d0e6e1d9495885e7203a01ec0e389490862502c254804502ea42cc6e38f8a80f70dec2dd814106fa00f439b87650a1214cc2198545281605d41c6807a81071ccc500404d8e6628041ac807f06f61e0c0a0822d0d561ccc10f83b9010632cc1be803d0e6e1d942848741082e231c1ce83ef048603a4996923708e61064822852f009a076c34c830081071cdc357807f06fa1ccc1698ea480ff027403f91e11a621ccc89b807f23c232cc01a83750a12260423184810262020670c809f01320d641bc810d04ae281c5048a030e2e250203fc0350e6644dc70a80af0b5e351c73e407d82d20c94108407b87520a14018804504ea09fc043907909de330a03cc46d0132027404d83bd1c72246a027d343021a013c9a640759a663bac7a584ae80e719ec254407185460c0a032c50b1a8a3c442c5404d81b627441a04047803a1fac1c686e70d323e847d38f9f099a236c210885122521b3c43680710bd2019428d8449009a011c1cc40718fea13dc75880f306d501962c18a7b1f51017e043876a80bb438c00e40318f4200c202cc77b09b5015e0f493c680ab1d84199405180b20532027c35b02bd012e4ca8a7a8093021c8654045808a311401785be808b00a422240438c1a3802020c64505d100eea4e88a911a2229c7d786bf20c6235c886905327221bfa019c50b0b52162c2588310806300a4528401b82d2))) (q (ReplayFast.packedGroup 6 0x5400d801f078a006200fc0291be2007c01080231a9e0f142ba89828047353c2ba8942804324f404b80931616223443c8dff078a242200fc947078a261a00dc015144e284c6a78563005e15d46f88b4b000a243c09a8d06802b005400bc029002e254a00cc02912a5005e1e2899e802b1cf4014898b28d9004e01482e10b95001e1b384090de605ec71780130d261a3400b8d050036001c1c892892312005408c858315023d64754839f07460e9c00082b709263d3412282c2802b46241eb83670b6e519c0a7901106aa0fdc03f400782f638bc00980171a0a006c1eb868d0d260d9c9448021000e2a042c18015029e519c45983550979001e8c4821f0d1a1a4c1b38019000e1aac1c4821307b24c0c200401b8036007a010c7410b0629ec728401f8d2600aa00dc01f0036462200fc74125120464551401b87ae1a4c00d81cf0f0a1aac1da80370492091c5148d9e803707340e78367056e0e741d281f9079e0f5c346869308121e1438186a900364a2408c85831d923cac7ac880d1f0d006e14a83d70036142439d82770911006e14a83d70ac614bc295873b04ce458c03d836909d604342dd8c8521ea0d4a00cc20302f2001c01b8023090e421a00bcd0502f605a40839091002e16e492c401780260acc0bd8169261e041c108802505ba009c84880171c5e0ab424b819f02d24c3ca18836708124a2400a8075009d005e0bd8e2f00260acc0b4930f28620ab41b3840901ce035416d90910ff64a2400a807514f64d32009c17b0026005c1b3801902de0cfa00cc01302ba0d9c0bd82990ce1005e0098367057e271414d815d0ce1004e1b3870f00261db40bd8367057e4ffc00b918907460e9471786f128ba139c2f0855f2512160a00bcf0d06ce0fcc03c83b8802705ec29a817b02d23c340098e2f06ce102400b803f15de38dc5ff82c9198d005e7ad8ecb1e9e0d0c41486f704123cb2009c6330571000e00685090b6e408c00b83dd0006385493a93d303b6013405c80130ec2006463e92af07ae1584a5884290109006600680b1002e16dc00181d7043e00bc009876103b602e4811850907ba4f4c8ee8e15010600343a0808527723c44032843302f21784876867706b24c145ea40138026003405885b70006142400b902324ea0f749e9804d049e020c1eb804a8027142400193d3002e16dc0ed80b9204649d41ee804d1c2a093c006813f18fa4abc1eb94b1010a10cc822838b02c1000e00f85b72046005c28483dd0036093c041800d002604fc01883ff15ea3d8c751843f031e077c00140138a12007c775824f001a00840418509002e0f740a2800d003e255401e8eeb0026077c00c40138106142400b83dd028a003400f8955007a3bac009821f003309ec05888b28027142400b83dd028a0034041801f12aa00f47758013059e39ec01980b906a20062009c0830a12005c1ee8145001a007c4aa803d1dd6004c01c83b7006900e60418509002e0f740a2800d003e255401e8eeb00263fcc01ad2cd296222ca00fc24f001a007c01a86af005500d600b850907ba05141278083001a255401a88c5005500d6006808312aa004ca33852f049e00ac0098157028a093c284801707ba00343a083fb0a6e00f41bf9257008d007e0ab824f001a00d200dc19f042204040ec4013802e408c2db8083001a142400f85730a5e007c3bd87270036004c146808d0fc61cd2009c363058a1dec23485490a8240241f582f30026015c40283db019a120a00fce070ef61c9c2fa87a3011a415c42c87fb0ab60cdc3269042802f093c00f8157001a005c1ac8035827e058200bc00d0106007c0e38017083a04fc1ff803515ea392201ac09b003e05540a289d10ec2055c0e5800d0a121d044d7837f048e520200bc017003e071c0e581552046003498d809b01060b843738035008e00e4470822f0fd63e2c77c8ecb1eb63c747b686091f0201b40f18315215100e600b801f038e408c006931b010600e2023c5590d3100e63738183006100d600b801f038e408c006931b0a5e00d434c87eb028600c201ac01f0a5e071c0a281552046003498d809b0d5e1154135807d170200c200bc35d003e051400b86ab039600341838d8b14020164046401f806a007c01c8047002f241c1b08016809b0f9c108810103b9011e28493d3003e10a422a850d004e00e401a802f087a16dc9278e15001a020c023902326361d043b085e1040241345ea4047808a12a41298ccf1a5a1b6418b8410803f00d428493d30b6e493c70a9023001a011c1ac804d08c64ccc13986af26364fb400f807d03921b64018827908710136006850927a616dc927845d0055011e01a83590a12452c05c86b10136020c00689bb00322c2401e81c3226e45040464035a046003498d8035001a04fc2db924f2046385404183ff15ea3924a5880470d6202e46bf83f521f239d44dd4047801a020c1ff850927a60b84231808500b63b0413a9328806b16dc927850927a6008622a802a803346f41854017a65a1eba001c3ff00050036023800d00c632cc0108035002e006451482670772012ea338054803335aca0683d6802f16dc01a8047001a095c0318cb300421d942848741009a28a47fa826f0c0e458c05793d30096131400c8017039a04346428045010e0bb200cc7410a121d940108063001a00d4023804d04de) (q (ReplayFast.packedGroup 6 0x31dc30685bd0a0201a488640058006353c2b180070c720e3437384a90016001464f8cab0b7a471c1f24005805e12a40028c9923923e0a002c60d120a010c5a580051182140492e40139892310462189051879004600583c9226223fc45f802916a22d140218b48801f000457d8002801b001c31c8009071a12a4005800100061cf45d3800d1736003c95c8ba1120a51b45cf400f8dce395a006c4a900160d3c016804500e60042005c007001900267178002800f017400140018002001c0148dd8800f0e048a380018f061df400180090002001ca0b86af0d622e9c00e80451992002c86d8cbc801732044f584a905c2000c6a7856300e61afc0098d6b232a082c648808b0afe32aa003c001005e2d4494380018012001c001805d0006000402293a90de6002a000c0010006005400790db005e0f145a7400f8006005c33c80091a9e003c5dc83591ad626640fc88d507b2101c12b874506620c0c1a582b6802b000401785f88003000c9d480090002001e254802f0006436c00383d500610006000800f8de6000c6a78563005e436c005801d05020e341e68af10d6235ac1a9820b011615e4658400b8006436c90686950ea60e3402040018de6000c35c8001008a436c34a804080030024000802f0812000c86d8ba5169e1d3c1e6800f09562ba2000c60b0c361ae43c386f3001200bc20480030c721d343738021079e2ee44cc804110b6105c359825b115222fc19c82b50556127c72e8e4324921bfc756800100a608fc469806b07261f7c3f08dc9001648b2004c4090f061df40018fdd0cf20024a0b86af09520074022868f17720f3c00a801b18022fe4010c74d001d006e00a800917720f3c001877d0f06505c357801d1fba1a3c373838d06b23d7402284a90cf20e440178409078a2d5c5a7874d1a7606cc87480ff018100560178020801300bc2e540038006002430d801d001b00a416540038036002400a88e3001a23a4454803f004639743a388bf0052172c11580031101006e004801511c6003447488a9007e008c3a388bf00520f142e5822b0006006a011c029004345145a84009802a00a42e580090089006600c8b4a802b2ffc01481b4801b0054006834e802b021c3b78015004200a403740158046021c3b785630029008e010805f0e92021c865802318da0f2401240238042021c3b790cb00460e3c1604025810e00a45b4402180be1d24012802702e200ac019802907e63c7c1dc8021079a249a019c025004500ae01280870ede432c3b393f3259d009e01280870ede432c3b3827d00520d941e693f3148d0096043876f0ac6405a011c0870ede432c9604021810e0f1c3b7400b8016141200fcf9117e9006e5f781a917e100668f78b52802f005c6b580191fba38b45dc835902d2006c223824b054a0c0a00dc107251500666b58d4f034a005e7ee8e2d06b21ba200ac5b31345004e01d800b802600a400d800a80270f24005c00b0026008c01f8015004244bc4b74015801600fc01280150026005c471801f0092006451c40258046002c01288e312de1d2c0098466804b00940104019a7fa0062010c00b0026012404380150046005c51793fd0041009612b80170016004c00a833f0031005600a800b0026005c0118a2d11c6012451e808f0771008e01480150046254400580091259008e41d8016802b002c009801500be094c0058013002a1dac33f89e7005224f47a489b8802b002c00a80170126025c04a87150e961d1c0128027010e00a44a389571d06396435a85bb00462d42013c02912650096005874b078a256c1e280170016021c3a38715002a024c04b8095134a261c4cb8e831cb21ad42dd8023a462165200ac029127a002c00a88e30046002c00489b8802b00a4009800b00920052010c76b0e92279a00cd15f13cd005601b87a5002d004e009801511d200a40108018802b005401483c512790056999899a802723a444587cf0016024c04b801311c600cc1708015006a24a401c8029004a00ac8ac864f078a009a01cc8e90016238c41e803912de28bc4c78093012a2e2a01cc00b11c600cc17088e9006a24a441e80390052024c04a893312ae2e2c49a403991d21f3c1e28015005500d645f8097012a1a8c35291e918461c6438d89e70d6a00d4014803792ae0f144d240358016238c445883d0126025c04a875b1cd216942dd83cf0b2a0f044c3864f131d00ce0198029122a0f1448c4033879a00a486e402792862c2c4a340138026009c01988e91152009c01a8021917e2ef40104035802a002c043808f0126025c0488edf12ce40e413482571aea188c4f38607006a3c1c0e58ec4806b1d8c3a192b719a200f2019c61b0126024404a8919078a245476f896720720a0c75c81cb1e05009e01488e9004a009c010402b8e7e00b4952897f176a2fd2013c8bf001602546da8c2328d6279a012c0290031008e1e2898e803f383c6ab8bbc8017002c00f40218442265a00fc029136e24e400dc3c3126900664c783c51299005e4bb83c5005224e200ac097012202543bd80dd002a35c400d8d7a802b0374849877b0172005498682df011a039c8fd401581ba2c1404b80951b4a38ac3f794851c61002e00a80171a9e16042bf802f046216cc0058097012a00643bd80dd068a0f4c00dd14100b100664c592b8802b005400d801f133e) (ReplayFast.packedGroup 2 0x321b600044e18001005e1b72000c003000a1d6400386390dce0e3400180011cae3e0c89a80070c7200a4373838d0006000472b92b900320f1400f4005800e18e400486e7071a395c0008003226a000c00092b9001a001c31c8009071a12a4005800f0022004c0178a01000a320463c8c7b168a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43783 : (runProg 6 (evenMask 217) (s43783,get4 s43783 0) p43783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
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
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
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
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h78 h84 h92 h93 h100 h104 h107 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s43783 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3445,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z746 71),Z4528,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u93 93),(R (R (R Z5531 u36 36) u93 93) u100 100),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6392,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3725,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z910,Z4852,Z910,Z910⟩,⟨Z1888,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1888,Z1888⟩,⟨Z2677,Z6672,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),Z3883,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1121,Z5300,Z1121,Z1121⟩,⟨(R u57 Z2089 57),Z5818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7322 u28 28) u92 92),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z550,(R Z4380 u93 93),Z550,Z550⟩,⟨Z1288,(R Z5429 u93 93),Z1288,Z1288⟩,⟨Z2287,Z6100,Z2287,Z2287⟩,⟨(R u126 Z3204 126),(R (R (R Z7761 u28 28) u92 92) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u78 Z788 78),Z4646,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u1 Z1663 1),(R Z5569 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6452,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3761,Z247,Z247⟩,⟨Z969,Z5205,Z969,Z969⟩,⟨Z1925,(R (R Z5684 u36 36) u100 100),Z1925,Z1925⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6808 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4206 u36 36) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),Z5324,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5851,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2950 121),(R Z7463 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z585,(R Z4416 u93 93),Z585,Z585⟩,⟨Z1381,(R (R Z5447 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2345,Z6180,Z2345,Z2345⟩,⟨Z3263,Z7832,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),(R Z4770 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R (R Z5590 u36 36) u100 100),Z1720,Z1720⟩,⟨Z2623,Z6520,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z308 7),Z3805,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R Z1973 u104 104),(R (R Z5700 u36 36) u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2832,(R (R Z6992 u28 28) u92 92),Z2832,Z2832⟩⟩,⟨⟨Z470,Z4272,Z470,Z470⟩,⟨Z1198,Z5349,Z1198,Z1198⟩,⟨(R u107 Z2220 107),Z5960,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7594 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4453 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1473 u61 61),(R Z5490 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2411,Z6248,Z2411,Z2411⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z888 u20 20),(R Z4819 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1760 u100 100),Z5627,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,Z6588,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z329 71),Z3839,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R (R Z5248 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5743 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2860,(R (R Z7136 u28 28) u92 92),Z2860,Z2860⟩⟩,⟨⟨Z499,Z4319,Z499,Z499⟩,⟨Z1223,Z5405,Z1223,Z1223⟩,⟨(R u107 Z2241 107),Z6024,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7734 u28 28) u92 92),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4491 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1569,(R Z5514 u93 93),Z1569,Z1569⟩,⟨(R u107 Z2440 107),(R (R Z6312 u28 28) u92 92),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3470,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,Z4548,Z754,Z754⟩,⟨Z1606,(R Z5539 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6408,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u84 Z181 84),Z3733,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z935,Z4888,Z935,Z935⟩,⟨Z1897,(R (R Z5664 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u84 Z2696 84),(R Z6688 u104 104),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z366 71),(R Z3995 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1127 u94 94),(R Z5307 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5824 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z2925 u104 104) u128 128),(R (R (R Z7357 u28 28) u92 92) u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨Z557,(R Z4392 u93 93),Z557,Z557⟩,⟨(R (R Z1336 u92 92) u94 94),Z5433,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2310,Z6120,Z2310,Z2310⟩,⟨Z3231,(R (R Z7766 u28 28) u92 92),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3546,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u78 Z796 78),Z4671,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u65 Z1689 65),(R Z5574 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z6468,Z2589,Z2589⟩⟩,⟨⟨(R Z271 u14 14),Z3776,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z1002 84),(R (R Z5210 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5688 u36 36) u100 100),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R (R Z6844 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4239 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1165 71),(R Z5333 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z5859 u117 117),Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z7520,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z594,(R (R Z4421 u36 36) u100 100),Z594,Z594⟩,⟨(R Z1388 u92 92),(R (R Z5451 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2380 126),(R (R Z6196 u28 28) u92 92),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3320,Z7851,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3635,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),Z4777,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1734 u36 36),(R (R (R Z5594 u36 36) u100 100) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2631,(R (R Z6536 u28 28) u92 92),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z315 7),Z3821,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,(R (R Z5235 u36 36) u100 100),Z1032,Z1032⟩,⟨Z1977,(R (R (R Z5704 u36 36) u100 100) u117 117),Z1977,Z1977⟩,⟨Z2837,(R (R Z6997 u28 28) u92 92),Z2837,Z2837⟩⟩,⟨⟨(R u78 Z478 78),Z4284,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1206,(R (R Z5355 u36 36) u100 100),Z1206,Z1206⟩,⟨(R u107 Z2224 107),Z5976,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 Z3020 57),Z7641,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4471 u36 36) u100 100),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5498,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2426 u43 43),Z6264,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3357⟩⟩,⟨⟨⟨Z88,Z3689,Z88,Z88⟩,⟨Z895,(R (R Z4826 u36 36) u100 100),Z895,Z895⟩,⟨Z1765,(R Z5643 u117 117),Z1765,Z1765⟩,⟨Z2658,Z6604,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z333 71),Z3859,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u30 Z1081 30),(R (R Z5253 u36 36) u100 100),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2023 71),(R Z5749 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2873 u117 117),(R (R Z7217 u28 28) u92 92),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R Z518 u43 43),Z4332,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1227 84),Z5411,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2258,Z6040,Z2258,Z2258⟩,⟨(R (R Z3092 u58 58) u64 64),(R (R Z7742 u28 28) u92 92),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4496 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1577,(R Z5518 u93 93),Z1577,Z1577⟩,⟨Z2454,(R Z6332 u104 104),Z2454,Z2454⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3488,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z776,Z4572,Z776,Z776⟩,⟨(R u30 Z1620 30),(R Z5548 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u121 Z2541 121),Z6420,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3739,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R Z4899 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1908,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1908,Z1908⟩,⟨Z2703,Z6708,Z2703,Z2703⟩⟩,⟨⟨(R u1 Z389 1),Z4028,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),Z5314,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5832 u117 117),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7384,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z568,(R Z4400 u93 93),Z568,Z568⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),Z6136,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7785,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z800 78),(R Z4693 u117 117),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1698 65),(R Z5579 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,Z6484,Z2608,Z2608⟩⟩,⟨⟨Z289,Z3783,Z289,Z289⟩,⟨(R u84 Z1009 84),(R Z5222 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1956,(R (R Z5692 u36 36) u100 100),Z1956,Z1956⟩,⟨(R u126 Z2818 126),Z6883,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,Z4252,Z440,Z440⟩,⟨(R u71 Z1172 71),(R Z5337 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z5866,Z2183,Z2183⟩,⟨(R u121 Z2959 121),Z7572,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4429,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1392 u92 92),Z5459,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2388 126),Z6212,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z4787 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1743,(R Z5604 u117 117),Z1743,Z1743⟩,⟨Z2637,(R (R Z6554 u28 28) u92 92),Z2637,Z2637⟩⟩,⟨⟨(R u71 Z320 71),Z3827,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1047,Z5240,Z1047,Z1047⟩,⟨(R u7 Z1987 7),Z5710,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,(R Z7048 u104 104),Z2843,Z2843⟩⟩,⟨⟨Z482,Z4303,Z482,Z482⟩,⟨Z1210,(R (R (R Z5359 u36 36) u100 100) u117 117),Z1210,Z1210⟩,⟨(R u107 Z2232 107),(R (R Z5992 u28 28) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 Z3033 57),Z7654,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4475 u36 36) u100 100),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1554,(R Z5503 u117 117),Z1554,Z1554⟩,⟨Z2430,Z6280,Z2430,Z2430⟩,Z3375⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3694,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z902 84),(R (R Z4842 u36 36) u100 100),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1791 u43 43),(R Z5649 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2662,(R Z6636 u104 104),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z337 7),Z3863,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u30 Z1090 30),(R (R Z5257 u36 36) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2045,Z5778,Z2045,Z2045⟩,⟨(R Z2877 u117 117),(R (R Z7249 u28 28) u92 92),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4356 u117 117),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u57 Z1248 57),(R Z5420 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2268 u36 36),Z6056,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R (R Z7749 u28 28) u92 92) u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4502 u36 36) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1585,(R (R (R Z5522 u36 36) u93 93) u100 100),Z1585,Z1585⟩,⟨Z2472,Z6352,Z2472,Z2472⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3501,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z783,(R Z4636 u117 117),Z783,Z783⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z5562 u93 93) u117 117),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R Z2556 u117 117),Z6436,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z948 84),Z5197,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u117 117),(R (R Z5680 u36 36) u100 100),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2713 u100 100),(R (R Z6754 u28 28) u92 92),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4199 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1143 7),Z5320,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5840,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2945 57),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z577,(R (R Z4408 u93 93) u117 117),Z577,Z577⟩,⟨(R Z1364 u28 28),Z5442,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2334,Z6160,Z2334,Z2334⟩,⟨(R Z3258 u128 128),(R Z7808 u104 104),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z809,(R Z4719 u117 117),Z809,Z809⟩,⟨(R u65 Z1704 65),(R Z5585 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6500,Z2613,Z2613⟩⟩,⟨⟨(R u78 Z293 78),Z3789,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5227 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1968,(R (R Z5696 u36 36) u100 100),Z1968,Z1968⟩,⟨Z2827,(R (R Z6972 u28 28) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R Z462 u14 14),Z4263,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1182,Z5342,Z1182,Z1182⟩,⟨Z2188,(R Z5870 u117 117),Z2188,Z2188⟩,⟨(R u121 Z2963 121),(R (R Z7590 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z620 u14 14),Z4443,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u30 Z1453 30),Z5481,(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6232,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3651,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z873,(R Z4813 u93 93),Z873,Z873⟩,⟨Z1756,(R Z5613 u117 117),Z1756,Z1756⟩,⟨Z2644,Z6572,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z325 71),Z3831,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),Z5244,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R Z5728 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2856,(R (R Z7128 u28 28) u92 92),Z2856,Z2856⟩⟩,⟨⟨Z486,(R Z4313 u93 93),Z486,Z486⟩,⟨(R u84 Z1219 84),Z5368,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2237 107),Z6008,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u121 Z3048 121),(R (R Z7693 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z4486 u36 36) u100 100),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1560,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1560,Z1560⟩,⟨Z2435,Z6296,Z2435,Z2435⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z906 84),(R (R Z4846 u36 36) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),(R (R Z5655 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2666,(R Z6656 u104 104),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z341 7),Z3875,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R Z2053 u36 36),(R Z5783 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2888,(R (R Z7255 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨Z540,(R Z4372 u93 93),Z540,Z540⟩,⟨(R u121 Z1271 121),(R Z5425 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2274 107),Z6076,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4508 u36 36) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1597,(R (R (R Z5527 u36 36) u93 93) u100 100),Z1597,Z1597⟩,⟨(R (R Z2480 u46 46) u64 64),Z6368,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3446,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4532,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u93 93),(R Z5534 u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6396,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),Z3727,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z915,Z4856,Z915,Z915⟩,⟨Z1893,(R (R Z5660 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z6676 u104 104),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z362 71),Z3884,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),(R Z5303 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u57 Z2093 57),(R Z5819 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2905,(R (R Z7333 u28 28) u92 92),Z2905,Z2905⟩⟩,⟨⟨Z551,(R Z4383 u93 93),Z551,Z551⟩,⟨(R u30 Z1305 30),(R Z5430 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2294 u100 100),Z6104,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R u126 Z3207 126),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3519,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z790,Z4648,Z790,Z790⟩,⟨(R u1 Z1666 1),(R Z5571 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z6456 u28 28) u92 92),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R Z268 u14 14),Z3762,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z997 84),Z5207,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,(R (R Z5685 u36 36) u100 100),Z1928,Z1928⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6839 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4207 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5327 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5852,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2952 121),(R (R Z7491 u28 28) u92 92),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z587,(R Z4418 u93 93),Z587,Z587⟩,⟨Z1384,(R (R Z5448 u36 36) u100 100),Z1384,Z1384⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨Z3317,(R Z7836 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4771,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1729,(R (R Z5591 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2625,Z6524,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z309 7),Z3806,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1023,(R Z5232 u93 93),Z1023,Z1023⟩,⟨(R Z1974 u104 104),(R (R Z5701 u36 36) u100 100),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2833,(R (R Z6993 u28 28) u92 92),Z2833,Z2833⟩⟩,⟨⟨(R u78 Z472 78),Z4275,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1203 u20 20),Z5351,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2221 107),Z5964,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7595 u28 28) u92 92),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4460,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5494,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2422 u43 43),Z6252,(R Z2422 u43 43),(R Z2422 u43 43)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3670,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R (R Z4822 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1761 u100 100),Z5631,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2651,Z6592,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z330 71),Z3840,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R (R Z5250 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2019 71),Z5746,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2868,Z7171,Z2868,Z2868⟩⟩,⟨⟨Z514,(R (R Z4322 u36 36) u100 100),Z514,Z514⟩,⟨Z1224,Z5407,Z1224,Z1224⟩,⟨Z2242,Z6028,Z2242,Z2242⟩,⟨(R u121 Z3059 121),(R (R Z7737 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4492 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1571,(R Z5515 u93 93),Z1571,Z1571⟩,⟨(R u107 Z2444 107),Z6316,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3471,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z758,Z4552,Z758,Z758⟩,⟨(R u30 Z1608 30),(R Z5541 u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u57 Z2512 57),(R (R Z6410 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u84 Z184 84),Z3735,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z938 u20 20),Z4892,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1898,(R (R Z5665 u36 36) u100 100),Z1898,Z1898⟩,⟨Z2697,Z6696,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4002 u36 36) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1128 u94 94),(R Z5309 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),(R Z5828 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2926 u128 128),(R (R Z7358 u28 28) u92 92),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z559,(R Z4395 u93 93),Z559,Z559⟩,⟨(R (R Z1337 u92 92) u94 94),Z5435,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2313,Z6124,Z2313,Z2313⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7768 u28 28) u92 92),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u78 Z797 78),(R Z4679 u117 117),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u65 Z1692 65),(R Z5576 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2596,Z6472,Z2596,Z2596⟩⟩,⟨⟨(R Z272 u14 14),Z3778,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u84 Z1003 84),Z5216,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5689 u36 36) u100 100) u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2813 126),(R (R Z6846 u28 28) u92 92),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4240 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5334 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2166,(R Z5863 u117 117),Z2166,Z2166⟩,⟨(R u121 Z2956 121),(R (R Z7527 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z595 u92 92),(R (R Z4422 u36 36) u100 100),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1389 u92 92),(R (R Z5452 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3637,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4782,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1735 u36 36),(R (R Z5595 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2632,(R (R Z6544 u28 28) u92 92),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z316 7),Z3823,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1038,Z5236,Z1038,Z1038⟩,⟨(R u7 Z1981 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2838,(R (R Z6999 u28 28) u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z479 78),Z4288,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1207 u20 20),(R (R Z5356 u36 36) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2226 107),Z5980,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3022 57),(R (R Z7643 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4472 u36 36) u100 100),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5499 u117 117),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2427 u43 43),Z6268,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3359⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3690,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z4830,Z897,Z897⟩,⟨(R (R Z1787 u36 36) u43 43),Z5644,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2659,(R Z6612 u104 104),Z2659,Z2659⟩⟩,⟨⟨Z334,Z3860,Z334,Z334⟩,⟨Z1082,(R (R (R Z5254 u36 36) u100 100) u117 117),Z1082,Z1082⟩,⟨(R Z2024 u104 104),Z5750,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2874 u117 117),Z7232,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R Z519 u43 43),Z4340,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1228,Z5416,Z1228,Z1228⟩,⟨Z2261,Z6044,Z2261,Z2261⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z7743 u28 28) u92 92) u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4497 u36 36) u100 100) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1578,(R Z5519 u93 93),Z1578,Z1578⟩,⟨Z2459,Z6340,Z2459,Z2459⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3491,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u14 14),Z4623,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1640,(R Z5550 u93 93),Z1640,Z1640⟩,⟨(R u121 Z2542 121),Z6424,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,Z4903,Z943,Z943⟩,⟨(R Z1918 u117 117),(R (R Z5669 u36 36) u100 100),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u84 Z2705 84),Z6712,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4032,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R (R Z5315 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5833 u117 117),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2939 57),(R (R Z7413 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z573,(R Z4404 u93 93),Z573,Z573⟩,⟨Z1352,(R Z5439 u117 117),Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),Z6144,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3255,(R Z7790 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3568,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z801,Z4707,Z801,Z801⟩,⟨(R u65 Z1700 65),(R Z5580 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2610,Z6488,Z2610,Z2610⟩⟩,⟨⟨(R u78 Z290 78),Z3784,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1012 84),(R (R (R Z5223 u36 36) u93 93) u100 100),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1957,(R (R Z5693 u36 36) u100 100),Z1957,Z1957⟩,⟨(R Z2821 u117 117),(R (R Z6891 u28 28) u92 92),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z450,Z4255,Z450,Z450⟩,⟨(R u71 Z1174 71),(R Z5339 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z5867,Z2185,Z2185⟩,⟨(R u121 Z2960 121),(R (R Z7578 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z599,Z4431,Z599,Z599⟩,⟨Z1393,(R Z5460 u117 117),Z1393,Z1393⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6216 u104 104),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),Z4789,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,Z5605,Z1744,Z1744⟩,⟨Z2640,(R (R Z6560 u28 28) u92 92),Z2640,Z2640⟩⟩,⟨⟨(R u71 Z321 71),Z3828,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z5241,Z1049,Z1049⟩,⟨(R u7 Z1990 7),Z5712,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,(R Z7077 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u78 Z483 78),Z4307,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1213 84),(R (R Z5360 u36 36) u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2233 107),Z5996,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3045 121),Z7658,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4476 u36 36) u100 100),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1555,(R Z5505 u117 117),Z1555,Z1555⟩,⟨(R u107 Z2432 107),Z6284,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z4843 u36 36) u100 100),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u107 Z1802 107),Z5651,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2663,Z6644,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z338 7),Z3864,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1103,Z5270,Z1103,Z1103⟩,⟨Z2050,(R Z5779 u117 117),Z2050,Z2050⟩,⟨Z2878,(R (R Z7250 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z532 107),Z4364,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u57 Z1251 57),(R Z5421 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u107 Z2269 107),Z6060,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3120 u92 92) u128 128),(R (R Z7750 u28 28) u92 92),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4503 u36 36) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1586,(R (R (R Z5524 u36 36) u93 93) u100 100),Z1586,Z1586⟩,⟨(R (R Z2475 u46 46) u64 64),Z6356,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3503,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z784 u14 14),Z4640,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5563 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2560,Z6440,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z950 84),Z5201,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),(R (R Z5681 u36 36) u100 100),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2735,(R Z6759 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u1 Z405 1),(R Z4200 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5844,Z2136,Z2136⟩,⟨(R u57 Z2946 57),(R (R Z7449 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z579,(R Z4411 u93 93),Z579,Z579⟩,⟨(R Z1365 u28 28),(R (R Z5443 u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2336,Z6168,Z2336,Z2336⟩,⟨(R Z3259 u128 128),(R Z7809 u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,(R Z4720 u117 117),Z811,Z811⟩,⟨Z1706,(R Z5586 u93 93),Z1706,Z1706⟩,⟨Z2618,Z6508,Z2618,Z2618⟩⟩,⟨⟨Z296,Z3795,Z296,Z296⟩,⟨(R u84 Z1019 84),(R Z5228 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1969,(R (R Z5697 u36 36) u100 100),Z1969,Z1969⟩,⟨Z2828,Z6980,Z2828,Z2828⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4266 u36 36) u100 100),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1184,Z5344,Z1184,Z1184⟩,⟨(R u107 Z2216 107),(R Z5871 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2964 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4444,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u30 Z1455 30),Z5483,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2401,Z6236,Z2401,Z2401⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3661,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z882,(R (R (R Z4814 u36 36) u93 93) u100 100),Z882,Z882⟩,⟨Z1757,Z5614,Z1757,Z1757⟩,⟨Z2645,Z6576,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z326 71),Z3833,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5245,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5731,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2857,(R (R Z7130 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨Z490,(R Z4315 u93 93),Z490,Z490⟩,⟨(R u84 Z1220 84),Z5375,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2238 107),(R Z6012 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u121 Z3055 121),(R (R Z7695 u28 28) u92 92),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z4487 u36 36) u100 100),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1564,(R Z5510 u93 93),Z1564,Z1564⟩,⟨Z2437,Z6300,Z2437,Z2437⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z907,(R (R Z4847 u36 36) u100 100),Z907,Z907⟩,⟨Z1871,(R (R Z5656 u36 36) u100 100),Z1871,Z1871⟩,⟨Z2667,Z6660,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z342 7),Z3880,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1112,Z5296,Z1112,Z1112⟩,⟨Z2054,(R Z5785 u117 117),Z2054,Z2054⟩,⟨Z2897,(R (R Z7256 u28 28) u92 92),Z2897,Z2897⟩⟩,⟨⟨Z546,(R (R (R Z4374 u36 36) u93 93) u100 100),Z546,Z546⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2275 107),Z6080,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7755 u28 28) u92 92),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4510 u36 36) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1598,(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),Z1598,Z1598⟩,⟨Z2487,Z6376,Z2487,Z2487⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3449,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4533,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1604,(R Z5537 u93 93),Z1604,Z1604⟩,⟨(R (R Z2506 u104 104) u128 128),Z6400,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3729,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z917,Z4857,Z917,Z917⟩,⟨Z1894,(R (R Z5661 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2693,(R Z6680 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z363 71),Z3885,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),Z5304,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u57 Z2100 57),Z5820,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,(R (R Z7353 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨Z553,(R Z4384 u93 93),Z553,Z553⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5431 u36 36) u100 100),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2295,Z6112,Z2295,Z2295⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7764 u28 28) u92 92),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3521,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z791,Z4651,Z791,Z791⟩,⟨(R u1 Z1672 1),(R Z5572 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6460,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z269 u14 14),Z3763,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z999 84),(R Z5208 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,(R (R Z5686 u36 36) u100 100),Z1931,Z1931⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6840 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4208 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5853 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2953 121),(R (R Z7502 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z590,(R Z4419 u93 93),Z590,Z590⟩,⟨Z1385,(R (R Z5449 u36 36) u100 100),Z1385,Z1385⟩,⟨Z2347,Z6188,Z2347,Z2347⟩,⟨Z3318,Z7842,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3632,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R Z4772 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1731,(R (R Z5592 u36 36) u100 100),Z1731,Z1731⟩,⟨Z2626,Z6528,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z311 7),Z3808,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1027,(R Z5233 u93 93),Z1027,Z1027⟩,⟨Z1975,(R (R (R Z5702 u36 36) u100 100) u117 117),Z1975,Z1975⟩,⟨Z2834,(R (R Z6995 u28 28) u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u78 Z473 78),Z4276,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1204 u20 20),(R (R Z5352 u36 36) u100 100),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u107 Z2222 107),Z5968,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3018,(R (R Z7596 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R Z651 u93 93),Z4464,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5495 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2423 u43 43),(R (R Z6256 u28 28) u92 92),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3672,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z4823 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1762 u100 100),(R Z5639 u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2655,Z6596,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z3854,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1078 30),(R (R Z5251 u36 36) u100 100),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2021 71),(R Z5747 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2869,(R (R Z7192 u28 28) u92 92),Z2869,Z2869⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4324 u36 36) u100 100),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1225 84),Z5409,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2254,Z6032,Z2254,Z2254⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z7739 u28 28) u92 92),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4494 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1572,(R Z5516 u93 93),Z1572,Z1572⟩,⟨(R u107 Z2446 107),Z6324,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3472,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z765,Z4563,Z765,Z765⟩,⟨(R u30 Z1609 30),(R Z5544 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2518 57),(R (R Z6412 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z189 u100 100),Z3737,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z940 u20 20),Z4893,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R (R Z5666 u36 36) u100 100),Z1899,Z1899⟩,⟨(R u84 Z2699 84),Z6700,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4004 u36 36) u100 100),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1129,Z5311,Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5829,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z2928 u104 104) u128 128),(R (R Z7360 u28 28) u92 92),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z561,(R Z4396 u93 93),Z561,Z561⟩,⟨(R Z1339 u94 94),Z5436,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6128,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7771 u104 104),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3548,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z798 78),Z4683,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1694 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2602,(R Z6476 u104 104),Z2602,Z2602⟩⟩,⟨⟨(R u78 Z287 78),Z3780,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z1006 84),(R Z5218 u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5690 u36 36) u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2815 126),(R (R Z6847 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4243,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R Z5335 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,(R Z5864 u117 117),Z2173,Z2173⟩,⟨(R u121 Z2957 121),(R (R Z7529 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4423 u36 36) u100 100),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1390 u92 92),(R (R Z5453 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6204,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3641,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R Z4785 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1736 u36 36),(R (R Z5596 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2634,(R (R Z6548 u28 28) u92 92),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z317 7),Z3824,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1044,Z5237,Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R (R Z5706 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2839,Z7036,Z2839,Z2839⟩⟩,⟨⟨Z480,Z4291,Z480,Z480⟩,⟨(R Z1208 u20 20),(R (R Z5357 u36 36) u100 100),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u107 Z2228 107),Z5984,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3029 57),(R (R Z7648 u28 28) u92 92),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4473 u36 36) u100 100),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5500,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2428 107),Z6272,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3372⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3691,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,(R (R Z4838 u36 36) u100 100),Z899,Z899⟩,⟨(R Z1788 u36 36),Z5646,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2660,Z6628,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z335 7),Z3861,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u30 Z1087 30),(R (R Z5255 u36 36) u100 100),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2038,Z5752,Z2038,Z2038⟩,⟨(R Z2875 u117 117),(R (R Z7238 u28 28) u92 92),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z522,Z4344,Z522,Z522⟩,⟨Z1232,(R Z5418 u93 93),Z1232,Z1232⟩,⟨(R (R Z2264 u36 36) u43 43),Z6048,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7746 u28 28) u92 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4498 u36 36) u100 100) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R Z5520 u93 93),Z1579,Z1579⟩,⟨Z2461,Z6344,Z2461,Z2461⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z780 u14 14),Z4624,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5559 u93 93),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u121 Z2547 121),Z6428,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3753,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z945 84),Z5193,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,(R (R Z5670 u36 36) u100 100),Z1919,Z1919⟩,⟨(R u84 Z2707 84),(R (R Z6738 u28 28) u92 92),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4191,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1139 7),Z5316,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5834 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u57 Z2940 57),(R Z7418 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z574,(R (R Z4406 u93 93) u117 117),Z574,Z574⟩,⟨Z1358,Z5440,Z1358,Z1358⟩,⟨(R Z2321 u61 61),Z6148,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3256,Z7793,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3570,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z803,(R Z4709 u117 117),Z803,Z803⟩,⟨(R u65 Z1701 65),(R (R Z5581 u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6492,Z2611,Z2611⟩⟩,⟨⟨(R u78 Z291 78),Z3786,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1015 84),(R Z5224 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1959,(R (R (R Z5694 u36 36) u100 100) u117 117),Z1959,Z1959⟩,⟨Z2825,Z6957,Z2825,Z2825⟩⟩,⟨⟨Z456,(R Z4259 u93 93),Z456,Z456⟩,⟨(R u71 Z1175 71),(R (R Z5340 u36 36) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z5868,Z2186,Z2186⟩,⟨(R u121 Z2961 121),(R (R Z7588 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z615,Z4432,Z615,Z615⟩,⟨(R u30 Z1449 30),Z5463,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u126 Z2391 126),Z6220,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z859,Z4792,Z859,Z859⟩,⟨Z1746,Z5607,Z1746,Z1746⟩,⟨Z2642,(R (R Z6564 u28 28) u92 92),Z2642,Z2642⟩⟩,⟨⟨(R u71 Z322 71),Z3829,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1050,Z5242,Z1050,Z1050⟩,⟨(R u7 Z1992 7),(R Z5713 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2849,(R (R Z7097 u28 28) u92 92),Z2849,Z2849⟩⟩,⟨⟨(R u78 Z484 78),Z4308,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u84 Z1215 84),(R (R Z5361 u36 36) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2234 107),Z6000,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 Z3046 121),Z7661,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4484 u36 36) u100 100),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1557,Z5507,Z1557,Z1557⟩,⟨(R u107 Z2433 107),Z6288,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3378⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z4844 u36 36) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u107 Z1805 107),Z5652,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2664,Z6648,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z339 7),Z3866,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨(R Z2051 u36 36),Z5780,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2884,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u107 Z535 107),Z4367,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1265 121),(R Z5423 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2271 107),(R (R Z6064 u28 28) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3121 u92 92),(R (R Z7752 u28 28) u92 92),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4504 u36 36) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1588,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1588,Z1588⟩,⟨(R (R Z2477 u46 46) u64 64),Z6360,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3505,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u78 Z785 78),Z4643,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5565 u93 93),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2570,Z6444,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z952 84),Z5202,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u117 117),(R (R Z5682 u36 36) u100 100),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2738,(R (R Z6783 u28 28) u92 92),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z415 65),Z4204,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),Z5322,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z5846,Z2145,Z2145⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7451 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z581,(R Z4412 u93 93),Z581,Z581⟩,⟨Z1378,(R (R Z5444 u36 36) u100 100),Z1378,Z1378⟩,⟨Z2342,Z6172,Z2342,Z2342⟩,⟨(R Z3260 u128 128),(R Z7810 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z4727,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5587 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2619,Z6512,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z304 7),Z3801,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5229 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R Z1971 u104 104),(R (R (R Z5698 u36 36) u100 100) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2829,(R Z6987 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4267 u36 36) u100 100),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1191,Z5346,Z1191,Z1191⟩,⟨(R u107 Z2217 107),Z5872,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4447,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1461,(R Z5484 u117 117),Z1461,Z1461⟩,⟨Z2404,Z6240,Z2404,Z2404⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3663,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z4815 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1758,Z5616,Z1758,Z1758⟩,⟨Z2646,Z6580,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z327 71),Z3835,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5246,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5733,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2858,(R (R (R Z7132 u28 28) u92 92) u104 104),Z2858,Z2858⟩⟩,⟨⟨Z493,(R Z4316 u93 93),Z493,Z493⟩,⟨(R u84 Z1221 84),Z5379,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2239 107),Z6016,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R (R Z7696 u28 28) u92 92),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z4488 u36 36) u100 100),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1566,(R Z5511 u93 93),Z1566,Z1566⟩,⟨(R u107 Z2438 107),Z6304,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3385⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3713,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z908,(R (R Z4848 u36 36) u100 100),Z908,Z908⟩,⟨Z1879,(R (R Z5657 u36 36) u100 100),Z1879,Z1879⟩,⟨Z2668,Z6664,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z343 7),Z3881,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R Z2055 u36 36),Z5787,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7270,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z547,(R (R (R Z4376 u36 36) u93 93) u100 100),Z547,Z547⟩,⟨(R u121 Z1277 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2278 107),(R Z6084 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3197 126),(R (R Z7757 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4511 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1600 u93 93),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6380,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3469,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4544,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u93 93),(R (R Z5538 u93 93) u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2507,Z6404,Z2507,Z2507⟩⟩,⟨⟨(R u84 Z179 84),Z3732,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z932,Z4867,Z932,Z932⟩,⟨Z1895,(R (R Z5662 u36 36) u100 100),Z1895,Z1895⟩,⟨Z2694,(R Z6684 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3927 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1126 u94 94),Z5306,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2102 57),Z5822,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2911,(R (R Z7356 u28 28) u92 92),Z2911,Z2911⟩⟩,⟨⟨Z555,(R Z4391 u93 93),Z555,Z555⟩,⟨Z1322,Z5432,Z1322,Z1322⟩,⟨Z2308,Z6116,Z2308,Z2308⟩,⟨Z3211,(R (R Z7765 u28 28) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3545,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z795 78),Z4667,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R u1 Z1674 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6464,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3775,Z270,Z270⟩,⟨(R u84 Z1000 84),Z5209,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1937,(R (R Z5687 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u126 Z2809 126),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),(R Z5329 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5857 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2954 121),Z7510,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z593 u92 92),(R Z4420 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1386,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1386,Z1386⟩,⟨(R u126 Z2377 126),Z6192,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3319,(R Z7848 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3633,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),Z4774,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1732,(R (R Z5593 u36 36) u100 100),Z1732,Z1732⟩,⟨Z2630,Z6532,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z314 7),Z3818,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1030,(R Z5234 u93 93),Z1030,Z1030⟩,⟨(R Z1976 u104 104),(R (R (R Z5703 u36 36) u100 100) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2836,(R (R (R Z6996 u28 28) u92 92) u104 104),Z2836,Z2836⟩⟩,⟨⟨Z476,Z4283,Z476,Z476⟩,⟨(R Z1205 u20 20),(R (R Z5353 u36 36) u100 100),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2223 107),Z5972,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3019 57),(R (R Z7633 u28 28) u92 92),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4467,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5496,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2425,Z6260,Z2425,Z2425⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R Z4824 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1764 u100 100),Z5642,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2656,Z6600,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z3858,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R (R Z5252 u36 36) u100 100),Z1079,Z1079⟩,⟨(R u71 Z2022 71),(R Z5748 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2872 u117 117),(R Z7197 u104 104),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R Z517 u43 43),Z4328,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u84 Z1226 84),Z5410,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2255,Z6036,Z2255,Z2255⟩,⟨Z3071,(R (R Z7740 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4495 u36 36) u100 100),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1574,(R (R Z5517 u93 93) u117 117),Z1574,Z1574⟩,⟨Z2451,Z6328,Z2451,Z2451⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3475,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z768,Z4568,Z768,Z768⟩,⟨Z1614,(R (R Z5547 u93 93) u117 117),Z1614,Z1614⟩,⟨(R u121 Z2535 121),Z6416,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z194,Z3738,Z194,Z194⟩,⟨(R Z941 u20 20),Z4897,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1902,(R (R Z5667 u36 36) u100 100),Z1902,Z1902⟩,⟨(R u84 Z2701 84),Z6704,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z387,Z4023,Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z5313 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5831,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2929 u104 104) u128 128),Z7375,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨Z564,(R Z4399 u93 93),Z564,Z564⟩,⟨(R (R Z1340 u92 92) u94 94),Z5437,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6132 u28 28) u92 92),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7774,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z799 78),Z4691,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1695 65),(R Z5578 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2607,Z6480,Z2607,Z2607⟩⟩,⟨⟨(R u78 Z288 78),Z3782,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z1008 84),Z5221,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5691 u36 36) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2816 126),Z6882,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,Z4248,Z436,Z436⟩,⟨(R u71 Z1171 71),(R (R Z5336 u93 93) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z5865 u117 117),Z2177,Z2177⟩,⟨(R u121 Z2958 121),(R (R Z7568 u28 28) u92 92),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4424 u36 36) u100 100),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1391 u92 92),Z5456,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2386 126),Z6208,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),Z4786,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1738 u36 36),(R (R Z5597 u36 36) u100 100),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2635,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z318 71),Z3826,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1046,Z5239,Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R (R Z5707 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2842,(R (R Z7043 u28 28) u92 92),Z2842,Z2842⟩⟩,⟨⟨Z481,(R Z4300 u117 117),Z481,Z481⟩,⟨(R u84 Z1209 84),(R (R Z5358 u36 36) u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u107 Z2230 107),Z5988,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3031 57),(R (R Z7650 u28 28) u92 92),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4474 u36 36) u100 100),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨Z2429,(R Z6276 u104 104),Z2429,Z2429⟩,Z3373⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3692,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4839 u36 36) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z5647 u117 117),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2661,Z6632,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z336 7),Z3862,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R (R Z5256 u36 36) u100 100),Z1088,Z1088⟩,⟨Z2044,Z5773,Z2044,Z2044⟩,⟨Z2876,(R (R Z7248 u28 28) u92 92),Z2876,Z2876⟩⟩,⟨⟨Z525,Z4347,Z525,Z525⟩,⟨(R u57 Z1239 57),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6052,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7747 u28 28) u92 92),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1584,(R (R (R Z5521 u36 36) u93 93) u100 100),Z1584,Z1584⟩,⟨Z2463,Z6348,Z2463,Z2463⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3500,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z782 u14 14),(R Z4633 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5561 u93 93),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u121 Z2548 121),(R Z6432 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z947 84),(R (R Z5196 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u117 117),(R (R Z5671 u36 36) u100 100),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u84 Z2710 84),(R Z6743 u104 104),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z402 1),Z4192,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1141 7),Z5319,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5836,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2941 57),(R (R Z7444 u28 28) u92 92),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z576,(R (R Z4407 u93 93) u117 117),Z576,Z576⟩,⟨(R Z1363 u28 28),Z5441,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2332,(R Z6152 u104 104),Z2332,Z2332⟩,⟨Z3257,Z7796,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z804,(R Z4716 u117 117),Z804,Z804⟩,⟨(R u65 Z1703 65),(R (R Z5583 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2612,(R (R Z6496 u28 28) u92 92),Z2612,Z2612⟩⟩,⟨⟨Z292,Z3787,Z292,Z292⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5225 u93 93),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1960,(R (R Z5695 u36 36) u100 100),Z1960,Z1960⟩,⟨Z2826,(R (R Z6961 u28 28) u92 92),Z2826,Z2826⟩⟩,⟨⟨(R Z461 u14 14),(R Z4260 u93 93),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1177,Z5341,Z1177,Z1177⟩,⟨Z2187,(R Z5869 u117 117),Z2187,Z2187⟩,⟨(R u121 Z2962 121),(R (R Z7589 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z618,Z4439,Z618,Z618⟩,⟨(R u30 Z1450 30),(R Z5469 u117 117),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6224,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3649,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z864,(R (R Z4801 u36 36) u100 100),Z864,Z864⟩,⟨Z1755,Z5612,Z1755,Z1755⟩,⟨Z2643,(R (R Z6568 u28 28) u92 92),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1070 u93 93),(R Z5243 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1993 7),Z5715,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,(R (R Z7118 u28 28) u92 92),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z485 78),Z4311,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1217,(R (R Z5362 u36 36) u100 100),Z1217,Z1217⟩,⟨(R u107 Z2236 107),Z6004,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7674,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4485 u36 36) u100 100),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1558,Z5508,Z1558,Z1558⟩,⟨(R u107 Z2434 107),Z6292,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3380⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z905 84),(R (R (R Z4845 u36 36) u100 100) u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u107 Z1808 107),(R (R Z5653 u36 36) u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,Z6652,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z340 7),Z3868,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1106,(R Z5288 u117 117),Z1106,Z1106⟩,⟨(R Z2052 u36 36),Z5782,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2885,(R (R Z7253 u28 28) u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z538 107),(R Z4371 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 Z1270 121),(R Z5424 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2272 107),Z6068,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R Z7753 u28 28) u92 92),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4506 u36 36) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1589,(R (R (R Z5526 u36 36) u93 93) u100 100),Z1589,Z1589⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6364 u28 28) u92 92),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3506,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u78 Z787 78),Z4644,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1659,(R (R Z5568 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2576,Z6448,Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,Z5203,Z961,Z961⟩,⟨Z1924,(R (R (R Z5683 u36 36) u100 100) u117 117),Z1924,Z1924⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6788 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4205 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5323 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,(R Z5847 u117 117),Z2151,Z2151⟩,⟨(R u121 Z2949 121),(R (R Z7452 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z583,(R Z4415 u93 93),Z583,Z583⟩,⟨Z1379,(R (R Z5446 u36 36) u100 100),Z1379,Z1379⟩,⟨Z2344,Z6176,Z2344,Z2344⟩,⟨(R Z3261 u128 128),Z7817,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R u1 Z817 1),Z4768,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R (R Z5588 u36 36) u100 100),Z1718,Z1718⟩,⟨Z2620,(R Z6516 u104 104),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),Z3803,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5230 u93 93),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R Z1972 u104 104),(R (R Z5699 u36 36) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2830,Z6990,Z2830,Z2830⟩⟩,⟨⟨Z469,(R (R Z4268 u36 36) u100 100),Z469,Z469⟩,⟨Z1197,Z5347,Z1197,Z1197⟩,⟨(R u107 Z2219 107),Z5956,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7593 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z625,Z4448,Z625,Z625⟩,⟨Z1464,Z5487,Z1464,Z1464⟩,⟨Z2409,Z6244,Z2409,Z2409⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3665,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R Z4818 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1759 u100 100),Z5625,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2647,(R Z6584 u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z328 71),Z3837,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5247 u36 36) u100 100),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2016 71),Z5736,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2859,(R (R Z7133 u28 28) u92 92),Z2859,Z2859⟩⟩,⟨⟨Z496,Z4317,Z496,Z496⟩,⟨Z1222,Z5394,Z1222,Z1222⟩,⟨(R u107 Z2240 107),Z6020,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u121 Z3057 121),Z7720,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z705,(R (R Z4490 u36 36) u100 100),Z705,Z705⟩,⟨Z1568,(R Z5513 u93 93),Z1568,Z1568⟩,⟨(R u107 Z2439 107),Z6308,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3386⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3715,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z909,Z4849,Z909,Z909⟩,⟨Z1885,(R (R Z5658 u36 36) u100 100),Z1885,Z1885⟩,⟨Z2671,Z6668,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z3882,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1118,(R Z5299 u117 117),Z1118,Z1118⟩,⟨Z2083,Z5788,Z2083,Z2083⟩,⟨(R (R Z2900 u54 54) u64 64),Z7291,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z548,(R Z4379 u93 93),Z548,Z548⟩,⟨(R Z1282 u93 93),(R Z5428 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2280,Z6092,Z2280,Z2280⟩,⟨(R u126 Z3198 126),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4524,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u93 93),(R (R (R Z5530 u36 36) u93 93) u100 100),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2503 u128 128),(R Z6384 u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43783 ok43783)
