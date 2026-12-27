import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s27284 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100064618643510) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 8634058105779951190060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 126450683084886) (lf 129206375243971) (lf 129206375243971)) (node (lf 3219847) (lf 738675005042491418) (lf 3219847) (lf 3219847))) (node (node (lf 1269899) (lf 131950455947336) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 98962758172724) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 6272631650169745866760) (lf 62127843418185) (lf 62127843418185)) (node (lf 3457325) (lf 891802890870915108) (lf 3457325) (lf 3457325))) (node (node (lf 10182981059645553156100) (lf 126450683117579) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 34638441930791) (lf 102260219117626) (lf 34638441930791) (lf 34638441930791)) (node (lf 14967070879) (lf 5682272791614206427148) (lf 14967070879) (lf 14967070879)) (node (lf 3440987) (lf 909834881834975288) (lf 3440987) (lf 3440987))) (node (node (lf 2214846491) (lf 981870486714220572) (lf 2214846491) (lf 2214846491)) (node (lf 12953567392) (lf 1035940071326974024) (lf 12953567392) (lf 12953567392)) (node (lf 1957999) (lf 7674539170375017906196) (lf 1957999) (lf 1957999)) (lf 819749699509993516))) (node (node (node (lf 1335431) (lf 981886982677020730) (lf 1335431) (lf 1335431)) (node (lf 32438747504683) (lf 8633895980591412068404) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 5534653800828964536328) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3195149) (lf 8781415875692177211418) (lf 3195149) (lf 3195149))) (node (node (lf 774704907278172292) (lf 1080976069815566412) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1450033) (lf 8043645207327418089526) (lf 1450033) (lf 1450033)) (node (lf 6107603027) (lf 8781397851398063046664) (lf 6107603027) (lf 6107603027)) (node (lf 3506491) (lf 7453250308979743342630) (lf 3506491) (lf 3506491))) (node (node (lf 819742003734659206) (lf 8633850931400998748188) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 1080966172667281466) (lf 3825655861) (lf 3825655861)) (node (lf 15772442787) (lf 720652909951582220) (lf 15772442787) (lf 15772442787)) (lf 3408231)) (node (node (lf 14966579355) (lf 1080949679992864796) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 119853479051336) (lf 15235375299) (lf 15235375299)) (node (lf 16040943847) (lf 909808493555810324) (lf 16040943847) (lf 16040943847)) (lf 1035922481624170540))) (node (node (node (lf 2483200005) (lf 981890277923356683) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695816810634) (lf 8633941016587685855284) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 8117504253868195217548) (lf 7231790284410349322248) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3211543) (lf 7674593220167616217120) (lf 3211543) (lf 3211543))) (node (node (lf 1433735) (lf 131948912214027) (lf 1433735) (lf 1433735)) (node (lf 131954281685164) (lf 918834385984782390) (lf 131954281685164) (lf 131954281685164)) (node (lf 1794139) (lf 936823494652919816) (lf 1794139) (lf 1794139)) (node (lf 3342663) (lf 7453340380972290916390) (lf 3342663) (lf 3342663))) (node (node (lf 85232590957989897477251082) (lf 8633895967397272535068) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 102816283967642) (lf 8486421113790339317824) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504007335) (lf 7674593209172499939340) (lf 15504007335) (lf 15504007335)) (lf 3391859)) (node (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 112163408068740) (lf 1080976068271833164) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175177937) (lf 738672806019235862) (lf 16175177937) (lf 16175177937)) (lf 918833289358835764))) (node (node (node (lf 581639) (lf 9060384840) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 98962489638964) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 6051225685288554807304) (lf 14027448523) (lf 14027448523)) (node (lf 3244321) (lf 747687701855387684) (lf 3244321) (lf 3244321))) (node (node (lf 1543675923) (lf 119856096378970) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 981884781036519478) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 8781587002582412951560) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244369) (lf 999892582073303082) (lf 3244369) (lf 3244369))) (node (node (lf 1279039888305635340) (lf 8633941003393546321948) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911309471) (lf 8486484164185122619456) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407411962059) (lf 7674728317161321299980) (lf 131407411962059) (lf 131407411962059)) (lf 810733698323546123)) (node (node (lf 6778429477) (lf 8855301941074556616748) (lf 6778429477) (lf 6778429477)) (node (lf 126457663250566) (lf 1080983764853276756) (lf 126457663250566) (lf 126457663250566)) (node (lf 7986798647) (lf 7674701301061115166742) (lf 7986798647) (lf 7986798647)) (lf 1053941278180196404)))) (node (node (node (node (lf 155655) (lf 1080963975187660854) (lf 155655) (lf 155655)) (node (lf 3825524773) (lf 1080958476085887020) (lf 3825524773) (lf 3825524773)) (node (lf 8634004080183119200394) (lf 1080990361923141718) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3285391) (lf 747682204297248794) (lf 3285391) (lf 3285391))) (node (node (lf 42334217707533) (lf 112159514869836) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449468967) (lf 1035926877187637300) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 7305649318299359805448) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3309873) (lf 1071946878650089508) (lf 3309873) (lf 3309873))) (node (node (lf 12147990677) (lf 131950724382820) (lf 12147990677) (lf 12147990677)) (node (lf 93694038668630720082395158) (lf 1035930175722291258) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510338081) (lf 7231799293808627335180) (lf 6510338081) (lf 6510338081)) (node (lf 3162463) (lf 909835981346619448) (lf 3162463) (lf 3162463))) (node (node (lf 2080595991) (lf 85768350122012) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 119852807913544) (lf 1597507) (lf 1597507)) (node (lf 13503521126143666995278) (lf 7453205263087864905748) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 94567060275244))) (node (node (node (lf 1597579) (lf 1035930175722176523) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 837768492509249588) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 6124949611188743929864) (lf 114912724082829) (lf 114912724082829)) (node (lf 3326221) (lf 909811792090693658) (lf 3326221) (lf 3326221))) (node (node (lf 7527046286980775231620) (lf 5772050443) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583703085) (lf 8633941017687197483062) (lf 7583703085) (lf 7583703085)) (node (lf 119860928987282) (lf 7453250292487068925960) (lf 119860928987282) (lf 119860928987282)) (node (lf 3244351) (lf 7231916401692590342182) (lf 3244351) (lf 3244351))) (node (node (lf 10805764233) (lf 810733700471226396) (lf 10805764233) (lf 10805764233)) (node (lf 34638576050203) (lf 105558888218688) (lf 34638576050203) (lf 34638576050203)) (node (lf 1603336999258325028) (lf 7674566187574735667212) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3441003)) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 46734412128323) (lf 126450683084872) (lf 46734412128323) (lf 46734412128323)) (node (lf 16040911055) (lf 7674728321559367811092) (lf 16040911055) (lf 16040911055)) (lf 1080958477897957420))) (node (node (node (lf 11074084997) (lf 105562176782400) (lf 11074084997) (lf 11074084997)) (node (lf 26941055131685) (lf 981883680853655604) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898083468) (lf 5682272789415183171592) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3326231) (lf 7305703374689027883040) (lf 3326231) (lf 3326231))) (node (node (lf 1695919) (lf 9060483158) (lf 1695919) (lf 1695919)) (node (lf 3557187619) (lf 981884780365381686) (lf 3557187619) (lf 3557187619)) (node (lf 1558297154224209946) (lf 7674701293364533772296) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195211) (lf 7674728331454972461094) (lf 3195211) (lf 3195211))) (node (node (lf 120409073885339) (lf 837755298369716252) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 105559559405632) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143526567) (lf 7453250294686092181516) (lf 131407143526567) (lf 131407143526567)) (lf 3539315)) (node (node (lf 11476967587) (lf 819749696624312364) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 981896875395989580) (lf 47834058006599) (lf 47834058006599)) (node (lf 974947) (lf 747680005273993238) (lf 974947) (lf 974947)) (lf 98961818288139))) (node (node (node (lf 1630343) (lf 119852807815179) (lf 1630343) (lf 1630343)) (node (lf 130304007577741) (lf 1080962874132299828) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 7453178234893030866952) (lf 13893198023) (lf 13893198023)) (node (lf 3227943) (lf 8781397866791225835556) (lf 3227943) (lf 3227943))) (node (node (lf 12013707411) (lf 9060515936) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 1035927976699265078) (lf 31339638464533) (lf 31339638464533)) (node (lf 999919527894007962) (lf 6051198665889813790732) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375445) (lf 882802288551723056) (lf 3375445) (lf 3375445))) (node (node (lf 86322065875085) (lf 981870486714122268) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819292335) (lf 1035933474257371200) (lf 12819292335) (lf 12819292335)) (node (lf 1071986469458690250) (lf 5903633724897170210836) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 85770967253020)) (node (node (lf 810742502000967812) (lf 1053936877918814252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453641) (lf 131948912312404) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040845503) (lf 7674737329858134196246) (lf 16040845503) (lf 16040845503)) (lf 864791193073483830)))) (node (node (node (node (lf 548883) (lf 102259413696523) (lf 548883) (lf 548883)) (node (lf 3825524745) (lf 819754093060210740) (lf 3825524745) (lf 3825524745)) (node (lf 1679437) (lf 1080983764853358682) (lf 1679437) (lf 1679437)) (node (lf 3547567) (lf 6494019610548032061466) (lf 3547567) (lf 3547567))) (node (node (lf 81000833945388945089052676) (lf 112159246549068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 8855491096656953032756) (lf 12819243183) (lf 12819243183)) (node (lf 132505178595533) (lf 6272640657369000624136) (lf 132505178595533) (lf 132505178595533)) (node (lf 3473717) (lf 7674728330355460833316) (lf 3473717) (lf 3473717))) (node (node (lf 47832447049751) (lf 1080992560946429963) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642841239) (lf 8855355991966666555450) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181475939) (lf 6125012663782550487052) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 936859778536783928) (lf 3514795) (lf 3514795))) (node (node (lf 6375596055) (lf 1080949679992782876) (lf 6375596055) (lf 6375596055)) (node (lf 13356277955) (lf 128649974677576) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090855) (lf 7453223277486374420500) (lf 132507192090855) (lf 132507192090855)) (lf 94567060373548))) (node (node (node (lf 7158066364012550996100) (lf 105562176553024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 864790089333997620) (lf 96218878664867) (lf 96218878664867)) (node (lf 121510062301381) (lf 7305541231908302716936) (lf 121510062301381) (lf 121510062301381)) (node (lf 3260687) (lf 7674728324857902694426) (lf 3260687) (lf 3260687))) (node (node (lf 647185) (lf 9060483156) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 100061330079798) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531270608053633044) (lf 7305703361494888349704) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3350935) (lf 8191147093527231856678) (lf 3350935) (lf 3350935))) (node (node (lf 1319061) (lf 8633886960198017777692) (lf 1319061) (lf 1319061)) (node (lf 1414162721943142426) (lf 1035933474257174592) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61029808365639) (lf 738667308461096972) (lf 61029808365639) (lf 61029808365639)) (lf 3244399)) (node (node (lf 10625756950164884652048) (lf 7527082324569524437036) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042054213) (lf 128649974808648) (lf 55531042054213) (lf 55531042054213)) (node (lf 7584211025) (lf 5903651740395191353366) (lf 7584211025) (lf 7584211025)) (lf 837768490630152203))) (node (node (node (lf 13221601413) (lf 1035933474257109003) (lf 13221601413) (lf 13221601413)) (node (lf 11068262641749675245580) (lf 1053941275965325364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 675614714654539784) (lf 6376005711) (lf 6376005711)) (node (lf 3277083) (lf 936836688792453152) (lf 3277083) (lf 3277083))) (node (node (lf 3288473613) (lf 126452897726550) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 1053942375477051446) (lf 12282405043) (lf 12282405043)) (node (lf 122610379350171) (lf 8191237149027105013768) (lf 122610379350171) (lf 122610379350171)) (node (lf 3342667) (lf 8191264187117543702566) (lf 3342667) (lf 3342667))) (node (node (lf 8043618171440365453450) (lf 864776895194464284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405487) (lf 1080969471202066496) (lf 106115691405487) (lf 106115691405487)) (node (lf 1925227) (lf 7674638245168773726220) (lf 1925227) (lf 1925227)) (lf 3219847)) (node (node (lf 12013854883) (lf 864785691287486508) (lf 12013854883) (lf 12013854883)) (node (lf 98530627489893313900199942) (lf 1053954470105055308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811059) (lf 7674611229068567592982) (lf 811059) (lf 811059)) (lf 98962489376779))) (node (node (node (lf 9740205138888510980100) (lf 6443040779) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062946280693907596) (lf 1035926877187522612) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 6493974564656153624584) (lf 16040714439) (lf 16040714439)) (node (lf 3522857) (lf 7453250307880231714852) (lf 3522857) (lf 3522857))) (node (node (lf 14161207443) (lf 126450683084811) (lf 14161207443) (lf 14161207443)) (node (lf 1387139475112755220) (lf 7527136375461634375738) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 121510666272924) (lf 666609714423037964) (lf 121510666272924) (lf 121510666272924)) (node (lf 3490133) (lf 999895880608186416) (lf 3490133) (lf 3490133))) (node (node (lf 121506840682637) (lf 1053928081825792028) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356228129) (lf 1053947873035321408) (lf 35738356228129) (lf 35738356228129)) (node (lf 1071985919098699946) (lf 675621311724306452) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 85771235803164)) (node (node (lf 810742502000967812) (lf 8486421102795223040044) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1477224663142154248) (lf 1053968763756265556) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15973728446) (lf 6272613645666841002010) (lf 15973728446) (lf 15973728446)) (lf 918834388602028086)))) (node (node (node (node (lf 1204357) (lf 102263910203450) (lf 1204357) (lf 1204357)) (node (lf 3825606665) (lf 8043600170231632674868) (lf 3825606665) (lf 3825606665)) (node (lf 44535388872717) (lf 131948912345184) (lf 44535388872717) (lf 44535388872717)) (node (lf 3227913) (lf 7305676349792728727578) (lf 3227913) (lf 3227913))) (node (node (lf 95118293049477) (lf 1035940071326973963) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 864791188845625398) (lf 16040452267) (lf 16040452267)) (node (lf 16107839694) (lf 7305658325498614562824) (lf 16107839694) (lf 16107839694)) (node (lf 3522871) (lf 8191264186018032074788) (lf 3522871) (lf 3522871))) (node (node (lf 84023517546408279781031942) (lf 774704902646890524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 104465887019158) (lf 102261024538682) (lf 104465887019158) (lf 104465887019158)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (node (lf 3457381) (lf 7674737355146901635140) (lf 3457381) (lf 3457381))) (node (node (lf 12819112095) (lf 8634058096983858167836) (lf 12819112095) (lf 12819112095)) (node (lf 13624729795) (lf 6711590984) (lf 13624729795) (lf 13624729795)) (node (lf 16175194343) (lf 792714902036152340) (lf 16175194343) (lf 16175194343)) (lf 94564442800139))) (node (node (node (lf 4630585349) (lf 105562445086784) (lf 4630585349) (lf 4630585349)) (node (lf 129205167038635) (lf 8043645206227906461748) (lf 129205167038635) (lf 129205167038635)) (node (lf 130306155323533) (lf 5903624711100845686792) (lf 130306155323533) (lf 130306155323533)) (node (lf 3195157) (lf 738678303577374752) (lf 3195157) (lf 3195157))) (node (node (lf 1302667) (lf 126452897726548) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 1035927976699035702) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426780905495) (lf 8781442887394336833544) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211591) (lf 909818389160460326) (lf 3211591) (lf 3211591))) (node (node (lf 1269787) (lf 819740899860201500) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 918839882871832640) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400238163494748198) (lf 6494001588452941152268) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408241)) (node (node (lf 12953329823) (lf 810742497637990444) (lf 12953329823) (lf 12953329823)) (node (lf 13691822274) (lf 1080992560946430024) (lf 13691822274) (lf 13691822274)) (node (lf 16175194349) (lf 7231844335302459260950) (lf 16175194349) (lf 16175194349)) (lf 98965106786356))) (node (node (node (lf 1105927) (lf 1080969472745799744) (lf 1105927) (lf 1105927)) (node (lf 1351106279510409228) (lf 8486421107193269551156) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 7453160220494521352200) (lf 7449731147) (lf 7449731147)) (node (lf 3490077) (lf 7674728328156437577760) (lf 3490077) (lf 3490077))) (node (node (lf 5435957257) (lf 131950724382806) (lf 5435957257) (lf 5435957257)) (node (lf 12550856883) (lf 100062269718582) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066955) (lf 8781541966586139164680) (lf 122610245066955) (lf 122610245066955)) (node (lf 3490125) (lf 7305703380186586021930) (lf 3490125) (lf 3490125))) (node (node (lf 18143888236557) (lf 8043645193033766928412) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575607) (lf 1035933474257289280) (lf 12953575607) (lf 12953575607)) (node (lf 1630361895557480490) (lf 936825693676175372) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 9060286475)) (node (node (lf 8338730055520019054755) (lf 864785692898099244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 126450683002964) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859763) (lf 882787994900561942) (lf 1859763) (lf 1859763)) (lf 1035926879402246196))) (node (node (node (lf 221195) (lf 126452897726536) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 981883681524891700) (lf 3288719403) (lf 3288719403)) (node (lf 44535523156041) (lf 7453205256490795139080) (lf 44535523156041) (lf 44535523156041)) (node (lf 3260715) (lf 7305703376888051138596) (lf 3260715) (lf 3260715))) (node (node (lf 46732801187861) (lf 128652189450336) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517749035156) (lf 864793389479493690) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332690001999) (lf 7453151215494289850380) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424599) (lf 7674737344151785357360) (lf 3424599) (lf 3424599))) (node (node (lf 990879889489084556) (lf 918820092602056732) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362543137) (lf 112155823800392) (lf 4362543137) (lf 4362543137)) (node (lf 16175177933) (lf 693635710233821204) (lf 16175177933) (lf 16175177933)) (lf 1053928084040663068)) (node (node (lf 6912663591) (lf 1053936877918912556) (lf 6912663591) (lf 6912663591)) (node (lf 99740291179273090748661770) (lf 119853479051350) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 211113749512256) (lf 7453205266386399789082) (lf 211113749512256) (lf 211113749512256)) (lf 981884780365135883))))) (node (node (node (node (node (lf 155653) (lf 100064887078966) (lf 155653) (lf 155653)) (node (lf 1035927981061849222) (lf 94564711661612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 131948912312406) (lf 129207314784459) (lf 129207314784459)) (node (lf 3227907) (lf 7453223280784909303834) (lf 3227907) (lf 3227907))) (node (node (lf 1400971) (lf 131948912115723) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1035926877187604532) (lf 4228243499) (lf 4228243499)) (node (lf 44535388905489) (lf 6493992579054663139336) (lf 44535388905489) (lf 44535388905489)) (node (lf 3506477) (lf 909817289648832548) (lf 3506477) (lf 3506477))) (node (node (lf 10537312403) (lf 128649974808587) (lf 10537312403) (lf 10537312403)) (node (lf 34638441930775) (lf 981886979388538938) (lf 34638441930775) (lf 34638441930775)) (node (lf 122610177917086) (lf 5903633720499123699724) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473755) (lf 936856480001851448) (lf 3473755) (lf 3473755))) (node (node (lf 2214846487) (lf 85768350105628) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 1053954470104891464) (lf 106115624206496) (lf 106115624206496)) (node (lf 62129856929895) (lf 720657307998093332) (lf 62129856929895) (lf 62129856929895)) (lf 837764092583575563))) (node (node (node (lf 1597575) (lf 102263910301754) (lf 1597575) (lf 1597575)) (node (lf 58827026571307) (lf 8855256909476329340980) (lf 58827026571307) (lf 58827026571307)) (node (lf 114912724082885) (lf 5682227753418909384712) (lf 114912724082885) (lf 114912724082885)) (node (lf 3244301) (lf 7453277323980437848090) (lf 3244301) (lf 3244301))) (node (node (lf 918820095354028164) (lf 1080976068271767563) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477615) (lf 864791190456238134) (lf 4362477615) (lf 4362477615)) (node (lf 6107619411) (lf 6494019600652427411464) (lf 6107619411) (lf 6107619411)) (node (lf 3522875) (lf 7674611237864660615206) (lf 3522875) (lf 3522875))) (node (node (lf 10805764245) (lf 8855211860285916020764) (lf 10805764245) (lf 10805764245)) (node (lf 4362543159) (lf 8855473085556978401338) (lf 4362543159) (lf 4362543159)) (node (lf 1053968771877191842) (lf 7231844329804901122060) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3457383)) (node (node (lf 12819095703) (lf 1053928081826021404) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1035947767908483144) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411994831) (lf 936830091722686484) (lf 131407411994831) (lf 131407411994831)) (lf 1053936877918584843))) (node (node (node (lf 4630683653) (lf 981890281211904064) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 8855301945472603127860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707800064226900869260) (lf 7305577260705321746440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3227927) (lf 7453250305681208459296) (lf 3227927) (lf 3227927))) (node (node (lf 1695879) (lf 131950724382804) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 918834386253217846) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 999873890375630856) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457353) (lf 7674701309857208188966) (lf 3457353) (lf 3457353))) (node (node (lf 85232590957989897410068490) (lf 8855256896282189807644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8633995066380284166208) (lf 1564735) (lf 1564735)) (node (lf 16040911047) (lf 8191102043237306908684) (lf 16040911047) (lf 16040911047)) (lf 3424627)) (node (node (lf 2885984291) (lf 819749695013699628) (lf 2885984291) (lf 2885984291)) (node (lf 13691822212) (lf 981896874993303628) (lf 13691822212) (lf 13691822212)) (node (lf 16175177905) (lf 7231862349700968775702) (lf 16175177905) (lf 16175177905)) (lf 98965106884660))) (node (node (node (lf 1122439) (lf 9328820296) (lf 1122439) (lf 1122439)) (node (lf 130303739125901) (lf 98962758074420) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 6125012661583527231496) (lf 14027448519) (lf 14027448519)) (node (lf 3277089) (lf 7305658340891777351716) (lf 3277089) (lf 3277089))) (node (node (lf 1812111379) (lf 1035947767908483083) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 100062269800502) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999920078253867162) (lf 5534689831825006821388) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260753) (lf 7674728333653995716650) (lf 3260753) (lf 3260753))) (node (node (lf 1279038238836817932) (lf 8855301932278463594524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325111) (lf 8634058116775067467840) (lf 12819325111) (lf 12819325111)) (node (lf 131407411962027) (lf 7453376395475658784780) (lf 131407411962027) (lf 131407411962027)) (lf 819740903416971292)) (node (node (lf 55528894341157) (lf 918828887084433452) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 6711672916) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986667575) (lf 7305793441184017317910) (lf 7986667575) (lf 7986667575)) (lf 1080962875676033076)))) (node (node (node (node (lf 155659) (lf 1080963975456096310) (lf 155659) (lf 155659)) (node (lf 2617548809) (lf 1035922479141126188) (lf 2617548809) (lf 2617548809)) (node (lf 8634058124478226456714) (lf 119853479100506) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3318163) (lf 7453232287984164061210) (lf 3318163) (lf 3318163))) (node (node (lf 42334217674757) (lf 981896878281670732) (lf 42334217674757) (lf 42334217674757)) (node (lf 7449600047) (lf 1053941275965554740) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 7453223270889304653832) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3375413) (lf 7453340379872779288612) (lf 3375413) (lf 3375413))) (node (node (lf 12147925125) (lf 1053968765702455398) (lf 12147925125) (lf 12147925125)) (node (lf 93696104730989123407855654) (lf 1053944574500208698) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510223393) (lf 7453160222693544607756) (lf 6510223393) (lf 6510223393)) (node (lf 3277151) (lf 936857579513495608) (lf 3277151) (lf 3277151))) (node (node (lf 4228112411) (lf 85768618557468) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 6443139144) (lf 4765294659) (lf 4765294659)) (node (lf 13503521126143666798638) (lf 7674566191972782178324) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 94567328710700))) (node (node (node (lf 1335443) (lf 1035930178205564986) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 837768493180338228) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 6493884492663606050824) (lf 112713566560397) (lf 112713566560397)) (node (lf 3162383) (lf 936833390257569818) (lf 3162383) (lf 3162383))) (node (node (lf 139275) (lf 9328836692) (lf 139275) (lf 139275)) (node (lf 62126769446957) (lf 8855301946572114755638) (lf 62126769446957) (lf 62126769446957)) (node (lf 186922681647172) (lf 7674611221371986198536) (lf 186922681647172) (lf 186922681647172)) (node (lf 3277119) (lf 7305703377987562766374) (lf 3277119) (lf 3277119))) (node (node (lf 1319063) (lf 810733700605444124) (lf 1319063) (lf 1319063)) (node (lf 1414164371814629418) (lf 981890277923422272) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1603336999258325028) (lf 6125057699778824273932) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3457387)) (node (node (lf 35736342732817) (lf 8855491083462813499420) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042021443) (lf 128649974775880) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040911023) (lf 7674737328758622568468) (lf 16040911023) (lf 16040911023)) (lf 819754097288069172))) (node (node (node (lf 13221568645) (lf 105559827677195) (lf 13221568645) (lf 13221568645)) (node (lf 26941055131661) (lf 98962489540660) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 5903633718300100444168) (lf 1695823) (lf 1695823)) (node (lf 3162395) (lf 882793492458700832) (lf 3162395) (lf 3162395))) (node (node (lf 927837191354269830) (lf 6443155467) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 3959873587) (lf 100062001266742) (lf 3959873587) (lf 3959873587)) (node (lf 1558295504352788506) (lf 7305793433487435923464) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244363) (lf 7453376409769309945894) (lf 3244363) (lf 3244363))) (node (node (lf 6862900449933387776138) (lf 837755299040804892) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 105559827841088) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1071983720075411622) (lf 792710503989641228) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619)) (node (node (lf 12013838499) (lf 819749696892747820) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 8486484170782192386124) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 7453232285785140805654) (lf 974931) (lf 974931)) (lf 98965375336500))) (node (node (node (lf 1122313) (lf 119856096297032) (lf 1122313) (lf 1122313)) (node (lf 130303739076749) (lf 981883680853770292) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 7674539163777948139528) (lf 14966972619) (lf 14966972619)) (node (lf 3309863) (lf 765702100364902436) (lf 3309863) (lf 3309863))) (node (node (lf 14161191059) (lf 6711672843) (lf 14161191059) (lf 14161191059)) (node (lf 1387139475112869924) (lf 1080963973644058678) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14832853197) (lf 6124985642184786214924) (lf 14832853197) (lf 14832853197)) (node (lf 3391829) (lf 891809487940681776) (lf 3391829) (lf 3391829))) (node (node (lf 121506572230805) (lf 85768350007324) (lf 121506572230805) (lf 121506572230805)) (node (lf 12819292319) (lf 1053947873035288640) (lf 12819292319) (lf 12819292319)) (node (lf 1071986469458690218) (lf 6124994653782087483412) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85771235688476)) (node (node (lf 98967590576290) (lf 1080958476085690412) (lf 98967590576290) (lf 98967590576290)) (node (lf 44535120437257) (lf 126450683117652) (lf 44535120437257) (lf 44535120437257)) (node (lf 1949918) (lf 7674755344256643710998) (lf 1949918) (lf 1949918)) (lf 864791188308672523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263910105146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606693) (lf 7527091336166825705524) (lf 3825606693) (lf 3825606693)) (node (lf 44535388921925) (lf 8634112174264247173210) (lf 44535388921925) (lf 44535388921925)) (node (lf 3383707) (lf 765696602806763546) (lf 3383707) (lf 3383707))) (node (node (lf 81000834017446539126980612) (lf 112156897542155) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 837769591081353270) (lf 16040468655) (lf 16040468655)) (node (lf 14027440332) (lf 6494001586253917896712) (lf 14027440332) (lf 14027440332)) (node (lf 3506485) (lf 7674737337554715590692) (lf 3506485) (lf 3506485))) (node (node (lf 10256632915856606773254) (lf 1080992562758418538) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 100617327796375) (lf 102261024522298) (lf 100617327796375) (lf 100617327796375)) (node (lf 7181492323) (lf 6272586616372495335436) (lf 7181492323) (lf 7181492323)) (node (lf 3375461) (lf 1071967769371164728) (lf 3375461) (lf 3375461))) (node (node (lf 6375858207) (lf 981870487116922908) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 131948912214088) (lf 13624713411) (lf 13624713411)) (node (lf 16175194347) (lf 747678905762365460) (lf 16175194347) (lf 16175194347)) (lf 94567328809004))) (node (node (node (lf 872488965) (lf 918839882200645643) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 7527136372163099492404) (lf 102816082665643) (lf 102816082665643)) (node (lf 130306155323589) (lf 7453115184498247565320) (lf 130306155323589) (lf 130306155323589)) (node (lf 3293455) (lf 7453376403172240179226) (lf 3293455) (lf 3293455))) (node (node (lf 253963) (lf 9328918612) (lf 253963) (lf 253963)) (node (lf 132503030849709) (lf 981884780365283382) (lf 132503030849709) (lf 132503030849709)) (node (lf 186922681532436) (lf 7453277314084833198088) (lf 186922681532436) (lf 186922681532436)) (node (lf 3547567) (lf 855775192826708006) (lf 3547567) (lf 3547567))) (node (node (lf 1220745) (lf 7084369465202851627036) (lf 1220745) (lf 1220745)) (node (lf 105015911276715) (lf 1053947873035092032) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029808136231) (lf 7231862344203410636812) (lf 61029808136231) (lf 61029808136231)) (lf 3285391)) (node (node (lf 10625756967207516225552) (lf 810742496698466348) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 131948912345160) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584210993) (lf 6272586621870053474326) (lf 7584210993) (lf 7584210993)) (lf 837768496066019380))) (node (node (node (lf 11074183301) (lf 1035933476740448320) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510458404) (lf 1080962874132201524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 7010438362724686807048) (lf 7449747535) (lf 7449747535)) (node (lf 3293467) (lf 1071944679626833952) (lf 3293467) (lf 3293467))) (node (node (lf 5435957261) (lf 126453166162006) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 1080963973643927606) (lf 12550840499) (lf 12550840499)) (node (lf 121510733439179) (lf 8781532959386884407304) (lf 121510733439179) (lf 121510733439179)) (node (lf 3375437) (lf 8781559997477323096102) (lf 3375437) (lf 3375437))) (node (node (lf 8043618172539877081226) (lf 7527136358968959959068) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405471) (lf 981890277923536960) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030076604459) (lf 882782497342423052) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 15235080355) (lf 7527136367765052981292) (lf 15235080355) (lf 15235080355)) (node (lf 98531217785703672605851654) (lf 1035940071327170636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 679987) (lf 8191120063133374562326) (lf 679987) (lf 679987)) (lf 98965375418420))) (node (node (node (lf 9195012228) (lf 9328918600) (lf 9195012228) (lf 9195012228)) (node (lf 1062944631225090188) (lf 1053941275965440052) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 720650710928326664) (lf 16040845519) (lf 16040845519)) (node (lf 3162411) (lf 7674611236765148987428) (lf 3162411) (lf 3162411))) (node (node (lf 12013756563) (lf 126453166162016) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 864793388674187322) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826911) (lf 7010429357724455305228) (lf 1826911) (lf 1826911)) (node (lf 3539285) (lf 1071953475719856176) (lf 3539285) (lf 3539285))) (node (node (lf 121506572181645) (lf 1080949679992668188) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738356162593) (lf 1080969471202197568) (lf 35738356162593) (lf 35738356162593)) (node (lf 16175177963) (lf 7010438369321756573716) (lf 16175177963) (lf 16175177963)) (lf 85768349646859)) (node (node (lf 98967590576260) (lf 8855355984270085161004) (lf 98967590576260) (lf 98967590576260)) (node (lf 1663051) (lf 1080990361923141716) (lf 1663051) (lf 1663051)) (node (lf 925793) (lf 720660606532976666) (lf 925793) (lf 925793)) (lf 100064618512438)))) (node (node (node (node (lf 1335429) (lf 102260353220619) (lf 1335429) (lf 1335429)) (node (lf 1333096279248781348) (lf 819754094670823476) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1495239061920104516) (lf 1080992560946430048) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3260681) (lf 7453250302382673575962) (lf 3260681) (lf 3260681))) (node (node (lf 112710479093893) (lf 1035940073810214988) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 7527136373262611120182) (lf 12819226791) (lf 12819226791)) (node (lf 16107839692) (lf 7453232278088559411208) (lf 16107839692) (lf 16107839692)) (node (lf 3359035) (lf 8781559996377811468324) (lf 3359035) (lf 3359035))) (node (node (lf 12282159251) (lf 7527046286976412385308) (lf 12282159251) (lf 12282159251)) (node (lf 100617260679318) (lf 981886980059775034) (lf 100617260679318) (lf 100617260679318)) (node (lf 15504007363) (lf 7453178237092054122508) (lf 15504007363) (lf 15504007363)) (node (lf 3506533) (lf 8191246189211708604484) (lf 3506533) (lf 3506533))) (node (node (lf 14966595743) (lf 85768618639388) (lf 14966595743) (lf 14966595743)) (node (lf 14161600707) (lf 126450683002952) (lf 14161600707) (lf 14161600707)) (node (lf 132507192058031) (lf 7453277320681902964756) (lf 132507192058031) (lf 132507192058031)) (lf 94567328907308))) (node (node (node (lf 1409392645) (lf 105562176667712) (lf 1409392645) (lf 1409392645)) (node (lf 129205167022243) (lf 864790090944610356) (lf 129205167022243) (lf 129205167022243)) (node (lf 121509793800333) (lf 6051198663690790535176) (lf 121509793800333) (lf 121509793800333)) (node (lf 3227925) (lf 7453223284083444187168) (lf 3227925) (lf 3227925))) (node (node (lf 1433739) (lf 126450682986507) (lf 1433739) (lf 1433739)) (node (lf 131953275027628) (lf 1053942375476953142) (lf 131953275027628) (lf 131953275027628)) (node (lf 12618104422856248672326) (lf 882780298319167496) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3227975) (lf 936839987327336486) (lf 3227975) (lf 3227975))) (node (node (lf 50031738724379) (lf 819740900531290140) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 8043699256020504772672) (lf 104466155454634) (lf 104466155454634)) (node (lf 13208400242012120989734) (lf 747674507715854348) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457393)) (node (node (lf 12953329821) (lf 8486313016404165951532) (lf 12953329821) (lf 12953329821)) (node (lf 112163408068740) (lf 981896874993287244) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175194321) (lf 7305631311597431685142) (lf 16175194321) (lf 16175194321)) (lf 98960878764043))) (node (node (node (lf 73735) (lf 1080969471201902603) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 8633995059783214399540) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 7674521149379438624776) (lf 6375989319) (lf 6375989319)) (node (lf 3522845) (lf 7674737335355692335136) (lf 3522845) (lf 3522845))) (node (node (lf 3288604689) (lf 119853210615819) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 1035927976699150390) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066907) (lf 7674755336560062316552) (lf 122610245066907) (lf 122610245066907)) (node (lf 3539277) (lf 7453277332776530870314) (lf 3539277) (lf 3539277))) (node (node (lf 15944730714125) (lf 864776896805077020) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575599) (lf 1053947873035206720) (lf 12953575599) (lf 12953575599)) (node (lf 131407546245323) (lf 999876089398886412) (lf 131407546245323) (lf 131407546245323)) (lf 9328918535)) (node (node (lf 1351717) (lf 864785693166534700) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 131948912230484) (lf 113263053914246) (lf 113263053914246)) (node (lf 1728691) (lf 909809593067438102) (lf 1728691) (lf 1728691)) (lf 1035926879670681652))) (node (node (node (lf 352267) (lf 126450682888203) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 8486484157588052852788) (lf 3288719399) (lf 3288719399)) (node (lf 53331750412365) (lf 7674566185375712411656) (lf 53331750412365) (lf 53331750412365)) (node (lf 3309867) (lf 7453277329477995986980) (lf 3309867) (lf 3309867))) (node (node (lf 10182836931262867980292) (lf 131950455947360) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148048020) (lf 864793389747929146) (lf 12148048020) (lf 12148048020)) (node (lf 12913153249393756454942) (lf 7674512144379207122956) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473751) (lf 909831583300042808) (lf 3473751) (lf 3473751))) (node (node (lf 990878240020267148) (lf 8486421093999130017820) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362477601) (lf 981896874993221704) (lf 4362477601) (lf 4362477601)) (node (lf 16175177901) (lf 7231817312605183361044) (lf 16175177901) (lf 16175177901)) (lf 1080949679992307723)) (node (node (lf 88859811120685952352403462) (lf 1080958476085788716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 1035947767908483158) (lf 120410416455883) (lf 120410416455883)) (node (lf 3162371) (lf 7674566195271317061658) (lf 3162371) (lf 3162371)) (lf 100064618610742))))) (node (node (node (node (node (lf 286725) (lf 1035927978913873974) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 1035922479141093420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 126450683117654) (lf 129207314800843) (lf 129207314800843)) (node (lf 3252619) (lf 6272640667264605274138) (lf 3252619) (lf 3252619))) (node (node (lf 1663115) (lf 131950724382792) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1053941275965521972) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 738665109437841416) (lf 62128917192781) (lf 62128917192781)) (node (lf 3522861) (lf 936838887815708708) (lf 3522861) (lf 3522861))) (node (node (lf 12147925139) (lf 131950455947364) (lf 12147925139) (lf 12147925139)) (node (lf 31339772698647) (lf 102261024423994) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510338129) (lf 6124994649384040972300) (lf 6510338129) (lf 6510338129)) (node (lf 3490139) (lf 999906875724562488) (lf 3490139) (lf 3490139))) (node (node (lf 4228128799) (lf 1080949679992766492) (lf 4228128799) (lf 4228128799)) (node (lf 106115624206496) (lf 1080976068271767624) (lf 106115624206496) (lf 106115624206496)) (node (lf 62129856929839) (lf 7231844334202947633172) (lf 62129856929839) (lf 62129856929839)) (lf 837764098019508268))) (node (node (node (lf 1204363) (lf 102261292744715) (lf 1204363) (lf 1204363)) (node (lf 32438613270563) (lf 7084387492795500675124) (lf 32438613270563) (lf 32438613270563)) (node (lf 121510062301387) (lf 5903588682303826657288) (lf 121510062301387) (lf 121510062301387)) (node (lf 3260685) (lf 882790193923817498) (lf 3260685) (lf 3260685))) (node (node (lf 918828891447050372) (lf 1080976070084001868) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62126769446959) (lf 864791190724673590) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569923) (lf 765686707202113544) (lf 14698569923) (lf 14698569923)) (node (lf 3162431) (lf 8191120071929467584550) (lf 3162431) (lf 3162431))) (node (node (lf 10134659209) (lf 7084360458003596869660) (lf 10134659209) (lf 10134659209)) (node (lf 4362543157) (lf 918839882200711232) (lf 4362543157) (lf 4362543157)) (node (lf 195719848542276) (lf 7305631306099873546252) (lf 195719848542276) (lf 195719848542276)) (lf 3539303)) (node (node (lf 14966579351) (lf 1080949679992897564) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1080983764853276744) (lf 1613893) (lf 1613893)) (node (lf 16040943823) (lf 7453340371076686266388) (lf 16040943823) (lf 16040943823)) (lf 1080958477629521964))) (node (node (node (lf 9463472261) (lf 105562176749632) (lf 9463472261) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 918833285130944564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8707854109071898132620) (lf 7453151213295266594824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3277079) (lf 792721499105919008) (lf 3277079) (lf 3277079))) (node (node (lf 1433759) (lf 119852807929867) (lf 1433759) (lf 1433759)) (node (lf 3691421747) (lf 8855355989767643299894) (lf 3691421747) (lf 3691421747)) (node (lf 1558297154224275530) (lf 1071931485487300616) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490121) (lf 7305793449980110340134) (lf 3490121) (lf 3490121))) (node (node (lf 102815008792731) (lf 7084387479601361141788) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738356244535) (lf 105558888316992) (lf 35738356244535) (lf 35738356244535)) (node (lf 16040911015) (lf 765688906225369100) (lf 16040911015) (lf 16040911015)) (lf 3473779)) (node (node (lf 2886000675) (lf 7527091331768779194412) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 112156629188684) (lf 1630279) (lf 1630279)) (node (lf 16174948529) (lf 7453223278585886048278) (lf 16174948529) (lf 16174948529)) (lf 98961684070411))) (node (node (node (lf 1237127) (lf 9060401224) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1035926877187506228) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966989007) (lf 6493947543058389352456) (lf 14966989007) (lf 14966989007)) (node (lf 3293473) (lf 7453232293481722200100) (lf 3293473) (lf 3293473))) (node (node (lf 1812127763) (lf 1053962168901124186) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 1053942375477149750) (lf 1482805) (lf 1482805)) (node (lf 999920078253801626) (lf 5682263784414951669772) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293521) (lf 8781541985277836836906) (lf 3293521) (lf 3293521))) (node (node (lf 88521223397525) (lf 85767544700956) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819325103) (lf 8855419045659984740416) (lf 12819325103) (lf 12819325103)) (node (lf 131407411765419) (lf 8781559983183671934988) (lf 131407411765419) (lf 131407411765419)) (lf 837755301926486044)) (node (node (lf 99517413499043) (lf 981879282807144492) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 126450683084884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941725) (lf 7453367393773962166294) (lf 1941725) (lf 1941725)) (lf 1080962874132037643)))) (node (node (node (node (lf 548875) (lf 864793387331960843) (lf 548875) (lf 548875)) (node (lf 3825606695) (lf 1080958476085919788) (lf 3825606695) (lf 3825606695)) (node (lf 8634058123378647646346) (lf 1080983764853325914) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3350935) (lf 7674593216869081333786) (lf 3350935) (lf 3350935))) (node (node (lf 42334217805837) (lf 112156629106699) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1080962874132430900) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 7674584199774221926408) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3391797) (lf 7305793448880598712356) (lf 3391797) (lf 3391797))) (node (node (lf 810733704834072708) (lf 1053968763756265483) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 93696104730989123407757334) (lf 1080966172667084858) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1859683) (lf 8191029985643268849676) (lf 1859683) (lf 1859683)) (node (lf 3318163) (lf 999907975236206648) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1035913683047989276) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 6711574600) (lf 5033730115) (lf 5033730115)) (node (lf 13503521126143398363182) (lf 6493992585651732906004) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 918828887084204043))) (node (node (node (lf 1597587) (lf 1053944576715079738) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 8633913994989921583156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849485) (lf 630578718380752904) (lf 121509793849485) (lf 121509793849485)) (node (lf 3211535) (lf 999883785980280858) (lf 3211535) (lf 3211535))) (node (node (lf 253969) (lf 119852807913483) (lf 253969) (lf 253969)) (node (lf 7583834161) (lf 918834384642572342) (lf 7583834161) (lf 7583834161)) (node (lf 186922681647124) (lf 792708304966385672) (lf 186922681647124) (lf 186922681647124)) (node (lf 3309887) (lf 7453277330577507614758) (lf 3309887) (lf 3309887))) (node (node (lf 1237129) (lf 810733701276532764) (lf 1237129) (lf 1237129)) (node (lf 1414164371814629402) (lf 105559559307328) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 195719848296484) (lf 6272631652368769122316) (lf 195719848296484) (lf 195719848296484)) (lf 3506539)) (node (node (lf 53330676293661) (lf 6715425585324827770924) (lf 53330676293661) (lf 53330676293661)) (node (lf 46734412161093) (lf 131948912312392) (lf 46734412161093) (lf 46734412161093)) (node (lf 8855513644349823500462) (lf 7674755343157132083220) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 819754091852234763))) (node (node (node (lf 10000375941) (lf 105562445217856) (lf 10000375941) (lf 10000375941)) (node (lf 24741897609229) (lf 98962757976116) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 6051207670890045292552) (lf 5436465227) (lf 5436465227)) (node (lf 3195163) (lf 891800691847659552) (lf 3195163) (lf 3195163))) (node (node (lf 1140957193) (lf 9328918614) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 100062269702198) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350227) (lf 7453367386077380771848) (lf 122610379350227) (lf 122610379350227)) (node (lf 3260747) (lf 7674737338654227218470) (lf 3260747) (lf 3260747))) (node (node (lf 8043492070650799079562) (lf 837755299309240348) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 1035933474257272896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1974503) (lf 7305703363693911605260) (lf 1974503) (lf 1974503)) (lf 3449251)) (node (node (lf 15235063971) (lf 7084387488397454164012) (lf 15235063971) (lf 15235063971)) (node (lf 56630151012419) (lf 112156897706060) (lf 56630151012419) (lf 56630151012419)) (node (lf 974899) (lf 7674593214670058078230) (lf 974899) (lf 974899)) (lf 981883680853491723))) (node (node (node (lf 4899020805) (lf 6443040775) (lf 4899020805) (lf 4899020805)) (node (lf 792728653582860428) (lf 98962489655348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 6051252706886319079432) (lf 16040714443) (lf 16040714443)) (node (lf 3408169) (lf 7231889378995314442276) (lf 3408169) (lf 3408169))) (node (node (lf 10403111059) (lf 9328951392) (lf 10403111059) (lf 10403111059)) (node (lf 1387139475112869908) (lf 8855491097756464660534) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14832853149) (lf 6272559594774731063308) (lf 14832853149) (lf 14832853149)) (node (lf 3424597) (lf 909823886718599216) (lf 3424597) (lf 3424597))) (node (node (lf 121506572230797) (lf 85768618442780) (lf 121506572230797) (lf 121506572230797)) (node (lf 7084410014100092207262) (lf 1080969471202164800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1071986469458493610) (lf 6272568606372032331796) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 918820095219302428)) (node (node (lf 94569074278532) (lf 918828888426643500) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477224663142154308) (lf 128649974808660) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1949886) (lf 8191291199919214952470) (lf 1949886) (lf 1949886)) (lf 100064618414134)))) (node (node (node (node (lf 1106053) (lf 918836587893719098) (lf 1106053) (lf 1106053)) (node (lf 3288637449) (lf 819754093865517108) (lf 3288637449) (lf 3288637449)) (node (lf 44535388921869) (lf 126450683117664) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178761) (lf 7010528444612839030810) (lf 3178761) (lf 3178761))) (node (node (lf 81000834017453136398098442) (lf 112159514984524) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 837769591886659638) (lf 11745452199) (lf 11745452199)) (node (lf 131955422773452) (lf 747672308692598792) (lf 131955422773452) (lf 131955422773452)) (node (lf 3522869) (lf 8781541981979301953572) (lf 3522869) (lf 3522869))) (node (node (lf 10256777031044682629126) (lf 6641602571436743295004) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642742935) (lf 1080966172667183162) (lf 105015642742935) (lf 105015642742935)) (node (lf 6913024035) (lf 693631312187310092) (lf 6913024035) (lf 6913024035)) (node (lf 3391845) (lf 999913472794427448) (lf 3391845) (lf 3391845))) (node (node (lf 10805829787) (lf 981870487385358364) (lf 10805829787) (lf 10805829787)) (node (lf 14161584323) (lf 119852807929928) (lf 14161584323) (lf 14161584323)) (node (lf 132507192090831) (lf 7453232284685629177876) (lf 132507192090831) (lf 132507192090831)) (lf 94567328825388))) (node (node (node (lf 1409359877) (lf 105562176651328) (lf 1409359877) (lf 1409359877)) (node (lf 129204361732267) (lf 864790090139303988) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724033677) (lf 7674476113383164837896) (lf 114912724033677) (lf 114912724033677)) (node (lf 3326223) (lf 6125057710773940551712) (lf 3326223) (lf 3326223))) (node (node (lf 647179) (lf 9060515924) (lf 647179) (lf 647179)) (node (lf 132504104607919) (lf 100062001168438) (lf 132504104607919) (lf 132504104607919)) (node (lf 47834326425623) (lf 7674638242969750470664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227973) (lf 882796790993584166) (lf 3227973) (lf 3227973))) (node (node (lf 1319049) (lf 819740898920677404) (lf 1319049) (lf 1319049)) (node (lf 105015911276699) (lf 1080969471201968192) (lf 105015911276699) (lf 105015911276699)) (node (lf 13208400242012121219142) (lf 7305649320498383061004) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3309935)) (node (node (lf 10805829789) (lf 8043591158634331406380) (lf 10805829789) (lf 10805829789)) (node (lf 55531042021381) (lf 1053968763756265544) (lf 55531042021381) (lf 55531042021381)) (node (lf 62129856716849) (lf 7453178242589612261398) (lf 62129856716849) (lf 62129856716849)) (lf 864790093561856052))) (node (node (node (lf 13221666949) (lf 1053947873035026443) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 918833286473154612) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5302214727) (lf 7231799291609604079624) (lf 5302214727) (lf 5302214727)) (node (lf 3375389) (lf 7453340377673756033056) (lf 3375389) (lf 3375389))) (node (node (lf 2214731785) (lf 128652189450326) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 981884780365398070) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439131) (lf 7453376393276635529224) (lf 121510733439131) (lf 121510733439131)) (node (lf 3440973) (lf 8191291208715307974694) (lf 3440973) (lf 3440973))) (node (node (lf 1286173) (lf 864776895999770652) (lf 1286173) (lf 1286173)) (node (lf 12953575611) (lf 105559559422016) (lf 12953575611) (lf 12953575611)) (node (lf 1630363545429098570) (lf 891789696731381772) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707)) (node (node (lf 12013887651) (lf 864785692092792876) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 8855473095452583051340) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1666396739890462770) (lf 7674638250666331865110) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 98965107015732))) (node (node (node (lf 1138699) (lf 9060515912) (lf 1138699) (lf 1138699)) (node (lf 1062946280693858444) (lf 1080962874132316212) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8781650092566125297862) (lf 7231844327605877866504) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195179) (lf 8191120070829955956772) (lf 3195179) (lf 3195179))) (node (node (lf 14161240211) (lf 128651921014880) (lf 14161240211) (lf 14161240211)) (node (lf 12148162724) (lf 864793388808405050) (lf 12148162724) (lf 12148162724)) (node (lf 53332690034775) (lf 7231790286609372577804) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359063) (lf 7305793455477668479024) (lf 3359063) (lf 3359063))) (node (node (lf 720662262378037388) (lf 918820091528314908) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592289) (lf 8634112159970596012096) (lf 4362592289) (lf 4362592289)) (node (lf 15906726093) (lf 7453160227091591118868) (lf 15906726093) (lf 15906726093)) (lf 85771235885084)) (node (node (lf 1368103) (lf 94564443127852) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1080992560946430036) (lf 58829979623499) (lf 58829979623499)) (node (lf 925761) (lf 7231844337501482516506) (lf 925761) (lf 925761)) (lf 100064886947894)))) (node (node (node (node (lf 1597573) (lf 102263910219834) (lf 1597573) (lf 1597573)) (node (lf 1333096279248764936) (lf 819754094939258932) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 1495239061920104460) (lf 1080992560946430052) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3326217) (lf 7674611231267590848538) (lf 3326217) (lf 3326217))) (node (node (lf 112711552835717) (lf 1053954470104891403) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040452263) (lf 864791189650931766) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 7674593206973476683784) (lf 1728595) (lf 1728595)) (node (lf 3440955) (lf 8781587017975575740452) (lf 3440955) (lf 3440955))) (node (node (lf 12282224791) (lf 774704904257503260) (lf 12282224791) (lf 12282224791)) (node (lf 104465886920854) (lf 102261293056058) (lf 104465886920854) (lf 104465886920854)) (node (lf 15504007331) (lf 7674539165976971395084) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 10671579287) (lf 1035913683048071196) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 131948912230472) (lf 15235342531) (lf 15235342531)) (node (lf 16175194319) (lf 8781442893991406600212) (lf 16175194319) (lf 16175194319)) (lf 94564711235595))) (node (node (node (lf 2483134469) (lf 105558888153099) (lf 2483134469) (lf 2483134469)) (node (lf 6862972516324592599178) (lf 864790091213045812) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 6493920521460625080328) (lf 130305886822541) (lf 130305886822541)) (node (lf 3277077) (lf 747685502832132128) (lf 3277077) (lf 3277077))) (node (node (lf 1695883) (lf 128652189450324) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 1080963973643829302) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12618104422856248672278) (lf 891787497708126216) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260743) (lf 999890383050047526) (lf 3260743) (lf 3260743))) (node (node (lf 85231410240267290920763402) (lf 819740900799725596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155454618) (lf 918839883542921280) (lf 104466155454618) (lf 104466155454618)) (node (lf 16040911075) (lf 7231871351402665394188) (lf 16040911075) (lf 16040911075)) (lf 3482023)) (node (node (lf 105563922088092) (lf 8633886968994110799916) (lf 105563922088092) (lf 105563922088092)) (node (lf 112163408068740) (lf 112156629172300) (lf 112163408068740) (lf 112163408068740)) (node (lf 16175194289) (lf 7453205264187376533526) (lf 16175194289) (lf 16175194289)) (lf 98965375221812))) (node (node (node (lf 188423) (lf 112159246352456) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 98961818550324) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 8191029983444245594120) (lf 7449731143) (lf 7449731143)) (node (lf 3178785) (lf 6272640672762163413028) (lf 3178785) (lf 3178785))) (node (node (lf 5436088337) (lf 119856096346202) (lf 5436088337) (lf 5436088337)) (node (lf 12282388627) (lf 1080963973643943990) (lf 12282388627) (lf 12282388627)) (node (lf 122610245001371) (lf 8191264170624869285896) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178833) (lf 909820588183715882) (lf 3178833) (lf 3178833))) (node (node (lf 18143888187405) (lf 864776897073512476) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575583) (lf 1080969471202082880) (lf 12953575583) (lf 12953575583)) (node (lf 131407546245291) (lf 7453340366678639755276) (lf 131407546245291) (lf 131407546245291)) (lf 126452897726475)) (node (node (lf 3557138469) (lf 8486367059599694495788) (lf 3557138469) (lf 3557138469)) (node (lf 1035941177349128326) (lf 119853210615892) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15168323762) (lf 936831191234314262) (lf 15168323762) (lf 15168323762)) (lf 1053941277911760948))) (node (node (node (lf 614411) (lf 128649974579211) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8634058110177997701172) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 8191075019440519381000) (lf 53331750412361) (lf 53331750412361)) (node (lf 3375405) (lf 7674638258362913259556) (lf 3375405) (lf 3375405))) (node (node (lf 10182981046450943836164) (lf 131948912312331) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499191) (lf 8486367067296275890234) (lf 1499191) (lf 1499191)) (node (lf 12913148743045081579550) (lf 8191020978444014092300) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3490135) (lf 936853181466918968) (lf 3490135) (lf 3490135))) (node (node (lf 990879889489035404) (lf 8633995046589074866204) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691323553) (lf 112156629106760) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906480301) (lf 7305604288900155785236) (lf 15906480301) (lf 15906480301)) (lf 1080949681804935196)) (node (node (lf 127005875298467) (lf 94564443144236) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206509478091) (lf 1080983764853276758) (lf 129206509478091) (lf 129206509478091)) (node (lf 3187075) (lf 6125057707475405668378) (lf 3187075) (lf 3187075)) (lf 100062001020939))))) (node (node (node (node (node (lf 548869) (lf 1053942377691824182) (lf 548869) (lf 548869)) (node (lf 3288653861) (lf 1053936877919010860) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 131948912345174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3260675) (lf 6494001596149522546714) (lf 3260675) (lf 3260675))) (node (node (lf 1155085) (lf 112159514853452) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1080962874132398132) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 7231862342004387381256) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178801) (lf 999889283538419748) (lf 3178801) (lf 3178801))) (node (node (lf 10537312389) (lf 131948912345099) (lf 10537312389) (lf 10537312389)) (node (lf 34638307581975) (lf 102261292859450) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332689952801) (lf 675616913677795340) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539291) (lf 1071964470836232248) (lf 3539291) (lf 3539291))) (node (node (lf 6375612447) (lf 981870486714236956) (lf 6375612447) (lf 6375612447)) (node (lf 12953452704) (lf 5772050504) (lf 12953452704) (lf 12953452704)) (node (lf 61030076833839) (lf 7305631310497920057364) (lf 61030076833839) (lf 61030076833839)) (lf 864785690750451723))) (node (node (node (lf 1335435) (lf 102263910334522) (lf 1335435) (lf 1335435)) (node (lf 58827831877675) (lf 837768491569725492) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323595) (lf 6051162634893771505672) (lf 130306155323595) (lf 130306155323595)) (node (lf 3293453) (lf 891797393312776218) (lf 3293453) (lf 3293453))) (node (node (lf 918828892453707914) (lf 9060401236) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4362477613) (lf 8486367065097252634678) (lf 4362477613) (lf 4362477613)) (node (lf 14698569875) (lf 7231889363602151653384) (lf 14698569875) (lf 14698569875)) (node (lf 3211583) (lf 792724797640802342) (lf 3211583) (lf 3211583))) (node (node (lf 1237141) (lf 810733699665920028) (lf 1237141) (lf 1237141)) (node (lf 1531963) (lf 105558754000960) (lf 1531963) (lf 1531963)) (node (lf 195719848542244) (lf 7453205258689818394636) (lf 195719848542244) (lf 195719848542244)) (lf 3359083)) (node (node (lf 14966841503) (lf 8634112140179386712092) (lf 14966841503) (lf 14966841503)) (node (lf 42336097181763) (lf 6711672904) (lf 42336097181763) (lf 42336097181763)) (node (lf 16040943791) (lf 7305793440084505690132) (lf 16040943791) (lf 16040943791)) (lf 1080958476085461003))) (node (node (node (lf 10000343173) (lf 105559559241739) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 98961684234292) (lf 1417261) (lf 1417261)) (node (lf 8707854107422429315212) (lf 7674512142180183867400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3293463) (lf 7231916398394055458848) (lf 3293463) (lf 3293463))) (node (node (lf 1695903) (lf 119856096297046) (lf 1695903) (lf 1695903)) (node (lf 3959857203) (lf 100061330178102) (lf 3959857203) (lf 3959857203)) (node (lf 1558297154224275482) (lf 7453340364479616499720) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162443) (lf 7453367402570055188518) (lf 3162443) (lf 3162443))) (node (node (lf 102814874558611) (lf 837755298235498524) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 981890277923520576) (lf 34638576148527) (lf 34638576148527)) (node (lf 15503777959) (lf 7231889365801174908940) (lf 15503777959) (lf 15503777959)) (lf 3506547)) (node (node (lf 11208532131) (lf 819749695819005996) (lf 11208532131) (lf 11208532131)) (node (lf 47833655337027) (lf 1035940071327055948) (lf 47833655337027) (lf 47833655337027)) (node (lf 1085498367919390896) (lf 7674584207470803320854) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 98965106901044))) (node (node (node (lf 1368199) (lf 9328836680) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 1053941275965423668) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040730831) (lf 693629113164054536) (lf 16040730831) (lf 16040730831)) (node (lf 3326241) (lf 7674593222366639472676) (lf 3326241) (lf 3326241))) (node (node (lf 10403094675) (lf 1080983766665396314) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 1080963973644025910) (lf 31339638579221) (lf 31339638579221)) (node (lf 990912328639266970) (lf 5903624713299868942348) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3342673) (lf 7674755355251759988778) (lf 3342673) (lf 3342673))) (node (node (lf 88521223397517) (lf 85767678918684) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325087) (lf 105559827939392) (lf 12819325087) (lf 12819325087)) (node (lf 129207851638955) (lf 5682272796012252938260) (lf 129207851638955) (lf 129207851638955)) (lf 864776894657298443)) (node (node (lf 99517413499013) (lf 94564443029548) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 128649974775892) (lf 40136939708425) (lf 40136939708425)) (node (lf 1933532) (lf 7674728322658879438870) (lf 1933532) (lf 1933532)) (lf 837769595577647158)))) (node (node (node (node (lf 286739) (lf 102263641669690) (lf 286739) (lf 286739)) (node (lf 3288653833) (lf 8855491092258906521644) (lf 3288653833) (lf 3288653833)) (node (lf 8634058124478159274122) (lf 1035947767908565082) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3482023) (lf 8191102050933888303130) (lf 3482023) (lf 3482023))) (node (node (lf 80999653353768227677749252) (lf 112159514951756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8634112153373526245428) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 8781388844198808289288) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3424565) (lf 7453367401470543560740) (lf 3424565) (lf 3424565))) (node (node (lf 1237015) (lf 1080990361923141643) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 8633995063081749282874) (lf 105015642841255) (lf 105015642841255)) (node (lf 6913040483) (lf 6051225687487578062860) (lf 6913040483) (lf 6913040483)) (node (lf 3342687) (lf 1071965570347876408) (lf 3342687) (lf 3342687))) (node (node (lf 4228112407) (lf 1053928081825906716) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 126450682986568) (lf 5033746499) (lf 5033746499)) (node (lf 13503516619794991923246) (lf 738671706507608084) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 918828891312324652))) (node (node (node (lf 1597603) (lf 1080966174479351866) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 8855274923874838855732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 7231754255613330292744) (lf 130305886871693) (lf 130305886871693)) (node (lf 3244303) (lf 7453340374375221149722) (lf 3244303) (lf 3244303))) (node (node (lf 385041) (lf 119856096297044) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 100061195862070) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531270608053633044) (lf 7231916385199915925512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326271) (lf 7674638259462424887334) (lf 3326271) (lf 3326271))) (node (node (lf 10805747849) (lf 810733701544968220) (lf 10805747849) (lf 10805747849)) (node (lf 1414164371814563866) (lf 105559827742784) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 10625612834976808796176) (lf 7084360466799689891884) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 126450683117640) (lf 55530505183301) (lf 55530505183301)) (node (lf 1974385) (lf 8781559987581718446100) (lf 1974385) (lf 1974385)) (lf 819754097556504628))) (node (node (node (lf 11074117765) (lf 1035933476472012864) (lf 11074117765) (lf 11074117765)) (node (lf 26941055082509) (lf 1035926877187407924) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 6493929528659879837704) (lf 5436465223) (lf 5436465223)) (node (lf 3244315) (lf 909815090625576992) (lf 3244315) (lf 3244315))) (node (node (lf 2214731789) (lf 9060515926) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 1035927976699134006) (lf 3691405331) (lf 3691405331)) (node (lf 122610379350219) (lf 7674728314962298044424) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293515) (lf 7674755353052736733222) (lf 3293515) (lf 3293515))) (node (node (lf 8043618172539944263818) (lf 8855274910680699322396) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405495) (lf 1053947873035190336) (lf 106115691405495) (lf 106115691405495)) (node (lf 1966310) (lf 7453277316283856453644) (lf 1966310) (lf 1966310)) (lf 3187075)) (node (node (lf 11476983971) (lf 837764093523214380) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1035940071327137868) (lf 56630687948871) (lf 56630687948871)) (node (lf 811091) (lf 7453250300183650320406) (lf 811091) (lf 811091)) (lf 98965106982964))) (node (node (node (lf 4899086345) (lf 9060483144) (lf 4899086345) (lf 4899086345)) (node (lf 1062946280693907620) (lf 98962758090804) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 6125039683181291503624) (lf 14966972615) (lf 14966972615)) (node (lf 3457321) (lf 7305676355290286866468) (lf 3457321) (lf 3457321))) (node (node (lf 12013723795) (lf 126452897726560) (lf 12013723795) (lf 12013723795)) (node (lf 1387137825643986964) (lf 864793387868880954) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14832738461) (lf 6493920523659648335884) (lf 14832738461) (lf 14832738461)) (node (lf 3473749) (lf 936845484885475376) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 1035913683047874588) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 1035933474257403968) (lf 1581121) (lf 1581121)) (node (lf 1062978719843958954) (lf 6493929535256949604372) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 85771235786780)) (node (node (lf 98967120789636) (lf 918828888695078956) (lf 98967120789636) (lf 98967120789636)) (node (lf 1477220814650114056) (lf 131948912345172) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1818814) (lf 6125039693076896153626) (lf 1818814) (lf 1818814)) (lf 100064886849590)))) (node (node (node (node (lf 1138821) (lf 102260219002891) (lf 1138821) (lf 1138821)) (node (lf 3825508361) (lf 819754093999734836) (lf 3825508361) (lf 3825508361)) (node (lf 42336231399437) (lf 128649974808672) (lf 42336231399437) (lf 42336231399437)) (node (lf 3211529) (lf 7231889373497756303386) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017453136196747268) (lf 1035940073541779532) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819226795) (lf 8855274924974350483510) (lf 12819226795) (lf 12819226795)) (node (lf 131955422773452) (lf 7231871349203642138632) (lf 131955422773452) (lf 131955422773452)) (node (lf 3408183) (lf 7674755351953225105444) (lf 3408183) (lf 3408183))) (node (node (lf 10256777044239291965446) (lf 7084324429206577840156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 104465887019174) (lf 981886979388653626) (lf 104465887019174) (lf 104465887019174)) (node (lf 7181459491) (lf 7231817308207136849932) (lf 7181459491) (lf 7181459491)) (node (lf 3424613) (lf 1071971067906097208) (lf 3424613) (lf 3424613))) (node (node (lf 10805829783) (lf 8486484144393913319452) (lf 10805829783) (lf 10805829783)) (node (lf 15235326147) (lf 6443155528) (lf 15235326147) (lf 15235326147)) (node (lf 132507192090799) (lf 6494019607249497178132) (lf 132507192090799) (lf 132507192090799)) (lf 981879286095626284))) (node (node (node (lf 2483101701) (lf 105558753935371) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431523) (lf 864790090273521716) (lf 102815948431523) (lf 102815948431523)) (node (lf 121510062301325) (lf 5682263782215928414216) (lf 121510062301325) (lf 121510062301325)) (node (lf 3178773) (lf 6272631663363885400096) (lf 3178773) (lf 3178773))) (node (node (lf 81605370723245044590002182) (lf 9328951380) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607917) (lf 100062269603894) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162439) (lf 891803990382542886) (lf 3162439) (lf 3162439))) (node (node (lf 87970997764232) (lf 7527091322972686172188) (lf 87970997764232) (lf 87970997764232)) (node (lf 105015911211163) (lf 918839882737614912) (lf 105015911211163) (lf 105015911211163)) (node (lf 13208400242012121219110) (lf 7453223273088327909388) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342703)) (node (node (lf 106113677910173) (lf 810742497369554988) (lf 106113677910173) (lf 106113677910173)) (node (lf 97926090784102505085681668) (lf 1080990361923141704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1657386792661942320) (lf 8191048005539336503318) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 864790088797028363))) (node (node (node (lf 13221798021) (lf 1053947875249963072) (lf 13221798021) (lf 13221798021)) (node (lf 1351104630041640972) (lf 918833286741590068) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 7305586267904576503816) (lf 6375989323) (lf 6375989323)) (node (lf 3440925) (lf 7305793446681575456800) (lf 3440925) (lf 3440925))) (node (node (lf 3288473609) (lf 131950455947350) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 100062001283126) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 7674737322161552801800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3457357) (lf 792726996664057898) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236565) (lf 864776896133988380) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 105559827857472) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630363545429098538) (lf 909804095509299212) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3178881)) (node (node (lf 15235113123) (lf 864785692227010604) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 6443155540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859795) (lf 8191147084731138834454) (lf 1859795) (lf 1859795)) (lf 98962757812235))) (node (node (node (lf 106507) (lf 9328951368) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 981883681256456244) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 7305631303900850290696) (lf 1712209) (lf 1712209)) (node (lf 3244331) (lf 792723698129174564) (lf 3244331) (lf 3244331))) (node (node (lf 1220629) (lf 128649974775819) (lf 1220629) (lf 1220629)) (node (lf 12148162708) (lf 8043645209526441345082) (lf 12148162708) (lf 12148162708)) (node (lf 53332690034767) (lf 7305577262904345001996) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408215) (lf 7674728336952530599984) (lf 3408215) (lf 3408215))) (node (node (lf 990879889489084564) (lf 918820091662532636) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 35737953509409) (lf 8855491103254022799424) (lf 35737953509409) (lf 35737953509409)) (node (lf 15906726061) (lf 6125012668180596998164) (lf 15906726061) (lf 15906726061)) (lf 1035913683047514123)) (node (node (lf 3691372583) (lf 1035922479140995116) (lf 3691372583) (lf 3691372583)) (node (lf 99739700883462732043010058) (lf 119853210615894) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 794689) (lf 7305631313796454940698) (lf 794689) (lf 794689)) (lf 100064618528822)))) (node (node (node (node (lf 1204359) (lf 981886979388424203) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 8486322028001467220020) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 5460866824533992112136) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3178765) (lf 8191120065332397817882) (lf 3178765) (lf 3178765))) (node (node (lf 112711552966797) (lf 1053954472319729740) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040583343) (lf 864791189785149494) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 8191102041038283653128) (lf 5839167571) (lf 5839167571)) (node (lf 3473723) (lf 765703199876530214) (lf 3473723) (lf 3473723))) (node (node (lf 100615985488019) (lf 774704904525938716) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558581) (lf 1035930175722487866) (lf 35737953558581) (lf 35737953558581)) (node (lf 15772442819) (lf 8781343810401557757964) (lf 15772442819) (lf 15772442819)) (lf 3359079)) (node (node (lf 12819095707) (lf 1053928081825988636) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 119853210615880) (lf 14161633475) (lf 14161633475)) (node (lf 16175194287) (lf 891794094777892884) (lf 16175194287) (lf 16175194287)) (lf 94567328940076))) (node (node (node (lf 4630618117) (lf 105562445103168) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8486367063997741006900) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898132676) (lf 666607515399782408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3162391) (lf 7453232291282698944544) (lf 3162391) (lf 3162391))) (node (node (lf 1302663) (lf 131950455947348) (lf 1302663) (lf 1302663)) (node (lf 131954281685166) (lf 918834385179476022) (lf 131954281685166) (lf 131954281685166)) (node (lf 12618104422856248573974) (lf 909801896486043656) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293511) (lf 1071947978161717286) (lf 3293511) (lf 3293511))) (node (node (lf 85232590831888008332066826) (lf 8486322014807327686684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155389082) (lf 918839883811356736) (lf 104466155389082) (lf 104466155389082)) (node (lf 15504007367) (lf 7453232280287582666764) (lf 15504007367) (lf 15504007367)) (lf 3359091)) (node (node (lf 1335331) (lf 8855247897879028072492) (lf 1335331) (lf 1335331)) (node (lf 13222035588) (lf 1035940071327039564) (lf 13222035588) (lf 13222035588)) (node (lf 132507191877809) (lf 7674566193072293806102) (lf 132507191877809) (lf 132507191877809)) (lf 918833285130780683))) (node (node (node (lf 319495) (lf 112159514787912) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 981883680853753908) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 5903651732698609958920) (lf 7449862223) (lf 7449862223)) (node (lf 3211553) (lf 6494001601647080685604) (lf 3211553) (lf 3211553))) (node (node (lf 1204243) (lf 119853479051275) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 981884780768084022) (lf 12550824099) (lf 12550824099)) (node (lf 120410684874907) (lf 8781559980984648679432) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211601) (lf 936842186350592042) (lf 3211601) (lf 3211601))) (node (node (lf 1279039888305635348) (lf 8486367050803601473564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911309487) (lf 981890278594658368) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307900137643) (lf 7453367388276404027404) (lf 130307900137643) (lf 130307900137643)) (lf 774704907143184412)) (node (node (lf 6778363941) (lf 8633941012189639344172) (lf 6778363941) (lf 6778363941)) (node (lf 126457193447558) (lf 119853479051348) (lf 126457193447558) (lf 126457193447558)) (node (lf 7986798679) (lf 7453340372176197894166) (lf 7986798679) (lf 7986798679)) (lf 1053941275965161483))) (node (node (node (lf 1155211) (lf 128652189450312) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 6125057697579801018376) (lf 53331750395977) (lf 53331750395977)) (node (lf 3440941) (lf 882795691481956388) (lf 3440941) (lf 3440941))) (node (node (lf 10182981059645083369476) (lf 126452897726564) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 31339772796951) (lf 918836583665827898) (lf 31339772796951) (lf 31339772796951)) (node (lf 14967070927) (lf 8781316788803793485836) (lf 14967070927) (lf 14967070927)) (node (lf 3359067) (lf 891820483057057848) (lf 3359067) (lf 3359067))) (node (node (lf 1302559) (lf 85767679016988) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 112156897542216) (lf 12953567408) (lf 12953567408)) (node (lf 1080994218401956012) (lf 7453178241490100633620) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 810742494416699403)) (node (node (lf 819750800901554310) (lf 8486484153190006341676) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120410282221763) (lf 6711672918) (lf 120410282221763) (lf 120410282221763)) (node (lf 3195139) (lf 6272631660065350516762) (lf 3195139) (lf 3195139)) (lf 100064887046198))))))
set_option maxRecDepth 524288 in
private def p27284 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2920ffc06703fd10260428408881b0214206420380ce080a100c067040108160338204848b020c122423d810608f211fc083047d090604182409e4b020c79242438106090a794c0831e5104860328120814701fc05140a180fe0282053c07f014d3c8e0408f22829b02040a6414b8102052a0a8c08102a10f7e03483de87c301a41f043db80d20f6a7a6c3991e9941761239048a0b731140ad8c32a0b301e407181570279415e28f8030a0ab1a44340c73d0d01414e64d82191d714146828815902ae33e2828cd2702b636227fdc07b03160ca47fd813ca05306bc326c07b0cc6197c39987510cf219348144e8b9f9a3a2a6d2c12f1b49190e33b874b0c864002827c0451e6141361068edca097083471450018316017c1839000a0930b940f4504780f205540b7813d01c635d21f1c06907c53fee11786519ff61942356c70d0d59411610690448cd319a43a586a8a08b084465950439dda083c65f5041a082372c1818eb8a0830c1c1808dda8da31ac4368503f8c3e192e3a7864a82270384089503d8bea06ca81dc197019540e60e381ec8ceb19d41174f2781063c9a318c46f0a9502de31880b6a01f017c80740738042006c039503788c6032a81ac46501953f667ec80928c7b1ccc31e50218d6e185235dcfbd0d7118be3a087208c5702dc317874b0d7618ac3a7861507d2408481246c98ea21b22819c083051a032a205c0850815001e02d80068c1702dc3058114800f01c400383d0881f0214207503180ce0a3c065502f87d612227f0c18b00f23f82816c05b204140ae1b7834c9fc303941838fe0a05308bc007813ca04f00cc0495023889a016c1c79022a04b016c811c3e907a5408600380708c6b18d405b501f80b6045280ec11d0631406e1a281aea033186437047538c5602da3a0c7530e82175280bc5c5057d40562fb81b0891f141c247501386de0afa355c7330d55404613285c50575403e072818900f60ca4183813d20024036344864e9f6f004c05b8fb70bfd19ee386867a9f77020c7dd500b8192126235ac74b0d6940260e482708d831ac436050078b7a0afa7eccfd9016d18b631680b69f730ca405b8fb9027918e601a805b01aa055c038863901f5401602d80cd011e01c4801c6190c454006072811284530ca41144fff894613d42634fa580ce3e927fec07b04513fee39986789ff31b9c35886289fef19ec38686269feb099415c4fdf80fe09947ef460d8c1a1b9a7f9c28f03fd3fc6348866f8e7a19ba7f7c12307013e961478fa49fdb1a2433b4feb82460c62319c633016d1bae3a986ea9fd30b1c1764fe7858e0cb27f2c2c705d518e631c87510c2d3f8e1158675816e3edc33a46738e9e19ca30cc74b0c313f8602e80b70c16046234dc7550d3518863a886209f5b17547d687129fbf013c0504fdd8ea219d27edc18102b202dc0488fd98c561d3c30f4fd780fe01140504fd5808a011c0bd460d816e183431a4fd38c5e02da7e8c74b0d753f3e1c784b707ad182602e86089f9b012479842af855e02da7e5c05d02253f260428fc788c2032a7e2c60b016d182630480b68d131d2c321460b8c861d2c31746098c1218c2157c633055e182c3444fa980fe05bc7d4463f8e9e18fa2fec05d0bf93f0e39986509f8306ec1c3464586de06ba304c6090c8a044a7dfc18902253ef63a8864c9f77072412246b78e9e1ada7dcc64d1f6f1d443164fb58cba06c27d5c36f0c0b112c0d78601816e3eac32e414f8102053a2fec0e5016e18ac316862f0bfa1804302865d0c9a190c0d8813f09ea04527d9c63f0e9e18527d8c1af01f6197c7d7c7510c713eb63aa873e83e7020c0f94f4b810a3d2a335c60b0cd507ce14b824083d707ac00d81f282a7020407681529f571d3c3154fa9809a02827d3c06705363e960e381fe8e77019c14d81c70401183e307873a9f47012c7984fa18102054a34cc5990bd9184630886989f233e4434d41d383a2074c2ee4f9f8276057a346c7530d193e762ef83cb09753e6e16882f69f333d3c0184f97855a28327cac1091f270b4c17b4f918eaa1a2a7c7c4a109593e3627585e68e871d0c2ea46ed8e9a1bb237fc6ff0eaa1952309c6130dfe13127c5c4c71f130cb47c3c7050e221a827c2c6e91f071d5437f4f81898e3dfe2ea87010e9a1d0a7bec4bb1ef71ba437ac7550de93de619e833f05be08fa7b8cf710bb93dde32b868f8e9a1a3a7bac2b501953dce2dc85e69ee300ac01685229edf075c14c823e9edb0a5c11e4f6b852a08fa7b4c57509d6100c21f4f67893e12aa7b2c019005a0eea7b1c1cb03920d027b0c33d0682020c0e48297047d3d7e2378f449e6b0e6479a4f5d810a11a41cc840e9eb711bc0d285028d0f09f4157834b0d0e1a963a786a49eb31af47abc7330c893d5629f85dc9ea70b4c17a4f51817a030c0184f4f839607342ee4f4d80d211a41ed4f4b88d6103a7a4c0eb09513d1e2328f458336140a7a1c44d09193d060168395072e043417985dc8e131d3c3844f3f8afa179a79ec46509313cee15f8f39818a06f279bc10503ca00c279ac08508d2101a1eec06907220f72799c46309313cc603180729e5f118c1ed4f2d8afa3cae27785e69e531574793c29904813c960e7823c8e2b1d4c38a4f2381ea0532790c4f51e3f128c26243ed88fe0fb278ec1f90646086a1f6c3cb07d9) (q (ReplayFast.packedGroup 6 0x23c311861f0d1219cc116832706da0bf47df812b1b951cce0aa81591e8238fa353c2851fa51a960588c9b08f634fc06680331d42382c1748ec105060ca4352902720ba399430f8615011e0244038824708221a9c6ca87331d9e3b1c71f902906de0ae406484929d8f02c464d8ea11d820a0c23d8d3f019a1a948138e650066382c82e861500e2187c048808f048e1a9c6ca87331d9e10440c5805b00f20ba424980c908960ae405b86ab21691cce02983eb20c23b1a353d05d0c6e038c79b80fb01fa06fc17283ad03d2015c76346a59c163b040c58ea106520a0c0588c9b08f634fc066803300b601e417486a500e242c473290b30d4e0ae4123822d1fba19ec316862708961ccc208847909263b3a353ce0b1a7e056c6ca805302b238fc7508ec106520a0c85a86a71fba08bc11681bf048e07b2352c1591c7e056c6ca8ec106520a0c30a86730d4a08b412390b3057242d61b7905f02464102859c2930bd911ee0588c9b05d211ec14890b11cca429e7ef804f214d11ee7058ea108f638fc76090b30162326c06a87311d71428e2e2849888f742cc17480b119363a8470590b502de05c46ca803508f63b04148837d21460ae223dc0e308f542ce17480b11936055485950b58162326c17490b39fbe3994858c2171d7141a60d3836ca0bb0ca4141864b0ce6407c007822e8c9f0df41488fdf009e09940b880a51dda0af223dc74d203e06fc0e1864f1cca18ec027847aa03f0ca40c5813c9e830df47ec40b185d23a848278d3f1c1602c471f818102b23ae406787311d820a447a09068a027188c312863b0cc603ec19281ae9e83033c01e824d204e023c14286251da6198c2de9013035d1cc6141832906e240a2058cd3f1d4204bc6ca803b02b63ae482e8ec105220df415c82bf048e16bc0948dcb203e188c398808f015e02c40698ecf0b7e3d0280fc0e30c761a2480f505d82b600ec07182830652062c79b813d037e070c32786531cca18ec33d804901f6417411650af8af609ca1a9c353019542b6133856f0bb2073417b81eea1570a44854c1a72069429e13282bb014a42962bc8f2aa14709a42f350a18a3215ba814c181205141261c583d08b2b16540654eed8af2179a23dc0fb04ca4122174c47b1d5a3bb41749044a13f06c404890538c42197a174c47b1d5a3bb41048fcd1cf5010602082e901f541367fd83be88f7414c23d904ca13b0c147df509b9f9a39c2846c3110bb9412e04780fb208718ec311447ba0a6412c82981c504f64234125822b0cf6189c33c866301a201ec02f9043030205640d88633035e02542258377082211ec84cc4931e21425e80c8488a12b04a46da508da0a642341068d56a1270494828508da0a6413c107908ca1230e44847c46f07b542361068cbea04f0934813507ba0f603ea812c033019a4092845c2c7065542262d7854ea10f106404850858bee06ba009c1151eae004a841d07f093142062318492a0ff17042f3507d82e610dc0514f4f9e9e07b283dc63f0c6d046625b8118a0ef1b1c7da500d8d46175227cc4f909ee0454806813ea087414c10690771c9e08340e2907b025e410a83dc2791aae368412580d102b600ec81250799f9a34da83bc20d209e410a328c13d0ca208ba83ac6070d1541ce1b6829f0bd541c621c80a4a0d730cc82d906b188941be01d815b011d41ae01d808ea0a741ac82946fd8dfa1d12836c4370bcd41ae75c821320d33f34732506781ca0604311861f0c4a1a2432586631f9604f40d782fd064e0dbc1b6506587220ef2831c6110ba941861f48ecb206f0e441df502f8aee09c2813c03d038640960478ff70455407e7df832101f540160b885e69ff70e5c1ca85dc9fc3013c135843d01493f6e13585e69fb306640de4fcf82aa06f27a0c58b1da53cde0ad875781c61d321a4c6790d560d222fec18d0bf91d5603b8fd88ea7033c7ed475180aa3d023a7c10b1e6d1d361418ffa845301ec114474b81b240ba247c451091d1d261438fe08e8f115c7e7463981c618e23a1c0772009044e0c181128e7b01a481b47378306407a39ac44f20491cce03b902680e3016c038413d80f204f2049c0770125025e03b8096845701ec115413f80f204fa0a1c07902850f4e03083d2811f01dc04743f980fa0fe21e8c06107a10f5e03083d687ab01841ea414180f205020fdc05f03f5046602e8118822b017408a411780ba045a1fbc07d07ed024603b8090812b01dc04a422f80f608ba116c07b04591c5e3a687428df31d3437c47118e9a1c5a301c74b0c0518ee3a5863a8d8f1d3c3a945fb8e9e17ea359c74f0d8d1a8e35986a28d2b1acc34a46858d661a12338c6b30ce1196e359865a8e0b1c4438246fd8e221bf2378c7110de11b6638886d88d8b1c4436246598e221962395c73d0e551c8e39e87228daf1cf436b46c38e7a1b0a38cc73d0e31181e3aa86068e4f1d54393471f8eaa1c7a358c6b10e6d1c3e358870e8dcf1ac4373470d8e1a1cd2385c7330e15198e39986628bff1d442ff45f98eae17e22eac7490ba91d163a385d48e7f1d142ea46078e7e1752009c6070025180e30180128bff17fc00945fb8bf6004a82fc32903160a0c1a44fbf81ca01747df5059830241627f9c0671fe53dbe0418f6e9ed7020c7b54f6d81063db2797c0691e5d101e0428406815301fc05440a580fe) (ReplayFast.packedGroup 6 0x198415d86190b8a01c4788847d08f2427a66fc4510d8d31a61c88f2e8d5b01940d180ca8cd70a441058211214e3a0a0b7c04102de02c432fc2111c51181601983eb083201c41bad003012105be02080b1042205bc0c58efa82df010405882111df60ba40588041041608440b78281038a01ec02f8329045e19dc33c8fdd0cf618647e186630c5a189c22583750c0a407c00180711aae393c04881b1082211fc84c46059aae0564727437581620a040e28329045e19dc344900105d20104105821102de0dd409182111bb50dd61ba8d5682df3bec14081c500f6017c194822f0cee19e47ee86190d123f0c331862d200218140b7865f203e000c07180710cd60134356836f18d23f7c132817305823bb40524c69889638ec0d8847d21463a5a356c3292052393a335cd891b2206bc0d8826506de11f416085c51b59197e0aa865e82df0194225807f032e032c149865f02aa05c480f80e302de112c6d78453210636b232fcfdf1d0518161948dc51fbe09940aa9047203e36f400181af036201c41b7847d058217146f544f98aea15ba1bacf371b41010605882e900820dd41e6c3cd18d113de2d285ea86eb0a4414081c500f6017c1ba84f918b201940d18cbf0cd631e40c0820919161814619815909ee06bc1b782b9057e091c2de85c50456337c66d8fdd08a618b227bc07b0cbe19747ee84f70d8d181603f8ff51fbe032c1b781550c0919ae1ba81c5050213e462c8cbf05220df433582b9048e08ac33d8627024641aa335c64f0412322a27cc2910502071403d805f031232fc84e86411eae3f7405b84f78456091c15d85bd0b8a337c2298cda86eb0a4414086ad1afe0dd427b9027024a13e40c085fd9f9a38ea27cc281204e3f34140807b00be38ec7418d9101c600ec809808f048e0aec15c85bd0b8a0dbc74d8e97035e114c30044f7810e424a1bacd7f05020dd4335902709ee069c27c8fcd1b8913e67e680e5050201ec71d8e831d3242742fe84f90c7e3ed227bcd7f0cd6018c27b8645802e3cc227bc37505220a040e2807b00be032c22586c70c5a19747ee822f04560c9c12384f7057219146de466b810e19ac8284d7f82520df41488281038a04bc15c8247045619dc33d86890c4e41bc6bacd75213a368266ec5730e63164c2b646ada09e19966ab820920f113de140807b00be032c2258fd30d123efc84e82fd1c9e032c7d5836c86eb06040c48dbc828306641be8291050207140c480e50ca20c9c1b682fd1f7e190415c8fdd048e08aa020c0b105020ba40a08e2f18d201046fc81850cca346c1ba8db509ee05740928d7e86eb199468d80411bf2061402f83070cd635fc0ae81130c7e19741ba81ae8cd7011c7984665808237e40c282810e62055427bce2906e20c040d786650d5a0d321e6c4f719b9010633583cd212a38a4180816f1afe05540c780e11f9619047d7804119bb3f34701466b8e620f3668d9095060e063c1e6812f1afd0f3614081c500f6017c01d80e11f9619043238f570bfe19ac05b838903f6112c1e6852f07c638ca398cfdf1c0613de1048e28828302c4140814109ee33543988cc718f20ca41ba90288e630a048138e8b038a3cdc807873099ab021c14081c502b2414463c8e55065208bc33b8689200204946de44f7838a19cc27b8cc71e6e403c76044f78502409c27b8e8a8e670a4c76344f7838a3cdc80784f68ce7021c14081c502b61934663905b065208bc33b86892002048c62c464d9b4a0a040e28329045e19dc344900109ef04a40978d74828302c414081c500f6017c17486731bbe36543998cc7186631e4194900f00fe19341178c59036219e47ee80651f8618b40a0844b098213dc66e81a51eb6032c66a829308ba337a398cecb024a36243988da09d9736f43988dda9bbf19cc05881c51bbe331c3a6900f01c63b0662c81231889377e3398733816207148278d5d0e9a403c0718d0b024a33e2352c1c50e9a403c07181291ae919ce17480b10502071403d805f02aa19cc6ef8d950e66331c6198c79065201fc3528157045e09a462286771fba0134344862d014640042258c5900ca032c0d28cdd08a241b466d4ddf8ce605540588281038a01ec02f8ddf198e30cc194818b00fe08bc33b8fdd0d1218b4800844b18b238fe032903a9bbf02c414081c505d2377c6ae8329045e19dc34490010252342a6efc281038a3f7c7eb8247045619dc34481291b97372c8008dc50412376a6e5cddf213a3bea339c15501620ba4339873318663f7c23d47338502071482787331ab936560c581811ca91cce8288329024a08bc3218d0a8d4b05547eb80a118f201340ab8c448ce70ba479c8281038a0dbc15886731aba0d266ab832903160c041a4822e8ce73f7c7eb847b9916082465f40b185d2382c75080b1193611ec69f86a5052219cc71f8ec11b2a3a841748e0b0162326c23d8d3f0d4a19cc71f8ec103021ccc14880cd0066016c03c90071da60ae41239025011e003c30f864b0d8e04fc22f845d09823b4476581a71eb6419c6e54ec183021ccc14880cd0066016c03c836f035e198432f86630c321884038808f0122091c76080b7050a3b4c763c5bd05753b06208844b08f23b3c2e284948ce70ba475080b108f634fc352837d052219cc6cac285200e3b4a339ce0b19361ccc066819906fa0a4401982b9048e))) (q (q (ReplayFast.packedGroup 6 0x1a54379505b837605e282bcfcd05f537be27984c69aef01fc0408def1aee057468850538af609c2828c72b0d3d411e0ef8dcaa08302ec15d48e58276239281dc22711f11cc604280830e6140a603f80811be634540ae8d78a04f07142fd50258de212b2809c1bb070134760ae81571a39404605c80250241403e2c985c6a00f02e40de4feb852a073c10041e9838e3fcc14782b903d20df41688feb05ed400e1478fce9fef014405245c98b92173c25d4ff58d360caa7f6c1d503ae17727e7c1c704013f1603e84570d8d3ee612e80a49f6b067c19b814a9f5706640654fa98336032a7c8c47107c13d6e146825b1e83072411e4f3783323b2a789c19905220df41b64d9d8a2214aa448c057209921766ce885d076222426cec3b3075a21d26cdc415082633d26cbcd9b1b3a154c6cb45fd8bfa0f4277dc5710aea101a186c4710bd50c2618485cd06193b9e019841501213b4e26183f69da3092c0478ff71ff93b2e148836c9d8f154c2c54ec181060a5c0654e9b89da05ea74cc0e101ca339221cc439014a15ec24b4e9781e63e82305c05d0c153a2e02b80308cd3146c2ee41fb8506071418381fb0cd20d3272ac0c91c9f01cc1004e43833a03b40904e3b88de0f826d0c4691b4138ce0c18fc5022d37ae0cf8337052e0db26f2c2690149377e1a782d90675376e38c8dcb8a1e149a6e2c49f095936f638f87129b6b042417b4daf81ce052a6d2c5730bcd36861cc83e29b2b15ec2a748e38a4a1c4439443c391c6107a1dcc3b9003a0f0a6c8c2c51b131a541754d7585a60d026b2c6eb0e2a14942e784aa9ac71bb42554d5d85a20be2663c7270cf9243e7c88fe8921b08e41a0490189d6100c27048f189da22ea471c7270da522ee0a484e291330acc065487b8b3e032a197c32f11e1214607c816290531a1412b475d8d361952382c2390ad5132611c833a883b0adc2e3432f8eba01d403c807d00f617cc2fb890f10a2107448685930bd617b42798343034e0d541ad8829065e1a8438284c911c613fc065441d90f610742f34777858e0cc220ec9010e5a1c1403c807d11761d5c47184ed09d61ddc20e88989203349c480441d80f201f403b872f0e5a196c36c81610a16107243dc07d00ee17cc4878cc70af21cb444c86d9083a11fc43d4d5180fa01dc6854d2780fa01ec62c4d0b890a107266ac07900ee06b40b04cc780fa01ec2b98901121a31662888558988b15ec2f347578942132a3a6c07d08b21b1a352c07f019519e627584e68ceb0e441ed462f8c5e14da339c1af20a6023a332c0510145197e06c80cd01ae3542328c63f0c3d193e0ae808e8c9b14642b4462780720f9c1e985fda04201c223ecd650a66358a23dc04501450f360ce80ed02950ea626d8f22873b023c82981b0873703cc169814a86e3063c1838fca869307ac0f682d505ed0ba678883051bd508be0a5814f01ea13820b7c52120ad04be27780a482470e741cd85dc816301ec1418fb8812f01ec14183290ce9010617480b10082025c0978ca901aa03640668e431dce352410581231ce104be058816f012f02c404b865f0082025c06680b1025e08446ab412f8082025c06a80b105d204bc10582111c9e3ea41328e82825f010404b80d901aa02c4174812f04160844727829106fa405c23e41419ff60eea097c0970162071402080ad015e0ba410582111df63684741832901c63f7c0aa865082473f7c02783712009025e05883cd008202c417481230522025c1178349025e05021b8c26920e1025e148822f012e0d2661980d3019e336c63c837d202d025e04b81418282033c33241419c9e08242fe409782520df414881c5015602bc02f82b9048e08ac33b867b0c761a243138d7501c60d240ad803b028203f4301809707523e8c6f243499a1642746ab422f8522413c1178c7901ba336c65f82092022322a117c64f08f5049638b87010989048e02080b10d4a0d24091822f1b12049461980cf18f108be09186a50162071402080af06e2331c63c8329045e19e43558c45197d0dc60268f30824b07140578329201e08bc33c86ab024a36f48208ddb06e2417a091c6a501620104057812f024631621a4c6a501ee02c40e28041015e0ba43268cd50ce6349c6ae81ab069119ce17480b100821a940aa8fdf08f602bc07b864d19aa05540928d948c9b0554339864d1866369462c46a58162071402080af05d236443ab86a5209e1d32622c3710602417a3a6cc4501c61d346c4cd5d019e3952622cd89019e33e2352c0b1038a0ba402080af1b221d5c3528efb04123a2a3abccc70eae31126c8c1551b5e41447ef8d9102ae38ec1048e4e9b2336441048da09b5f05543398d951b4a04a46194da59fbe04a423d4d95838a31646ca81c51fbe3f5c123822b0cee1a246e54d959aba36546854c59838a331c62c8d95865240047f6822e9aff16742f5447985220ae2020c479008202c41088edc8cd70b4417a4479808232a4058816f9dba082484d404181620ba4020816f0cbe0a4414081c508f205fc0c0820b042219ac7278d5706fa0ae41238fcf204919ae741864f1c9d11f63278e9688f30a040e2805f0cd608446ab829100f611e431980b70cf6198c115824705720dbc1be8e4f02b206ba23cc29108f20afc2e285bd1e22114c789447980660a441b7837d1c9e056481281af048e) (ReplayFast.packedGroup 6 0x194e0e981fe800b0ca41258005027a000c0078806800b194c7e1867b0c4a08a4002808e9017130c0a1480784f23b423ffc3a10bb91fbe2ee87e788da15841d084088f831cac2aa47bd8e561c0a3d9c7270d151ea60338201004e032a3d0c2cb02763e023cfc5110a262f4a3cdc6ff02c116662cc85ea8f2f0ec43cac5110a4917362e585cd20c11e3e1ac85ee8f1706647604785876235923c0c50f0a4a106c3bcc6d90e351dc628888e30aa91dbe0ef82a704b11d96042808321411d7e7838cc507ce3c3a398cc951d6a0f9c75b45f9811241c42a743c79d3e3ae42a98ebe8447144429382219b121c72044c0890f0a1f9c05e808500fe01d401480170106009c04083c7044217e441587312136209c0f6881307c63cc441681df03f239947318d2b1cba37f463f84550796088c0c480e5019a182a398c5f91056209c41787850176005c01382bb03da0aa40ef81f91cbd17e64118785017a02ec00b80270a9a204c41782bb0932209c0f682a903be121c73e42218112207404488230fce178c11081bb00fe02040ba817901ee13b440c8821093e371427a86e90dea12f2110c0890eca1f9c2f183c70f0a404440c849f044203dc0988dc50dd20e1c37a84bd09e61cc2110c07f010617e409a82211ad6338c6b88d6d0602092c6b9837d1add088641180bd0172021403f808101f21ecc17b85db0ebe02340ad88150cf2208428184f504411d7e6838d05042230822fcc07f0102340c3af44978a3216842b843c9868617b2174cec91bce0c14781422583be14b2044c089044a02f405c807f01020ba40dd850309da05e2174c8cd0be61de446c422581121dc41748089078e1e0480883c9017a02e404088c70a0608921e4c3c7202201fc01480170f2a22ac4338497111202341d683bb0791125e27585f8879334246a983051a790ba604480bd010a01fc0148017010213cc17484e501161e544668771115613ac1dd84931112219c04683ad08fe3582174c0890f02404417483c9092e231a3afc08100fe34046bb9029060a36c46b34497878e021404080830082130c03f8d0109e600a400b87950ee223540468889077e15d42f5875f08850f264638795078e020c04082270ee204ec7028e13060a36ca174c3c70f02404405e8083079213bc3b7878b092e1e4c174879711ba239c4458227090a374475183051dbd0ba605e8497010a1e7c3cd87a90f1e12141fa82e91d9d1e7e0428083044e1e7c6e78edd060a3a823cfc3f5111e17cc452479391f217cc489478b89e61de62f585bd1f811dbe044909b0edd0f2627985e70eda0f243bac5eb0b42153a3b7c8cd0be623623b6c5b90bd50f262f385f90afd022e042808109da1392044c089017a02e404585030bd606ec3998386811701fc04084ed20b502261e380bd01720224281878120220204045876f116622bc27a8225827608867168db7060a383a045d0110f02022411283c7017a02e428182cb06de021403f849f0792022c3ba88dd027608842f785eb0bf20d0c3af85e5065a110c34e83a51ac5022e05e80b90a0613d42f5808b0be6239a045c75f010a01fc01480170b5e16e41df844301151d7e05e875b8b7612621e4c5e30596404405d807f010602041e4875f0eb6383c752822704961de4758909b05751d7e24f80850106020425e8db71ba61bdc113824b0e821de46eb850d0e6615c23adc083060a3b841258ef10e631ccc2f543c99ab634341828d42878f02ec01381fe844b02f405c8503059602043cd875f0f261e5c09d84a109ea38b42638db706063e22044c7812022021404083c709ca139c279849d0bb617e4044879b0be61e2a044c5f9017a01fc014801709260eec044876f044a22ca044c5f906de0f243b685f30dd2022437a88a510be15347ce889a8bf302f4042807f0052005c1df8441088e120e2e084988793178c165877510e608841e488f31f3a1bdc3a0850f11d90f2605e808500fe00a400b854d09320efc220422190e61d6c05e808500fe01d40148017010602044478493077602341d68d171ac2351c6848d5f03121134241848104421b1c2fc43c78f02178c165807f0052005c04185e509d60eec1e388730f361dd4459888f075a023424f90992076351a1e3c4eb0052005c1dd80bd092617943c0901100fe17cc3c5808b0ede08964438863011a11fc45b83af1ac1022e01480170776020c0138089114a217c398889503da089c44f4089817a01fc03a8029002e020c013808107b6124c1dd80890ed6023443b81ed0766077c6994089875a11fc7188de71dc63c646b0818901ca01741108225078e0f2404580891f6d1e2e05e80bb0052005c01387930f1e1ea42a6879f078207fc3d083e30f160ecc0fc83cb1d891db624f8dc5095603dc17b87bd01f21db41d6876a8f7b1f041d687bc8f031ffc3fa87810052005c04180270be6202c84d8807044e200c3f783bf03da227e1d881df1cd91cc6398889ea13715cc3984d019a2a34041828d10a1330214041856f11da14341d987458e8a425637884aa9b0713bc2224d799b0635e40ac8cf0a04b409434950938b0217b283cc5271ad31c643484d039ad2055c0ad8d02a0e301fc04182b720a541be16282ec9b6305746d8506b83be239628885268ef323943bc50678a22089c2ab4d699ace338c0ac8d68a0c312b482fc2ed20bb)) (q (ReplayFast.packedGroup 6 0x20d441d8487110e21642a683bf109207bc489884f07620f2c74647598e820f040fd806900ce018c0118015064a1d643fd87f30fee121c404854d100a20041df83cb07621e2666582111d891d661e081fb00ce0194443831b0f9e1f0c3e382c3090e127c3f1854d0faa1f6428786fc8e830f0417f81fb00d2019c01180150646211441a848710b220ec2a6884f077e21241e581f9105512be1d8849f118e3e721e0c2ff11150d1e20883c085ff0bfc07b81fb0e8212bc0118015077e030c05f806900c60d1c2a68881117e241446b847f0762127c45084ad0dde1c6411287a50afa179c275850319a20fa478d434785fe03dc3ac887511fe233c1a388b48eb30bfc09880f70e821d64430888110ca21e43b4849f095a1e24411c6ef0f23077c6ed475985fe04c407b81fb0e8212bc0118015077e01a403180210eb222e445388bf07961da40f6879103be3a341f58c888eb307ec23f83b109661bbc37487190dea1d64407c50f0a491fc624f8f9c8eb323443ac88968ed30adc1c34759893e3e741d881fb08ee030c05f80630a4a1e5c2e4890b07d23da42818cd0895f21bc45888e911f60ec42a688c911de127c7ce8f7b095d1d0617f80f700d2019c2f9886f116223a41d888c9093e12bc37786e90e321bd43cb85251f3a23d428688ef060316842a542ff860207ec011801505fe0efc6214347893e3e747bd8dc485ff0c04033886f10c2219424f8dc50dd21bd42f988810a9a208443c88750fda178428781f9097a181c17f8d92860307ec23b806700ca018c00a8021060204dc0dd834704221d6443787410f720bec10c81ed0be622042bd82b706fe3ac42f485c68eb307ec0348067004600541f483eb077e3b123a0c86101f21da21a3c30103f601a40118015068e15341df85311a0221ba1a3c301068e07ec0348023002a20841df88950a630fa41f58efe868f018c0328137037600d40fd80d900d2019c02c8dc91d6e3af422783e90eb2218403888650ed2208430c849f097203e43f687b902220bdc7c98fd30586176440783471d660c2c2f486970a963afc3a0853110f10c0606180bf00ca018c01180150fe2218409b88650376127c3b480f90f72221c17b82fb0bb60b0c2ec839b10460c041df8cc31976319c281885d02b619e42758c2d085e179a411c0c3017e019c0318015193e318c281815b1852028c05084eb1fb50c0643287ed0bc601a4033806500c60c141808c5d097a21d462986f70bd21d042a5850f10f11fc60318023002a208c3f88d03877e32ea3f8c82300ca018c01180150fe20efc62a47f19046340c0fd80c3017e018c011801510421fc428183bf19a11fc60338063004600543f88305192e3e341dd47f18ff611fc7c687f09a0707ec033806500c633244118cbb18aa325c18288210ff611fc24387f10af2340a411c1fb00d2019c032806307ca32f462b8c99060a208441187f2988701a46218d0587d20fac6d34c4380d2018c620cc4307ca3102681c06500c622fc4048905076232ec1828c549a0317cc4404cc9804600541df4c218de23d9a313c38b0c4d244e3da81e1109123e624c8eae91e708846e548e7858a07842878dcb0bc23eb2241c0c30905238e21885e691b313b42f348d5a0ba3fa2463cf7b095522be107820b1ced22563f681f910f1221e0338065104f0b4418d4823876220020fdc06700ca07ec2f588230eb63c54413831b05a2019c4438ed4911317dc41d41fb818602fc28181fb112a222424c8063198201a478580651bba030402c8023002a083c1058eef1d0a0aec12d8265048e099c76f8d590bce0a0401980cd09d6133c26883bb1e2238ac7818455082e06243aa4889818602fc281889500d2018c0118015004215341df88af03da15ec2f384ed09d6133c24980a31e223c2c6608f031ab211541c78889019a189a457c023002a0efc03188c7111221e445c88ff076232ec1058e7e9113008c00a83bf03f222bc44448c780d2018c65e820b1d0122be29988ae9113019c0328889063a1fb2457c06900ce0194031875f079617a418e87f691570f2c1d88efe913f01a40318cbd1137083c775488990de21e40fc87ed06b2222244ac0c300ce225475d41fb818602fc28181fb112b1264249882d8b823e32415c3b11d8907ee033806503f617b4415882706b20c6c16888871059222e43788898bee20c237ec5df0dfa3e72443c063002a0084104821103de3232416c82d10620c943dc482b8bda01a40338063004600544438ecd193a20ac0338063193a02fc03283230642086410b88310f723abc733835506fa04dc72081091b5e3f7c3b48e0d02b23502443c06500c60c141088c5a904f018c01180150fda1fcc4438801077e08441d88cce83f7019c03285e9063a209c3f687f7110e0304034806500c60834104821119ae316c6648cb5191a0f2c0c787330b7a096c15f8cab06de07ea443c7ed105b01a40338063004600547668c9d10570f9c1df8ec8904f019c4138303060a3b0a413c06700ca37341808de09047019c03285eb0eb63b5478a83051bd91d6e061875a9043019c03283590639001e30d86bd07d2001a0ecc5d70bb6076233bc0d3031a056c2619087207e19da40ec4ed02f9206623883e2902b151c7e748078726101a33bc0e302b604fa115c03d050a070c12686030cee08aa33dc4db1f41) (ReplayFast.packedGroup 6 0x103403b823f03e20a343c18c271a56083c697409384aa19f4049887d081a0f0c208807900ee00bc0e4840908da1e8c68783370be11e8e3c18254881b095433e840d0db21e8c1e18411014a013c03e807b11061e0c738488d8a1206c2441c411014a013c022801b121608fc146878300fa39ec645820f1cc91b6e0a484e4881b095433e80930786104443e8ff7014e029400d801d009e103420480c908c208fc36d479d8bca1cbe0a484e30bb60d0236dc3c300f201ec36d87831bfe39d473981671c6e141c39788ea8f0707840ee879c8db701e403e807700f6107c70b86d30db6052434d86850eee1e0a43ec6d90f47220c1e146d9878601f403b807b0db11dde03c807b0eed024e33e8255078601f403b807b01261b663d1890303c6095c34186d9083e0ebc43e409384aa19f41e18883111a224c04981eb0b8601ec03e8e710786220c2088edb00ee01ec03e8d49014a011410a8ca8812709541e1867d1106242c449888d113a170c0f5807700fa34dc04982071a9d228e23982990195227648583c30822029400d8045009e08fc146807d113a228c645820f1cf5228e103820b196522767328ead042a326a449c2550cfa0f0c441841100f201dc03d846b0812102c017801d07420e6426e8893014a344a449c07900ee242c11f8299014a347c68c8d110a66152c197488d8786220c208857e910701f403b857b0e5b241c693872d0fbf1b6420f83af11051e8e488857b0f4519f612a867d0be61f7a3c1c07700f620943c1882983c6095a3efc3c300fa01dc03d88f70aee1e6447581e304ae1a0c36c841f0e5f0ebc438467d8cfa349c397478d838e07fa33ec3c30e5a1b646a887290e2223ac288867c87870f0c4498579120e1cbe2f988ea878701dc03d83c30fbe1e342bc857512221e9c69381e310521cba3c6c7df00ee01ec451878d0ae6078c44e8257198e349a3efc57b0afa228a1e1c3c3111a15dc2be87df113922363c685750f461f7e69385110e521c4433e467f85b20c5a33ec1e10a4d0f0e03b807b03c6095c33e87271a4e17cc446857511ed095612a867f0fca341c3dd807d00ee15dc2be87d70fbe1efc1d783c31a4d341e154877e8cff15ec3bf87d70ae61f7c69387290e2241aa12ac2550fbe15dc2ba8d070efe1f5c3df867f03be1c44686852c84ab342439786851a121ca438882550efe15f43eb87bf0a221494686c3af0f75095603b807b04a9342669387d69a0f01dc03d85770efe09563eb81df04a9340e2c08d0186b217b2668c28f0409332e38a866c993f00ac00c81ee98f7071c1014c759df615aa62ec5db0635316e7d9807098a70b4c19e4c4388da0a642b285ac9873014c0864c3787663672612ca4d171a03e44b6467b81ea19ea611c1c903d91d5606984530ea9247e28e8030922b0e3420983f69227150c40c490b839e3daa218c4310935137e07a84df1f4124162ba851f080215a247ac8f5122a078448f48f583ba077c497489f8bae074c44dc28f0401218612e805101412016277817c8ebf128425546738076227a2ffc4c10a05120e2c985ea87830574067867285ff3d641eb409380ee01f469f40598952177200fc06310c2007c660889b07ca201200fc0c30926018c43080c309320164616801f084a41fa02cc4370186420a00fc89b00c6218465f845500fa10443af83c11976010c1c5806518a203840338c9501860164049848309320bfc2e2801f195a319c06881890c5907062189082812701dc0338063192a030402c80210d9218842ff88f507f207046528551190a08fc123825b0126034465643c1804600541e088e3077923fe0c884b70229007e00f907e91f70a241408ee491df057447748f580f607142ff48ef819e024233bc0430ced227e0ae909e81fb00ec06780fc8ebf030c477849910c233240fd806900ce01940318059002a30fc65e8c9518a232ec22d8191096e0e2c3ad85c50ebe32b429983d70d82227c616907d20fd23be4308cc900d2018c65e8cbb07ca330246bcc7518f60f9463b489f80ee09ec068863490cb0f9462d48618186227c24c886510c1227e46b83eb10ca227a46bc865199201a477f460d8c1a12320fbc0d503ed2346379869505e1233e61f8d9f07d2368a463c431092507de07281f6917f35a429643c1818610cc1e08494917316842f648b581820afa453ccdb082e30d2450ce5107d23932445ce5707d23962432c023002a0efc1f383e9018601a4432849911152196034806711163ad42e288649137228466480c300d2019c298888b1d6e12642e2889a914301a40318cbc913f01a478541f782b207da44bc6bd1fa23d5c7e9800b02292256386858c8ea701e43a9488b9e1621d61f38f0290cb083c774486180d2019c75b85c5113d07de03b80330122188c30f86890d8e07dc7e540fd82ba03f242ec85d1bee056c692485d82ba055c68c48458876179a00fc4eb003d20ae2018568900b332465d47e3871e0fda00fc0bf003e3cac0a647d983c23f923d2c7a51872307c0ac8c368f4b1e94612815b18bd1e960ae815718451d660f1852c8783008c00a8579077903f6048904301f90bfe144827b198a16f465641fb83f60f0417f806900c6008c00a8759197a0efc298475980c6008c00a83e907ca340a3a0c53119790bfe1e082ff03f601a4011801500421d043ac88450fd2)))) (q (q (q (ReplayFast.packedGroup 6 0x3a8e06384929d43375c11f4e7d8b0238da73dc4730a0539d6235840a9ce70b140ee87109adf13cc6b744d386c6134a738c2a9055a27626edc3551bb5396623584089caf0eb47b34e3789e617aa719c4a107ea0eb423f84ab083638c636b86ee9c5b0aa41294dc78102009c6c44d1f86aa347c2f684730a0602e46e34e178816268e23589a29c1f0a3415d4e0d8102020c19f4dff85be0b840184ddb867e020c6ed4dfd81920aea6fbc355070137b6146823e9b8f06846e34de195ce377e2fa8aa29bb70d547bc833f1baf0a642f64dd38a0611cc2f64dd18192140a6e7c34f0cfd37360ee82ea9b8f03140d38f7889a70b64269833a9b870b641b1833c9b6f0b641b1833a9b6736cc6db83eb07ca32226dbcdc7096e3a4a6d9ce8d096e370a25dc4bb0df31be43804db19ad2372a6d3c5d105dd367e28e85dc9b130d0419e8297047d35ce2ec833a9997332c10d4d7197c6411c4fa4d6785b2177220ec57b083935962fb8a408f2b341c3ca4d37893e349e1d887971a0f425438d492d876624b2054c0a91a6d32a61b380ca98b305b41394c3789422fb61d884aa9417015c1df49f9876635923cec0c90571090e2f2879d0486268e23685ea815302a42f285790bde35fc2f584090fce0e7c271897d866a17724a9c21f18b1250682f84b2925b03e46b58d9c9243359c38d490b85b2377c1a7890b062d246e00d8ff2922f077436a47918f221a42475c49f204902a67c680a88f830b142f086068f3f0b1417544d3921619fa110c68f0dda07c669382ee8153134c68f80a91abe16640f8822113f22fc45688bed169e078c28790790da9088668f8d5f04422d2c4ea8a9d03c61b4e16286d30d221c4619082ea8443357c11085f713ea078c369869115961b56162831f05d51b4e28887190a4d107e162831f03c60baa110c5f717c507c668f8ca90153134c0f88d1f1abe1664054841f0da625f449089a71282268c4b083b303c6143c162831f044214aa369c1f11a3e0fcc369895d122e254c28887108da70fcc6af81f10bee1b5428886d3123a1c460f18c371b621c4a36ac1f113351b4e288891b126e078c162831f1ae20baa20fc1f11a3e24942fb892c83e313b43978d7f048502a668f859909a60fcc36980a903e22d0c4ef8b7116ea0ecc0f1808d0a1e107c3bc852a83e30fcc6af80f90bee305c5e883b3140e023420f86d515ca1a3c47540a989a61b4c07c8d1f1abe0fcc05481f10e22144454d89d3058a078c2f582ef0b021f0434841f183e21c461d987110dde12ca388c7190f2907c62fb85111a3e0fcc4f681e31a0e10242f5839f074216042ee855505861ca434782ee81530fcc2cc8d5f1a3e134c36980f90e221e7c04681551a0e1024017802d003a07c4054810d03ba33a23cfca0b1ae63622388c79f1ae21c426c4c9cb11d6276a388cac311d62cfa369cd1f0b320fcc3698a5b137a2a2c54783b3011a143c20f86d50e221492369c3f31b1214446cf83b31b4e023420f86d31b631c9c6b74da7935e17dc4db4d9f946617dc52a4d89947a17dc540472f89da1cba3ffc39f0ffd35de2a68bae9a0f03246834d51811a107a6a7c69505dd341e15c8d0689af013c05144d3810a354446c84d30bce135c1a082df1a9e35fc2048023003a22640f7826e9a9f031c204801d0146353a6b9c5131ae31a443958d6f8aaa35b62c085ea9ad71c6c38e86950de20bbc2e984b09acf1bc425944d39aa2134a6b1c68f064241ba683c4611a0d35860f08dca8f0311fc3c047ef88c21022269c5ef0bce17ac19984d30fdd357e1b185ee9ab70ecc7b34d519f1a34de69b85ef010a0d941b38d7f0195353e0f782728fa31d843e88cd50f6d1d76428875d0eed342668487569a8f00b42074d43851a09126a0c01d03dd34de0118d369a7b06d40654d378186103a699c6f10e3534be2368299048a00bc2074d2d833a03b40a64d278ba612b2692cf211f0a371268fc3550bdd234619288d1095934661928321155534460dc83809a1f12843ab8f85095534361b385ee9a131bfc4284d0788da171a663c32516e532ce819802101820912654ca350bee2982613c0f91b89290e1d88f66922b24442fa85f7150d244651d89078be6290a481c5f7146d23de1ed854a91df23bc2fb85f5183523be5b585f316ed23ae18f906e9177017471948af8be629a244fc1cf052a091244ec5f3112717dc52148838bee28d2002c27d000908ae03b822a873b033c1ce487d834a0482058c18b0161025e0c580968ce7033c339400781b2001a3c0c3af0f01202e10888ae8fbf063440547a781a6421a327c2911f55181601d864e8507034c3024229850608a2247c0dd091d1d1e03087468e8700cc3a146db89da1b6a3d1c44d12291e0e01d88ee8e5b066c0de411380ba044a36cc2d3067519ee0d0867a8cfb150444f45f182123e6a1d4c1a1075110362b18f6e87870a547924093812615cc33e890704aa0f0c03b807d00f615dc3d381e304ae1f7c34140938cfa095436c809300ee01f439683c281271034049807700fa15ec12a85f103d634da2f8c57b0f05090e2058409005e0e7c45d82428127024c206807700f6095433e887d03d61e0c696409384aa19f443e83c30822024c00d801d047e032420440939e62095433e887d078610442f8802f0126102406482408be3095433e887d1216) (ReplayFast.packedGroup 6 0x863d581fb09e617ac3ad87890f6a0c84034806500c6008c00a8021077e07bc40081e11b651ed619087ec8f131eac4108789064a20c23c4c8210f9e1eac0fd84f30bd61ed4444806700ca1d6c0fd806900c60c9466487b918aa12dc3c447b9876221223dac3210fe6208419288348f571f0c3dc87c70f6a1eac011801503f613cc2f5875b077e1f5229dc1f90a751f56034806700ca018c0fd90b107621f523dac7cf10421ed2475c8eb1fd142b6475906e9fff17dc3e747b58bee1ed2479c1e111e538de09d8ffe91d331140bd48c99d6e12dc75e486f8bb20c6a3fdc2cb068a0c2a3e7c7fb0f9e38dc034806500c6008c00a802103f623a40f788c903c21d6c43783bf1b651fee3fd90ac916308e436c47fb9c6e23a4034806700ca018c0118015110e1fec0fd875b10de0efc46488b1076242c662a8305096e3b1271bce3703f535ce38282391ae51c162bb8704a15b007c43750a79f3607ba003c44f000d3b5e2b98ed69a5f15946974605819e181244bc2df067507de02e81f68e6f096c856444380ba225a220c4430bca11022fec183022900e61f5803900e1000e00383e91eae1cdc00880030bf9428615880caa13317ac14f85eea12b16ac2f6508781f23fa2841d0610bda17bc1c0907d86fe41d61498fa8a0c30d741ad80caa0bf0f0c2a5411b82360c6a82dc5db0631410e09a817c800b0344002503f82ea390c09b459b88c2124a2c8c5910b36091281dc19902e919a6168866884a7089c12947b3844e3b0c3d985569daf16442b5424f9dae39ac1278d449f0302147c05029834e0cf2812c0bb05713fde14682409fe70a34149856a9f830a3411e4fb3818a0ae23d3c03f0f4d3e2624985c69f0b067c7d04f81872600c27bdc1f917c91abe35886ae822b038408a4f6f8922171a7b5c29704893da61cf84069843176c2ec8c209df30a6c1004ef7996a3bdc1f38ef89eb322846394f258a66189a78dc03500e1376e1c88dfe96d7376c5b54f0f83ba086a761c1dd1fc93a962b78597047937fe16a82d700610b6e16d8ea49bb737fc6ed4ea585ba00c2747c4650925313e65884b7189d3a0e14e82009bff08541038c949bcf04cc0ba4d83813e360a6f1c10905f537862ed83169bb73a9c4058cac81d717a40d2831c81d303a407585dc9b3b0a4c15f435383f23aea1a8c35106a5109e21385e69a3f22fc1754c559bce31541f48de29a1f16d43064c21874637fa5fbce6b1d12154c7414bc987220f7a2aac5110aa92dae6428e61041e39da5b2c3630d312d8e1b185ec96a7128424f8b528df3178c59d42598df209625a1c7230df52cee28881e3058a3c6a3b7c76f208d2aae1b38145067929de1d8822494830d94503c59f0bd927f6610869292a7007c418491f8bba245e28d891e922b052419e487b805e07b2395c59d10f51c46359861e88eb16a423a46d58762292a2dcc7150dd6239478784ac84870ecc1d88b8482f705ec6ed81491a3d05ee121817b17fe2d9c2fa8c19214a2f342698ae314062f8c7ca8a81174e0eb47b386f30d2a245a0bdc5f704862d5c2fb82430be62dcc8528b4b02f6343c5af417b848617dc5a585f316e6429459f814909da05ec4a98b2f010e0eb47b38e31084112f625184bc87f71c6c378875e84873e5448a83fb09a6090c5038b6b17ce2f445428ae50766078c36a841f8d221c643ac424384863e541fd891509a6385c2888a41083e07ac1dc8aab0b7226dc4fe89c903c21c422dcc9df0a2216e439583f505863a3c0f18a7695572b0452a81e11df5090e48a824293bf0ecc4ef476f8e3a1a143b74a4193b228ec5aa8b491546078c38844bd897a131a2dccbf71792127c1d985b893bf0ec45be491589de3bb47ca891507f6277c2fa8a0903c6134c6f088ef1d861c445f449df89de3bb47ca891507f627640f184d31bc223bc5aa8b490e230b14288849f0bc63c6a2dcc1df095634cc6ce457f88ca140a1fdcf950afe1c441fd84d30b71184e30987128b7317dc2dc89df168629045b181e31db516e628885b909422aaa2dcc5f716762a845a98a3907660b142f18ea48aff0fec121c14909da179c2bf824309e613fc28081fb02f616e42f683650d492aae2fb8d271da22c92388c3fb0bee2d3c59b89d509a62a747ca8a3503c60b1438886910e3236741d78b2687f717dc2f984ef1dda2d447ca8b5d0be613bc77685f709a62aac48a82c507f62d9425088ef0a22178c3a283b116693c6e303871311c9374e6e985ee883f2f745308bd71596107c25185e3058a41d204dc09b1009107e4fa8b49083e2b2a78cc46f0bd505ee0bd813102f129de53b8a1b14da298452584a30bc60ec43a246c58d8a1c6a787c0f703b60be2750c5110aad1be6342871c87f713bc0a483fb0df2176c750867911e20cfc04284f30a020d940fd80ca9df71b546b488e49d430b7c1998ea09b8f07e429b4d898bda32a623985ee8df313bc1fd8dc71b120d0419e8021052e32a21fdc4ff07f6139225ec6f909793bc623585029dcb11b43ff840e8f7b1ef42aa4ee3805e12a2719c1e30f3d343e59f8b2f1c662dc24a9cb3f08fe2cba395c3f507661d7c68786ef02721cac4a983409dc33e0c3894edd82460f8a76dc3b30ebe3b56699852c9da30ecc3ca4ecf81ee12b220dc48108353b0e5aa85f518053a9624f8744848713b40a4824309c9)) (q (ReplayFast.packedGroup 6 0x339474c88bb80f21822221c443117601ec0068ced07ae14bc7f5478d983e035406281c70f1a20547e78cf70a5e151467f845d0c4e33d402b90a69f97096c15d4c7589b231d487e47b9834604822c8d003069f1614674430f81b2449217fc29b026a339c0c186451f463cc43dc8cf5003633f41c58201096e14bc17f4295a1c233cc09a8ce703060824109864519d633bc7d1829b052a3cc467a859105fa006c1c582010a5e0c3c67d87b919fa12dc17fc2ff022d0c3e33e830f0bba3e8c67a838b05fa0a6c2c8813519ce19140c1806309120f9467c83d30d7a3d5c08b8fcb069e12dc74c90bd057233f40d0846b1131438609a8ce703060184181913d19f6113c1048ceb042633bc7d1828f1e6233d400d838b07ca0804297854507a633fc35e86c105163d5c870913f80163f2a89ece551d1708246754e55826a0d0c72a828f0702405a72ac21319dd366e671831519e5246e89e8cea9137151c72a83e28d73018c0654585842e33c22afcffb1d1512268a084890abe33ba244c4890306246a244c48919fa3e8c6cd8cf501ba06a41c78061089a01f444d83d30d723f4436486e11fa60fe485482770b5e161415f8cff0bd20e0244dc52f1f9a3cc46788ce90036082444d8cea89133e8c6cd80dd089a141c24486e11fa244fa2afc55f1f9a33a28a0c3e5228144fe3da84b7123704b4671459188b6451467e455f842633c226fd13f19d50a5648d8f30839f3fac85f8067051a0c540e784df19c5073e323870d217e3fac29781cf052a0d840d382bf113e33f42d785910aa233fc22f858889bf157c17e834f057e137c0cf914689bf40cc8788d7e869f0bf41ab837d069e339c26f81831d323f2a8a3cfbf19c9451622a844f19f233ec04287b8a28733c410c8c1ea2833e8c67a513f9f9a33a489ec20919e13f9e4878fe69af3032c3958d7f08ca171a4e5c9cb1af136b689e8dad082e33ea89ec419082633e2816c3991e5d1cd68168734a27701340864fa988d63ea236fc4132152154c36f86c907f144e602a810ca153104c854513780fe40bc1394ff99ff2122a89acfeb200609ca763c2851d8d44ce00883d0a2630d040cf833aa25f0684268814ea03703cc0a54f8b82763e2a09ec0e50c46187c31286890c96198c7df901b0279446600d91189f3f06b47cf4e6b844e39aa74dc07f01023a6a896c081010a13ac272807f0052005c79e83bf088142be03f8083215d40be00b802703dd1ef603f8083205d13161fa87bd09891d962bb8764a0a701fc0419052a0ab01fc00b8083004e07bc1364ec39d8641541294d218bd2139242ec85d1a41328605d80b901120db2648cc910aa63282895c159036144a670691209aeb1a6c7f347df810602046ba46bb8e8e1aec3ef50c9805e00b41714cb384e632cc13a4679805a129433c90c909c10ce619c85dc84773d4c7c980530475449e8278136a24b141c0c381b2a2470ff42b45121a0e2022288fc4dd1e8926de54081df136d44760f081dd14051c962e882ea8c231844392511b80ae07bc88cc02f077d408681087b4a22f10a423084949f5b3eb429251158c421e0a889cb8b01f225aa888c4350cc91f0628787c0a21f036401c510d852217b2885c5770a3215aa11dc239047607b26e3c5e11b8d44267f88f0ea0fb0d546c485ef0bda41f46fb51078a3216842b551059e9a152a369c1e10da5440e2a590ff061e1772880c29b1f4e07fc0e882f4a1ff0a6c32950fd873e136420750fb86aa0dfa87cc1d305360c3c0ff50f78b42340287ac2d505e941d62399074a1e716842f546db88061b6a878c47308d61932814c1a1205143be0fc82cb061543b602d805d00c2315a74ec1890302312a74ace9d1d2a114c7494e9d889e117474e50eb80b6035c13c80b682f317940bc50e991120d64873c72b0bd942ae2f590ab0bd943962f282709efb01140524613894214441d9852507ea184a76bcf67093e3df26f9c5191dad272e87289cb02b637ca621c5bd188543960ae89caa1c70a6c0ff50e1830a037431a4ca9995216b286fc29904891fee2f081f90ff537d623183e09b0f41842f74d23875e149268bcd1702b6055c6914d179a2e05746fa4d219a4233da6c2c359070135f6797801d1e6135ee6bd81591b0934866c381591af9272e69081571a2926b64d68a1d03ba272a4d6c1e103be26b286ec55310fd00de01b8070a1b7074c10050d98066023a86bcfed0479201e23584dd100d08be0cf8337045d43562358806a1a713040a650d19fda3db2867c38f08aa0f4a866c03300e103c60788120a1970b2c19650c98342052a863c07b00f2344a862c02f005a0b8c7fd50c382b200f404850c186460c8451d50bf839e0a540ff50bd851e0afa85dc1eb207242e6168805305ed42de2bd826ea16b100c33c50b1853a0812837c0f920dd42a6226848a9ffb37fc018810505ed3fbe1688f9b06b23fbc18c4fe98bae138c27383a11cb13f1e23584069b6715d42f34cc980aa4132444c1b906ae0e12400c0571f011fde7c384c68fe706540408fc68fab06540a54095871e1154030807d031218d431686d11fba18841fb8ffd027602523e3c5790afa0b023e1c1d304051ee603190a88f6b11541c783d08f57038c0c0813e8ca3090411e81d70ad104660c8811882271e0c32881128f13164c2b540218f561e2401083210fed) (ReplayFast.packedGroup 6 0x10dc83f467d866e19ea322c02b003207b212cc2590a4d18d60d386988c5715dc11c82728c030d546c445978b2617b22cac5970b2914961d985248b5b42e43354591843e0caa2c7cd690a51162e0f082228ac715f413a41e985a219ac7cd837f07020c5c02981e889f302147d4443183423bc21eec1a11f410f5615b837e86af03e446a84b2869f15dc11c856e8697100c27c429f8afa360a14ac29f1f550a3e0cf903a850f10a4052801d0fdd073e06e8cde823f11042be8f5d09d61122006c5750c99002e16982f8800f13440a6400380060a548a14003852a307c677800307aa33ac2a385908007000c2e280070931000e0038003001a33b4041800a801b087c0068cf919ee0a5460f8cfb07d2001c00183d519d619f42b190310ae2437467f4039851a3f2a006c00700060214005d03107b9001e67b80070192112c143800b023e405c15f8cfb0b5e003467c846b0bd5003614a8c1f07d200348118fd10dc242a42458cf508220ee2005c3dd06960adc2f280070896032406180bd052a307c00191350a8a33fc0058cfb206a118467e8cf9012e16b40fe803919ce073c1be8ced19e60a142a9858f0d5e0a3a04bd0bf1f4a09ca01cc295183e0354313843119e9002e1a58295183e025c67e8039001633b21a5c295183e0f54675834f056b42ec7d2428781920a1c15d85c30bcd0a1e14a8c1f0bce099c1a740078c0233ac003811f19fe14cc67b828719f617147994287800e18046758295183e0a1c14682b904b60d5a143c00d000e047c67f860119d614cc67b852f1b4233e414a8c1f19da0a1c5e48cf4850f11641f5838d21121b7a08fc5bd1b39001e3008ceb0a5e001c2d785bd0b8a0ad415b8cff19f60a242998cf7001a000c143836f052a307c02d862b1b4211bc67c8cfd00fa047c6798193016e18d435586b10696162c76383270aa23fdc6764007800e0ac6399910d0575001e3008ceb0562191467d8295183e016c3548cf7089e001c67e820b19d2096c676807b0502047c2f746a98a5e000c315846f1ada11c467f462b80d218ac06546458a5e000c27e8cff0a6633dc231873d0c5700a41f146018a5e0a542c88c1e852b3f347988cf119d2007414a8cf711363a2a14ac12d052a338a2d6c1910326366a2c2c3911225158e14e85450f5113f62dd846709310a3e14785c503fe0afc17e902a89c7061c7e244df88d6447a244c0b70e1613f2229c5610887103c20484eb09c50f7667583d599e208241088ce91f9a307a1abc20b19d10d362b185dc861f104479a428788a6117422c8cfb19ee33e4042873c839f002c15d4039807206440c38ce30256339a01cc45d050a01ec0e782870a6600e2143c07b050a1174030800d0c55073e030800d0c6a1b04363861507d214bc39a411f86de00341be8ce7030e18041874097851e0aec227846b000e33e481186bf0e1a002c67682850aa6163a005c25b069d001e2978007183e002c01cc59119d5002e297844f001a0184001853319fe11cc14985ad0bd21544679800b2066032c6768081038a025c672400b850e0194671818f060e22d41b7834d0d521aac344913f016d001e001813519ce19142448cf908d640c435c8ceb052614cc67f400399e2001c67580030072307a001c00b023e33ec0018cf7018e0fac1ea400b823e33ec005844d19f2000c7a68cf68017002c0e740399f9a0824674400b823e33ec006800719d600e403c8001001633940ce819f19c633cc62d837084f717d4247403986ae339c08f8cfb001a000c67b800719d6031c2218cff0a860f7467a84df050e0a0413d8cf319da33bc0d38c4319fa00e46d68507212d137e063800319ee110c67f854307ba33d408f8cfb001a001c675805f02fe3f4c30c80388887047c67d800d000633dc0038ceb00be05fc06382891fa6186401c83d58cea33d21abc11f19f600340038ceb02fe065c0ca819906ae338a006c0d901ba0032001c00319c60f4e0d181a50bdd0c4e1f290488007047c67d844f000e33ac0bf831319ce037400184b719fa069c0d0835799e6339474c8287060e22ea001c11f19f60c4c673844f01ba000c0e74313823e33ec227800719d6137c0ca819b0332307c6728cfd19e6036425b874885ff031c24c411f823e073e60f8fcd19d2001c48d411f800e33ac063820f214633ba08cc5bf0931045e7f68244801b339c09a8c1e800f0034671812d000d003608b800d000d045e06281ff00363cc40034011834217ba006c00d0a5e15142a38cff19ee11747d18cf505fa04d4673801119f63f3467482ff19e63954678401188ba0e2c06e83e508860f4c67986bd033e069c7ab8e99023233f2006c0c51c9d001e0628c1f000e3f3c1a74007983e016c0bf80c50a5e15142a38cff19ee11740038ce3034606740cb8cf319ca339c145807901aa189c316863319ea3f74386858d0b5e00340ff90bf037e33b4114824705520aec677400d817e02e40fe85850626047c2af8ce8800f151467f854719ee11742a08c1f0022001c67e819b0019004660f80c503fe071c1a7400d8f1a339a003ccf7096e33fc297817f018e0bf408b86491eae1b04003874707aa0f5c67d8cf900de0f9c1c4800d0022182467a828b04fe0a142118cf319de33b42048357039e440a1eac4b707a91e3660f878d069d110e0bf828b08ba110c25b8cfd0342))) (q (q (ReplayFast.packedGroup 6 0x3e4c0a7860908b2117c1d341859ab2368c09780ff1f260b9476f818502b638ac32287d4874f3c5426e8f10830b092c0688da300763774070904a82cf03fc02780a0825f368c6ee8e5105ca04bc8938d58825f060c070803b02ba033c07d8fb10c76198480a40ff9f260b946d181551f3603fc17d82f71ca20b5c0b38ddd025e356414f803b019e061477e412fa09e04ba0b3c12f01fe3e4c8278101820205d2097c2fb01fe39447cd815505ca368c660803501aa059c77e8185025e37720c2c18501c203ec7d8863706e618fc77783711f4a3aea0b3c0ff05ee0b5c7c98167053f05d40be84ed1f09059e7cd82fb1f4e3aec6608167041e3bba07fd05701fd059e0278265069105461078eba817f406c0a880bf09d60ffc6ff40ff998203fc7cd812f9c8604ba07fcda3198200d417d8f9b02aa3e4c1728ddd01c203fc0dd80fb1c5618dc31f864b02ce3aec800820f1dfa3cdc77741679f4e42fc77e901f1dbd03fe6d182e5006a055407080fb0c7a186c31d86230c6e016c17b85db05f63e6c7c981671ab201dc0668a51011e024412380ff053e3bbc7818f5b1f4a0e9c76f90271d7504be7cd8f93202201946d18e2b01c601e401a805b05ee0b5c17d81cb02aa0b9407d8637025e033406b8d591dde013c13282b51eb600c475d8edf0712409a097cda305ca00d40aa8e2b01c603ec31e861b1f3601ac17d8071001e04ac81f8177009e04ba14fc1cb00ae07b2080c81d02a503fe07080d1007603ec31b863b0c7e188c047824b1dbe0f0c8688ebb06e23bf2007c2fb001e3f34660400f803e0bdc17d81e71f363e4c8088dff07120b5c17281e5001e368c01a80ff1e160f9c7818f8107723c44208829f079a38ac080839982563942080cda301c6055c43e80fb1e2a18dc359864281ff00d400f8dff07120b5c17288b51c860e64090812b1e0638ac78881a51ca20eb40718f1502ae190c07d863d0d99003e6d18fcd198200d4007810101fe055407080e31bba0f34715400f848e3f3466080350c76188c53e8e51001e3564066808f02aa056c3ea8e2a801f091c7e6800f198129f631d8623048e3f3466086051ab2003e13082651dbe3bbc00f806d041e3aec7d38a4504063bf478b85471e160f9c22e8f031f023c442a9800f0316063c7158e431bb9003e06b805b04f229f467d863d001e03fa45dc78f06b222ea7d5cff10439096615381df04b136c60f08db11eed3ea60f08c1e9a47143c6914f9986d242527bcc7ef0a951bf625184f50df93dde19287d89da741747c74ec78bea2fa2752cb491d3317cc5a84b218bea2c82745c5f5150d39562fb8b9e9ca717dc60549a18bea2682727c69d0dda3e3a6edc5a10c99111e04384469b3700b400e810c82bf421c7bb815e9aeb04ec25087f78fee432a6b2c057206d235646a8f8e9a1b1ba41a18d7499fb0d148654cf38bb233ca0a5d01b1ee2052a517c2c70b1524be540892f035a28f24a7cb15129e03e45174a918bee2dba547d05d05dd2a2e2ed811681df03bc3dc415181e60542542ce0d1ef110ae0c0842a8fc3146467e467999ce1f821ffc3ff0cf11fee19187fa94fb01ec8754a73819e430a002c18b00091f8e22a87e28627113c1894a678afa3e3239ac3150e69296e12e8e0e94a3033486647ab856e42da3c4c1570f551afe2b9878882cb059435f4a2d80ee431a0a9c19d02a528862b98ea483ef060c0fb49bd8a023432218c4dd08611d060298f988857033c89543bd84964362073c051072610ac1de40078342039c0b580068d8b1d04785429b853608121f6c6c507d923a627688e88fc33cb40bd47dd8bc60f2c28781f90a711db65428d65150a1db42f98a908edb2a2c3b687dd0fc241f23b6c54d151e1db42ef8a728edb1f743f0876d144224c668085bd21d11db65398a2d05962a3c287876d12622a144de8c4514a2181c38b86e90e0238dc53e84eb1b36296a528c49f14cd26f6547850f137a07e482387130e3e14e41e58a508edb2a146ed84f314e613d453e876d11b1376e5398ddb06b24294510854d14b6178c5458a8f14a20ebc1e58ed714cd376e1c081b70fba1f848734dad89fe35fa6d3c5b51ca514ee2f183cb0a7536762178e589b37356c5334d838a1e14d2259c0f90965057e07c815e99eb149c6b48cf48233119c08c45ad8b5a3ff26b6c5010bd5347e0658cff89fe13da67ec5a10c9a15c42bb83c28a3b146428e824499f701ec7f14cf980aa0efa67bd0c9024522e61aa88b899eb0b1c1774cf386320c6c14d90da99e317cc4f34cef93a217dc4f34ced8a1e1492675c1e11db507a61ac81e899d322ec2f74ce78aea3caa672c5e1061516462f6856b06861642671cf9b0cd6042c81c4cdf83c61c543468da70a4d1c960f187150d1a1c942934c5b81ba1822121c24317260ebc5e04c43830606c22eac50f0bbe175260fc2c71a3d29162a290b0923716a42f548bb87020dfc83a85ec916b01a46ed489b999e1054666482b810e092c12747ef82460f6a3c6c29b20d11d265268a450766291a224c44909d6103c22047478b26340239ed0730bdd1cd60d1829b06d9190e22b8ed28453071432182288c2343bc3088dc68aaf155c828832a8e1715dc2f346df81ce053235fc0e7032a0532026c04d01451ac62ba882a8b1f07842c782f08d5f100c66e46ab995a3bbc1f58ee88d53) (ReplayFast.packedGroup 6 0x2ab2478c7170c0e1ca43898ea111ca087c11381db0f56278a443c0150b321a640d385731be643c47604555972214441fa85810aaa1ca444388b589462e1a443c8870989228e00a90aa91370b4442785dc8abb15743e7483b802a420a2aec83b0eb615743098808910f1c5c27982cb0f1e2aba2aec55d177217cc5d54881802a22ea309c3f50766184c73e877090f317d4596455d8aba175c2ed884f0a9e43cc2d08ddb0fc201a4091846f11ed21660158ee2909f3da41b884f68e17068c39e455d8aba17942a785191bb63cd4385455d8aba3cd44d1840707421c2c2a7484983c603e467a470b8bba16842a590f90bd915762ae870b0f9f2e142f98b7c8e171c2c3e7883b974a20862f98b9e8f9f125c3ad87cf10132e4c2f98b8a8f9f0ecc3e789eb176e208c3af47cf8ebe1bbc38c880f0be62ea23adcbb30db717cc5d3455d8db617b42ae85e68db70a5c2f3857721ad0af67f982bc86970d2c19b90b4869715d420185e90ad908be48086db0bae13ac201834b045e13920b7c01502dd1cbe6998d5a86a7147c7e3408f828e023a0fdc0150e5e23c411b82ae81870cdc0a740698a3215dc82f857080cf0eb4032c89b185d018e1f38ec88047381c7548d391d5e3ab433b8eb0804338e474385071d09007e6398cc30a0e330200ac01f0042030c03380650f9e17cc00a849903f6208427985090a0a20242f7802306fa36fc1828e4080471f3c2f980150042007c410880903f61414061849900ce019441d8eaf060a375200ac01f0f9e07ec28284f306a601a40318023002a0efc2f5875b0b7a3bdc41dc06700c6086442747ed87ce396a1a9c01f0042019c03187cf0be622040fd882109e614143f6854d0bd621e43ad85bd03f2327410c8eae803f007c01080670f9e07ec2f984f30a0a22042f588210b321d6c3f6835310f1025e1698096906303dc17b43d1889e0f42056c0ad00e103060c381b080433ffc41889530042216406180c100d2019c0328063057e212441d87cf093207ec2438c4f109f083464e48498182008415f883112a6030c03480670422086475583e911f120d61068c82904f312c1f38dba8fd33a0473085331d1100864188953004600542a68849109e20d41df83b1104e1fa44438020904f01a403381f91d8a0f2c41d481d8a320c021e6c3cd1b9e390a3eac3551c1a41f23a6c4f50e93128c7c5418f9f9a063c09b46cd80ae0d22334c5690ade0a6486b4643852e2a2a242c64315fe1214586464388fe121c588463d85960b1c50d46379fd619fa304c3630b2d16b60d385ea89b344744db44a7894e056c0ac8d8a894f000c0ab8d2888bf1d2453183ad14ad106e564831f168d0fbe3428252874f05d40bd8fa084930924698439b896603e4547439980ee01f468d437189b211ac7b4433b9df23a0c2f6432985a20c62187c4a3168d0c1e042827d0b590ad62ee82af894e1294018429d9b4e391213ec39f0cd109e61b982ae84d70df415e4261a0160afa116c1e11a9e1752114c22912be153411689628453255c4aa89510bbe0f2c4ae82290762143c37787190d861c8c29483ef041614e2116c5f312b508a64aa89511486255a0e2c43b0cc9065e1a7846d0e0906161d7841a82cf3a7462f81831891054604188a28287067c19a901a82532e045df83b117a503fe1bf8295070d034628781e10a51025e1aa833a811f040c0ba400f807603441258142800b368c07f8f93012e0f3471580e300f23e6c17d82f720220b5c0028eef1fbe3d6c7d28d591dbe3aec0ad81c500be003c09081a3032e0e047d9400f8076019412381e71bfe0e243018623011e18140668128800b0bec04b8f931f3603fc1e68e2b1b46001477e800f03ce3e9c75d816702a2035c06d8129825233020b3cda3006a3cc46604151848e0b940a18d59041e413c6604129825239420a1c0e302b6412a007c2f7012e001477e85db05f6368c07f8f93079a38ac07182e502ce43446ac8edf0076056c068824b2095001617d8da301fe3e4c04b83cd1c56038c03c82e504fa062c00781671ab200ec0ad80d1000a3b7c1e18f411d760a6402f8f1701f618dc31d864b0d8e1d34311813f08ba3c4404884c1061e3c2a007c2fb01fe3e4c04b8da3001e0f34715818b06860a8407182e5028633040948e51070a055c06d8373128a3ec4194803b1dbe09846ac414385ca18e41cc409781fe3e4c6d18ddd00ba038404b807f030a3bbc7cd82fb05ee013c0b384d70bb2072c16b824704c209ac05f8edf1c5601ec13c8189209e330406b815104520ca475d806718f607fc297829d1e2e15ac0a1862d08ba11647858f4d1e21050e7ee8fbd045a050c2a984c11e223d744008f0b1e06117431341519dfa3e9c0a84195842a33020c2c09701fe3f7c17d412f8bda41d42f7409785f6368c6ac803b025e377407080ff1f260b940c2824705ee0b5c3ea8e2b02b6025c77780d12095025e09780ff1f26061417b82d70faa38ac7cd82471bba099c12d80971dbe3aec0c782291df906166d18d59007604bc6ee80e101fe3e4c17281851dde0ad475d818f1dfa0dc43208faf01f6056c715819507360bda0c7c19906fa0a44413836c830b368c6ac803b00ee37747c982e501a206140e483c31e823db414c8ebb018a09dc77e8f17031e0c1c1d38e2b02b6038483d8fbe874f368c6ee80e101fe)) (q (ReplayFast.packedGroup 6 0x25cc4f584c7177214440f4884914a507a600a84eb1e7e27ac5dc8227110a07a46748abd06860b2c19585251739094e0928371098a057c36d85f309d63cfc12984c78aea3e321fac015024a0dc426284eb1e7e057c67384c7110a2ecc4f58bb919d20d6455e8b9d0596127c2f183f51676294a292c49f0bc64032263c12506e213ac2628f3f19ce057c36d85f304a7005443989e7175614441138ce906860d6455a82cb0656155c34f85b30d02077c12943f58a22127c2f186071bc61c4c0ed88e486e320241fa875b0f9e13cc1d989f90dee131c5ce849f1ab63b443778bb90e321494407850d0b920dc45db44c793f21bdc1d984f30be6131c5cb86ef093e1c647688525101e2eac28685c917520dc62d083c50bda152c88183710fc10fd63ad87cf0aaa0fd45ce45558766127c6ad8ed10dde1c642aa880f0be62ea48798baa8aab3b444078554898f356c1fac5f3172d0c0e53389e682bf057c37c81251b5a00544099082845b086464b415f8aba2c32092c1250606057c85285d50a9a08b41fa8b89171a25945578b8f116a18ba1fac22d024a0c0c0af85d507ea1664263422d845a2c022eac3591a0216f41bf4599a14a15342cc896914922e8c0f080f90a1e33d22ccd0a50baa12842cc862f149e0c8432dc0f911a9175685289350a9a175455c4599924e239c4b744c7802a42945d08877149a309446a832112622ada1fac5791e5616641fa835907aa07a21fac0150a9a17e4674834307ea2acc5d182cb0bc22aec287873f0e32411c25e89e487eb15342bc8f2b07ea2ea455c896f0cb635d21fac4a10a1e131c09d83f50bab2ad425e8ab1138638dc7709046898f143c2bc8f2b126a0b2c2f0873f0e32411c25e891887eb0b2c2f0886a845b0054181815f024a204c5838b030a9a1284584822d144e239c4988a92845b204c2a68b090a1e12844408a930bc212f44e790470e261c6c30386f1058620c47c7415f92aa0c0c3b583f50df226dc250815f165e28c44a8854d01f20b1c598822d1651057e0af85f70a9a12842ea8a4a82bf25b45268ba7027606b4192815e87eb1dac18186f90e5226dc2508953098e2cb44a88b291c6e1c0437683f48cb713d45cd44c78f4204ec25083f51f3619ac37786e90de603dc0ed87191f06196c47284c71f3e1dd45d547a18bee25aa394c54d136e12844a9872916622a644a8862f8a1e0b2c2f081f90f4239f431747298e5217dc5d447298942143c410813b0e520b2c2f0900d19f9208649a82cb0bc2418c3fd477589e6120a3b5c125214a0c0a2eac2c7175217545cb47298bee2ad22eacf770d2a175237ccaef0bee2c122e5d0610b2d12f600a9071056e15e41ea835d20c21cac7b7432d848a437c14b85ec860720242628125065a2e945868bb30942172c4f586f9173a2eb455e84f50bc61ca45298b3b1772339c4b9813b1aea03e425e830311a91ca600a8b0d110a2e94674834306ba35d439489728b9700544428f2d12e62eb45ce8ce909ea0d0c1ac8d7515790cb62628125065a15743ba86f90b96208237cc3591ba6031415d88888b971b6c37c876b059621e42e580f90be63e3c4f388870de51be625084ef202636cc1ac88790ed633c42f98b970df22eaa443c1e31a9d21e62f98a4a8eeb005409284c5065a15740f4808919d20d7436d872910420054674834309421dac43c85cb1aea13cc3ba4879859617cc4b58b971756178c09d851110d71c5c34e90ca8ed717cc55a472989de06ec6da81091d2e05da196c4c5024a157419688211e5a172c09d85f3002a292c88988731f1e343467445cb8be625aa196c125098a1574796859910420054394813b1fde153c2f98873156a33a42e582cb068603dc727832c8e5312842be8f2d0ed625ac44089350596259c2a785e30b9603dc7c78d250dd20fcc3038ddb0a2225c22e5c01519d20bdc17d85db0bb20b540f38ffd20c216a41ec91028b3300545d0887712da2e9c250888119d204ec55b83430fee13d45cc455d8be62c121f7c3ef11c915565dc90f3176d13161fd8b350bee2eb21fdc5f310f10fd67678f9a824b00542ae83fb13c60fd45c18b7b10be2bfc5bc8b7f024a22ec5564125894204942a68b80824b23e428881250bc223c42c085ed068624021fac55d07f6278c2cc8b8916022e345c8851107ea1e3c68084f30b0213142e5855487eb2abc45a83f5024a1ca22ccc0150aba0fec4f18599110e27a44358931110e27a41d98ab30a9a2e8c44d8abb893e2e524f4c3b30c262c2c55d835907aa3b6c0ef89e89617128444d854d176916665d08b07176212841fa859909e635dc2898125098a340c55b45998b321e3c5d78ab7024b144c09249e38b2615cc84d85970bd60d4c427841d08ca20ea1fdc3fb13c529f682381df054e0fbe1f7871c93c72c942fb8b7c909f0a5c328884f21a10fee1fd89548e5315345c741258596178438b81250e5235ba4aacb270bee2e2a1fdc55d12a60fec4aa89b79caa2caa4aac613166617dc5d5489b8a1e0b2c2f08744910f2c0c3098b0a87f70ecc2c98573110e165c2f58343034e0d4c10f829706da0fec44d87130e361a6c378832b0ba612aa44dc3b30a4a203c296850d03c215a444d8a4e87f72c0c58483fb101d254e59789458bee2e9a1a9ccdd06a61afa480c5110e2e1a744788553065523e642f82cb1102) (ReplayFast.packedGroup 6 0x3c524a2c5eb0a7a16a42f7835d22024264088809705ee0bec0c785db05aa239c48b84c7000a20ec0fd90e508fe3cfc4524941826204cc1c381191eb124c62f49102924f3e4c17d886d1fbe272a48fcf3d09fa17aa48cc3b11daa290a48bc4fd0932032423186530a950876336821c8b9f020c03f80bb057e09c2258c5cf09612406041807f04e523e62bd88f1810644da474c5570b8d239e86f86430bd9235665f8cc50aa63292187cb53061d23461a091310dbd22ee1658fac8f3f07843cf48b584e6350c13a48a79e9602a236ccfa7217e1b6244dc1e103be26ba262c48717990b361b084c483f70d54166408b811607ea1dec0cd0779114e23584528743175c1d040c3833e030a135c29104d50ffe27583fe873301e41cc46438666190a077c31101dd18462f08610827b062c09e482b854220aa0e7c187039d114e1cf8c7487430e8422948998b5220ea444c3b1157d221e1d88bf4910b1264220430f861e2d12052c265014921fe34a8e7290f33d9c4c84873858a2a5a343c3730d0d21c60d185ee8d77039435d44d78af6135c3d5400b83ce042c00545b985a616e47c9486d8286067c6d782f6836f0adc0db486b89ae09ba433c0f91281218e2fb8ae290bf04c41c0484f86d64072424c369140d20c615784e09047031415d411d823a0c72410ce590151135e26b8270902712440654809818e06f2400c5010bdd1fde017801d03d91fce82d90da8ca319442b647d582560c6a3e7c36901951496137852504e11e6e00c8099053d1e2e0d380ca8ebf1e3c2398d0082370b7408d472f88e6032a2d5c5ab0b52032a390c49f01f22a3c256470585a23e6c2dcc31905e914ae25187f68a4b013c0f744c585b2068419e44b39d1e171a223c5930b2e0e0c2f543538b2615cc1a9859687eb140c39e43cf8f1e36b428084470e090ed63cd84ca86a7213c1a943b3995217b21d5c7130e4e3a821c1c1a71ba20db2185c37d025d0c26184830b082a104c6a9430b9e0210646ab406580ca229c209841918650c266ac8f11082e3c0a16dc5a90a9d0b361ac8ca10d5d0a3e16c8363155624546e9428d857e09b212cc2db063508fe39e828f0bdd07c686487ee824b175c2ed8f78822304943d08110836f0d547068383036e059632785ec812f0d5470682d3012e314c17a90fb1bee3e4c12d81c9051a06e40b2878b047d044608889548357023412c4111898a04940888b2f059a28c40d58b250cf215344a88b3101f207846e5871b0e3a1bc434a81f083570ecc0d5895109661bbc38c81e10a5617441cd42cd898a0444597812505a620c41668eed0a9a13ac5988b2b1f1e1bbc38c8dcb03b63d4a166c111165e0b344e88b2507662ca43978224859f35a406842cd82222c9409284c5165e2ca418183f4835719e416681ab11b10b3659283b31656184c3af8b330dde095c38c822513a108160ef8151a08e0a9c38e86711e390446092811102a219e42fb8ba71496444c5cb849f03c223420d5c57311d104460a884c5024a3bb427587df0af2153433c81e905a629046e9834306c608144a285f717522e7c5cb8ab5094204445d58593060617ac292850282230c8c0fc85e10a1e25ac438886d0f2a16e41d583b50d2e1c8418583090a72371c16782cd02220f3c2c38fb7035606f471e45258f3a1ca20a8c4c50bee14945d34015802a054215ac01505690abe00a82ae8f4300543ea4307802a0c1a07fc01501fd1d0600a8740825f0054097478b802a347a3bac01520f91dae00a8ce889f3005427c475b802a245a3a7c015123d165600a85948e7f00547e4455f802a157a395c01510010a5600a82948e5300546bc4705802a43a237cc0151b0d1b6e00a90a08d5f005483046a5802a1fca342c0151ff9193e00a872a8c5f005469e4607802a30822e5c0151f010d4600a83508b6700546ff42db802a0b6a2ccc0150f15157600a8ec08ab300543274557802a2262263c0150d49111e00a8f74863300543a740cb802a032a018c0150061095e2c9823904ad0c0e2c987050472176466e8341086217aa12bc3530bd5094e1698363063107a61698367205217ba0afc16f0e09049609281e902be094c6d688631075094e0f4815f024a36b42238257024a0c0c27581e902be094c6d6849f098e1556890883a860707a477681e902be04946d68303088f219c41d4303893e0c0c0f4815f04ae111c263c0151a0216f4874885f1da221fa223c015024a07a40af8dad2242420a181cda503d1095e00a887702be07a40928dad2105057e4aa812504ae254c0af81e9088e0c0c2ab812502be07a44a9825709d6111c2ae8302888f00546d685930b2e17ac28084cf1d82337212bc95302be07a409285550606131c2a68557093e15e42fb8b33166214443ca83a514ce274411381df208e1c4c38e87270d0a156412b83f3088d131e092815f03d2254c2aa84c70605157624f85f7164a3b445994303965a2eac292854d175229f418145258a9a14922aac95303d2049411a854d0a4a15542abc5f7165115566228cef0bee2c9459888231ab514965cb8b7d13be2ea4397880e898f17dc5928b2907eb2ccc24f8ed0846b00542c9909b0d5e0dc46b682351a3d0dc62bc859308061abc32882970b2d0cae6ed85192209094e00a909b1b5a172a0f4c809024a0dc4275815f098a3cfc1fa82531766))))) (q (q (q (ReplayFast.packedGroup 6 0x19ac17a8f5305f6176c16b82d52242042c098885f024e1f0c0188769070e190c0a185bd0b8a02844508067022243b45168389025e0ee41c98411008202540b38f59038631446528cc5185a319c64280e50455070e1058dc11c023a540fb8d3082cf08241088c61190231346468c6d1d2a059c0728281060a316a04ac3491cc238f475f8d3b1b92325474f8eb71c12035412681c3050a02521a4c1fb08960fe43688629069231bc6148c7f14e6318a1a4c2170ced04be15a851080cf228403381108253398469d824d1d3d019e094839300ce14f45fb820b11a9019e4a98067078d04a629e851080cb0444007854d00ca04bc1c3837f02620d2400e83df009e3e6c3c286cd1f2644840dc865f00c6193c0fd83a3089615e4094465f86fe44841c381b90b820e8e1ad872880cb003c2a68064825f003c2a682b7200619141d18f931f3621b4890812e8747003c15b805303da073401782f30746217a094c65f041a083c65e8cc5197630b40948cc08cbf21ec108865f1dd23bac7928ef290f732bc65a8cb1197230ac094c4190a6604a23c9ceeb1dd20f9c656412f825e0e021d1c1fb0bba36b47a44065801e0adc838876903ca079c2bd83d502621a1417b85db0bb2190c62284d7130609c421b842d083a3e441d1400f801e21d47e6800e80c7018c032450987020e1c14882ba856b25bc284400f856a0bec17a81310bb2176c007854f070225c43c9883a8a3721ec1df42b5856a248481b854f077e146c014904d05a21e1444c854a856b0ad4007854f11f6025c3c9876b06b6245c17b80230bb61764044491782620aec1c348fb9f360b4485d812706350ad600781e503ce153c7f7891f0f0a1e4c34282b50ed6146c17b835b06ba176c4b880ca856b079c0f282f3020a04c41c38fdf04ce179c3ad82b490db1ee40c747859f4a3e9c1bf42b5856a13c42208f4d1dca152a3aac7df05a60ad239cc1231ea21fba007c00f0d8b3f3443a400f801e153a2a9c219042e084472f453d80ce14241c989530412322c647855319011426032820906fb322464683e5190d019e4b783930a7901961be8c9c801f142400782fb01ee0bd42ec85db1ea619ac085813110be0e1c14880670a86019415d46779cc60fa47334065823243fc4b8811111320d744a08029010a32cc1df857d0cee25bc03285f3111d019e00782fb00ce217a29ec217042239a472e85531cc9019e17a85d90bb619ac87f897111ee00a435740398422399a007c5090a9e003c7ef80391a220e0442f82f71f36176c2ec8fa5122e17b42a1873303ce04441498581054236240658dd3005244b41df80670be614f4240888e80cf0214461895112de019a29ec5f30b6e23b445987850e7100e601c811086fb325c1f28c988073153c007837d00460bcc07b82911fbe0a840ed82bb04ce079c01c853d0232160482685dd093a16a444c80290cee11243aa87390d8a16da3aac7150dd6239425688b68073003c284837d004604142a7812705e63f7c7f780388d8b1204243888e8cef230c2d889088a632fbc2f98be280730a4415d81e703ca00e47d3824706fa413429884990fde152c3ad8081010a25bc876896b02ce24c44a986c500ca0f9401f88fb0eaa3362298c0bd1ea21d6c091853080470bdc0778136801f14242a7838706fe04c417b864302220e1c09882f706fe3e4c7cd85db0bb202244c1897103ce3e9c436891f001e01fc0518fdb052a10b401182190422259c757402392a608348228cb90aa6328a007c38702620bdc4c1837f0bb617644b8891f05ca439479f80230a860a544b4808512d60194007888f090e2292011d1031e9a139c7af8677043208440118d968cef24c44a986c512aa08348228d9718ca19dc65b498387723cfc4b9c43b21c925c605e897081133e9c1a48089003a25c414a88f692e322642f5846f220525be108806380c60fac1f48ec480c7018c766496d806a00cc001496b985e30d41f28c3092d308641088ef712cf0fac7544965995e0f9465849559852083461549539922326a4a5c0d5036524c66538cd30aa63332493c3eb07ce37a2490c05500ae0bea007ccb518d632ac0078c4690eb04cc17d46c599c2336c2a98caa8a231b142888875198122ee78b8f110aa63b7a450ce3b1f2217aa3cbc71f0dd116c61d889210f2d14267f785088a63152c8818fa50bb60bd2288c53107ca32ea284c5092022049c3b580ef05ed14262a78097022214242d885f31276260c4c4899b1296178c24f8511076222ea2d8c9a5132234dc4c24509822214242d88c03183234dc5f445b18a1204444b285b111420bdc49385db0bb206e479e80050902254c498876b1ba644b444745b18222025c0d48381124e0d7443691010bd23cf4082810b12ce0ee40518955090216c45e68bbd07623c1a4b3c9670a9617643ad8cc900fe0214220496788de0f6c1ff850292cb04442f5889911da22cc69b88cc92ab38ac0ac8d58928301fc44c45098be60444284894111420bdc2ed85d9122e001423f8927037225441bf85e92206254e23783db005220ea4a8c37d0616374c89688a4924f0e044938386914304c40998c731e7a22847289091128b0fac7254941812e06a42858381070e21b488089271e7a04cc6608ebb1c56082c0ac8e851fbe3562284c1110bd625142a1813112820e1c28585090232) (q (ReplayFast.packedGroup 6 0xe6e1d8839b14da277c541439b87620c945b48b5501a234cc52142298222220c440889306e208a4481854d13c60c3e2fb8a3e8453153431b83b10af60784192891916b22bd406882c70e360e6c378822917da236418748839102224c5498a47110621242a683710c6e15ec0f08325169a2bcc28783ed0bbe0b1c59b86fd168e36b429a85810bd6140447448939102224c5138a8f03c22792449c8d50be62a5c5248a5311252a5e5ae832514e923562f988d4948f291c1928b26952729741928b4494a7078448c4a2796da0c9454349dd94c20c945a448d594d20c945a8471f97d217062fa8b4886e30dc41f7c2d119c6245a1b8c881144e1d942a6811106e2294c1928a8314da278c53043718bee220451387650a9a212408881eb13ba0dc41d88919044a28dc5ac871b1ad61bc407c8bed0452127414790d715ea42941dc8b391cda11fc3c082271d220fcc5ad85c10b7619421b8c849169a2d14287904707da0f2c2ef85350e262cdc2c0871f0af217ac2f6853906c60dac1068af311aa0fbc1b88b4e93bb27544ee89e313ad1d9654785f702223a6448c8764951f294c1928a4b14e729b448c8a6094a72cb45a48a4f92322d52524ca53064a2cd2518c1e103be26d225fc5df079612fa513c8811443226c4fcc5f709b127ae2a28d0090df150443747f38fe60c724f4cd8d043230ea2a9c213042e30f2105c20b0aa520d671a821118d9154e2a9883518fd082e1098209042e324a0b7c20b02dd26de3af89b693cf078c29a49e58bea28ea4f1c3b113bd0fb61d783ed1a45026e0dd809a93bf0f2c2ef89b39ece3b5c37784f30e4626cc2f549d19d1a3a441f4837c939f0b641b184c8938702f405c89b78a061e3a4d9c5811b0526261b5881284fb15dc13e864c93073a0c80185c68e771cec18d48e9902623a24bfcc9f1871020e040808300fe05e4139497187620ebc59b496b8b2621ec2cb85eb034e204a08ec36b023919fe1b1867e92d3012c1df4967819e427a4b2cd471f41246e27f891a8137041c04d46b1805e35022ebc35b06ba15ec15b872886a3072419642358aea169c891422f8b2608d435885d7045e165a0cbc4c9032e0d42439c2c710e525564d9904714e1239e0ea88e68f3f0c843cf4953863e1e7a2dcc7df0b7102fe16980be88a7175c22943a188da0e8226bc2b709ad0d2e1ac831680d301a4326422f869608ba05fc081017d25461138ff4869f0d3c0cb8406928b17cc546487f90fe1c721cfc27f1a1d0d261a4839e928343243ff48318b9620c231bc3630c6e36da498c5d719e5147e099851e924f0d542cb49219c62354248bc31b024e0bda47dc85903a51ef615f87bc91af13ac776428d810601fc05d828c8f9f0dac3e748d58a060ae405e8728899f164c2678cdc91330dac2f6488b820a042c01843ab87562392444d1310299169e2d385a50195029602780a4910b17cc569487b8ae6403a438cfed065921b61ad909490bf15dc2d0885f1bb521962bb85a11bb643cc2f6846b06ba140a42fc4cf0bcd1fb63f6897f09462602413c20318f643d23f6c4a1093e261a3e1cdad10750dde0d68922812b191404a41c3838610041bb85108f0b2fa42d88c1a8ecb17cc5ae41c39dee070c4b244c58902131229ac3cb0a6919de2c986770b2d1cde39b85f50bee30621c1c5eb070617b239bcb670be62dca001cd171af6000a0f9cf2703e617b2368c14f0023067c00846cd8bda19de83485ea8cbf3fec02c44cf899e17aa2d9c8710e790d4e2c983530bd5100646b888b07d61fb21f1cda107c600bc20045a3901212622cac121026d15c60918f511db915be6388e4907ce391a28dcc730a36392a29ec8271b7114d628785351b7a149a28fcf7d2085100628f84008113144404480628a370f9c72643e387c620646d080c90ca101060208c72880315cc5108568874700147648211199d0e7e5f183ad17990e2660c83b117d10d261d783b117790c665658ae30b622b92182caeb15da16c4569430180fe021405e8884853337f424c40398532085c01c4299991a082464e428180a6144211ec3e71d25063e7c9818e8457015c28d420b9a0a36a41f38daa83870fac1f48ef482df31046234023805a0efa007c00f20ae008a007c109001d008e011800e82cf13bc1dc4023837604240114143881639d46bf4097812e3252044c30500cf3154493886518ad014e031820d12de32c477b83e5195d003e362800f011215cc02982f505f63d4c2ec82d502620e1c3b485bd1f8215aa029c053037204c46d285731f360bdc7c991210bb216542b4856b00ce3d6c2e340538ae60e1c01187690b7a014c082809598460252044c54f01120bec42f8131070e0a4417a82d50bb23d4c00781431e9a150c2b485710aee08f20a1c08905f6217c17a82d50cd6438c2ec8301001d025e75b83e91d75022604b8088825f222456140e5853208f204ac56b0ada02140b74089812a0394007854f0a320dfc0988f9b05ee176c4b880890b3215dc0f3886b0f7a15bc20085b281cb003c7ad81b902623e6c17b8fa50bb203943998571220a153a072c57703ce1cdc2b5854f010a168c36d4095870e3d6c00783810046153c14882f30a32177415d85190aee1d9418c839f0add008e011838080cf10942cd400f8d8a003a032ce8107d23a12020c9451ca1003e007854d00ca) (ReplayFast.packedGroup 6 0x10c486a8e0909821e240c58e3c891f123c21388071c79108e75d8c9505063ad404b854d17910ef6211859a8067238c6c9815d0a0e00ca0c5c8e31b26056c07186150c2e192c310818b027d06364718d931c12056c64a8eb50506166c75d418b91c6364c0ad818d03163af4759846b0b3215641de48c991c6364c0ae80cf1b92060c46484110f0619cc3128663210923266e4873f1107420474788c88e7f060c4718d9302ba17f432086890c4219843c184111d1e220c75e442b885225b469d86230c4a188403b80cf0d12198c2158e09205a1cfa215c0cf11c6364c0ae8181210a10aa39fc73f034213742bf49d58bfa372239fceb700c2238c6c98ebd0412061c490862d022a09dc6e4819d0e7d25b64718d93082210a43c18d3a9297372407088fe924312dc45146dd826a325222dd10f2032116a060cfa3192900ce0668a510066186c75e866301810ef674f83bd1d4d0dd675f827f1d4d00de52880cd06e900ce06e803314a2185c30d86210cc60244773842b08221b72000c18701ba1b8437180010c32198c5288037129634ec1518e611fbe3a9a471c13311c63ad408889210e6225b475d89c38a9a37d24b6c8e31d6a24843988f331d75238e1dc896d086710cc47149b983d61ea24b6c13312da260e04b811092db015481b492187d604cc64a49038e620442478c5e700a23f8421e8de50f5111b6149846d1c7d23b60698ff90121201e0958dc88e1f0bcc3d447098e1213ea333c70f0cce06c236ece09100e3ae2000c05b0dc21b7430c81cf000201c2474c5850bd523560c188a3825a3722125c2470496308c74f489b8aee43cc88385a121e217b42d6855c8d7f0d8c84942af83b20aba258c4a11a4d0cae2ec859706661afa11dc6f1096107562f585ed2202153c28c832b103a125c1f787ef047607547b648998c322942449c3b10221223626e8fc69107033c446487788ca1e2a353c07b0d4d14960d3855c85bf07e418f8e73054e44220e6c2a903f2442473941978ae608e415b87ab0a4a073416f819690bb0aa442e432b8aee442c85f832a90bb0774761484d860e213242bc9f90f7921365b982a913b520d64b680708fc3018403e84551fa51ef644d8a3d03ba276a361ca450d851ea61058b6a8f4b2dcc4d281ad183109060bd8240859f32fc66184c318cd07c61678f7683db07c41ed404f809e3f6c0f6474b8a863e4222dc44d08261d2a19ac3351d2d109e31f86b7096e116c89988fe884b109421341998332066c2f74785818a0afa3b2c765055a0aa44ea476593f60a9c5a8474985220afa133c26705811cee06487ee892f125c7a6881c8d8717b43c685ea8c6f032415f45bf8b7e228a011c0190045101e3ff84068c630bfc2bf873c8aa70a6c85885ec842f1e9410b83e910b9129e6338e2b07d2389a22fcd55185a0fa46ac41198232228a16ec2dd1ee10fbe239863084133adc22d8ebc83870fbc10481c307e321342fb88ec87df3fbc10480bd017602e40148017038640bc47683bf10ee3cc41ed83ef0a9a17cc48443ef8f52153c10585c505690c1e1538f96841308243a482139f360c1c33542098412070c440854d0e6d0826104821303862204088863707de3cb42a9854f0af623643b284f507e2177c1e58ed7075a117c1928b3e87e31e14544428d800621741f28217894e37ec2538d1d1b01084e10481c30e9222042a6873b07de0a3413e88a11b5a1ef410985570b7a2262109c5530c6e17dc5b7895d147a2bec1e580f9058e371439086ef0426085c3618e490a160fc23dec8490a9a04ac3f9819901950a360e188810e920fbc2a686370eca212413e839b023a374c1a184f50bee257451e828d15f51e161928b6e8ecb2d7c1928a788e93070c44087368e3f395c1d6892084130824088455394c60c945a542098e9222043b281c303d61c7c1f78a3d0aa6153442482a711422a241e582b91cf2085c1048cb11d56413c7f58d4d049a3b623b2c325038607ac38f83ef13b6153442481dd11422dbc1e58765057239e23b2c20d0432398c6448feb209e39bc1258d348e9322042f981c30c6d1cee5268325165d1c7e6638a8c8c6f2a041928b668aa70c944dc43ef94de0c945ab4259809204b412c43c9906a082410b8c6e8737080442c90da86e3154c4f442f982560c720e3c1c713050a36163874884fb2d9431b4227a0d6089c38983ab0d3616041e4908a84530d8c2cb84d2838708a40138017017609f416881c30a9a080418d8127214e0be20e1c27d0be208a400b8029077e02f424c800f07b63cc405d82bf017206f414687bd0222070c41f88391a6e215a146c3ef04fb08a405d8017004e40bc13e828d0a9a3cc4100820b215e4092146c27d045240bc1468a210ec909f6114902f0176005c0138f3104fa1534100820b0b7a340213ec229010a02042a7827d06e223c42f284e71a020d642a28de086e308a400b854f1e6240bc82089eb041509f64e1822884a7077c48c422986e208a47cd866b060e094c7cd866b060e003c0ed870501ee0b44093831b06521c7c1cd85f5175a09f43c2471f801e1c7a1cdca4f16590c1e2a6839a84fb151413e425386e208a4382802f1f3603dc09385f70cd60ca4168831b001e04442f98b5104a616c418387e116ed0e6e093832985a21cec194422991261534114888113ba0e6c52583251659))) (q (q (ReplayFast.packedGroup 6 0x3547e886190d920fdc1d680e380e21ed40358c9481bf0e3420b87830e220fda06dcf2f003a118c21c906d2101035600680011d7200dc22b818700fa018407d862c815f105c3394033801a000475c80811d6a0e344718d93008600dc22b818700fa00cc24d84990822118c75b806101f63f4c34486b5076e0176398812d12422752019c00d11c6364c0408eb50086000475c803708ae061c03e805d1a7602bc0198c9500b63f4c30c807113861cc2057c0d50251017600680811d6a000475c803708ae061c03e88e31b26033c20b805d01b500ce82780e2801b00cc0068c9500d635f475b406b924200da006c06b01020004088873108c60f8405b8543092a3afc00687ef05160a1475986431d3d00ce05788e31b26020475a804300023ae406f8dc902a632540c08eb70e6200ca0c0c27708c63cbc1f080290d5a3acc2a1828b1d7d054e45180df91c6364c2fe8153192a1cfc06f41539eae186c05788e31b26020475a804300d601c43988463093202de2e285bb06e902060d488e301023e8c09b40819f4602dc7048081098234b40a986790936059c83f408182223e8c64a80b71c12035402d80011d7200dc22b8187035201f46348eb703020f2c040862d0c661b2438687e30822126c2d785bb0b1a3afa0c0cfa3016e38240d4808100023ae47d18c9501aa016c01b8457030e01f4244408181da067404088e304ee032c2338ebf04fe0a2c1428ea71d663a7c2e283371f6a296c08040b7992a03544718d9300b606040008eb9006e115c0c3807d09861e247e1864b016e197413b81af06de0a8c80b8ea68303238c6c9815502ba444469d40dba22a18b201bcebd006e044406d800901be025a06dc1111d7a000475c80371d6e1154030807d11c6364c2328493093210440c0873111aa17142dd8ea71d7e036c13f862d0c421e0c06f41819d7a04fe23281c1092500264718d9302ba0022094d04f1929038e09688c91a7500de23783db003a00dc75d90911d6a3cc4069cc95010f0fac088403788de12642a68e3a80033d340008d3b010e38f44718d9302ba00240698eb50086166c208842b192a1cc401b405d80ba02c602d8dc9025a3252022c5651e4d0006000842f085a179a000c0871c7a034c75a88e31b26166c75d80dd0002031c225846b1d7a06240c38507036205540ab847b0146382464a8019221e053430a84c10e1100060c58129192a3df4123847b02aa01142cd8ebb089e018400080871c7a03744718d93086238240bb807901c6060427685030816069c75980b11d3e15947dc8ebf1d4e0a2c2da82788253166c75d844f01a63ad41c580610252000427980871c7a03744718d9300860fcc88786270c2a1adc32583130bbe10c4704807901c606040ab8639027e41642fd8f1f09460b1c28a8f7e8003021c71e859b1d7603740698eb51d7a061c2838189036206cc0aa847b192a0fac000827a8313062c0698eb50cc218648878c951fa23af449083128253034c75a83e50315021e0438d3b02521184214849282533aec0c58807089e04a40698eb5026a325488786150c7e186406c805b11fe3af421884f91c1209dc03c81891fa504a64718d9301c2201a043c0d3026a021c7a68730810f238c0698d93010e38240ad8135192a3ad4021803708220632043c07711c6364c0958dc901c2137c75e819102521a9413b8f4d1d6e082425b80870c1504a60958dc909be3af44718d9301c2034c75a8ebb0252062e7a68eb682530f9422780e791fe12dc32486c12091034e4718d9301ce34ec7a68eb7077a3aec00480d302ba056c71e8e09026a325404b88350c2a04ac6e4842709be3af207ec5a702bd03ee06a80cf192a037e8278d3a810f033436e4033a04201c2004c0091d4e03f464a82830252015c019824b0e8500ce6b28096801303f4141818b010e091c0048097072237f41ed400981fa021c1238c95050604a402b88e31b2603ec0718e09010203846e4800901be062c75d80d3007600dc5288411082a186475c83930b9622340e48ebd1d3e11440198e3d08da09ac75f8eb303261a9a094c0fd03161ea40948087992a238c6c980fb01c237240718e090506062c0438743012e0e441ed8e43025618dc6e78101079904a612380870f52383c09440fd9f460a0a07dc2831d76238c6c9803b01f6325407e8eb9082a00dc04b82c9a12223a207ec0fb1e9a260a07dc283074a3aec4718d93009604d471e812d1b92106475b844f01f63ae41c980fd03060d1c33940fd810a3aec06985071d7a11ac2188e0901fa04f623f811081fb01744718d93007602443a9813d04ee1e2c75940fb889e0174069803b00ee10541c7809101fa188c30f863b0d12180c35980fb0bfa0b241fc84b50972145c3a24419850604d471e812d1b92060c75d88e31b26424475e8f4d0a0e3ae420a867285073aec0698eb505061e9c64a86250cc604d40968e3d1b92142c621418b831616bc75d80d311c6364c01d84191d6e3d3475c8415089a024430f86290d661b9c2468423026a424471e85071d79108e7a68eb91d763ad43d184c108463af4283848f826a38f2211ce3b08de18d428144198b5e3aec4718d930076113c2118eb508320f9447644239f46062e2d78ebb11c6364c01d8c9505063ad42118a51006e185430e8411082a192c3738eb9010a3d3475b848f1d7a) (ReplayFast.packedGroup 6 0x292c54084d914e503760e190c115460c9450d40db8d1e39ca06cc3a90671035e7d58fe48183030457c80d70a9a2c8206bcb05163a2c7c58c80d593c6004a069c1e1054e1c9410e40cf875e078445f879e819b0c840fc800081832c645828013001e28ac5298b1c816f235c45340b188de0c32057cd331a4502b623f84210ef2348a04bd0670ed902562f780ef0bb902065678a651ce627da038c5130f6501ae22f84a702b6233a030c4ed1889017642485790b8e26242f640518bee004a01bc0f9133500d62b9815f012900ce1688f9b19920414109866b03ce07940e18133024e1ce4194831b0222213c2a285110bd6126c533857e8027004c0198a61001e2d241098ec680672f8c0f08013038600cc4fa8037169217d45f4854d17ca01445f3822311ca36c42e9871316263e0c6228dc31abe04e4268803480a3004c01989f5139e36c45894037806e004e565801314c20c84162805117ca23cc5f14013801e004a028cbe3002600cc4fa800f14c201445f385770a322b2c162879f0d1622e42d0869b0b222c4a028c013001e298456586d317c5004e2e08be90a9a2f8c5a48acb006627d45f280510d2e1a344a9801280a32f945f185c117d22d24565803313ea0174009ca6100a2004a02ec03313ea2f943fd8b1306460b140f08efb00ba2f9c1a1832b099101765f28f7b19c901465a48acb18f60c8c7bd8000806f22cc44040359bde2f72019c05100662d2401a87a11626070c123800f14c20b1c6e686910e3243dc01b4051959600d40288be900ba298415483211ce607740e6869117ca19bc3408f0f1c5a07d410f849680bb00cc0078b4880a300cc5a480350e8e2b2c123854d001e2f94530887f1ae100d65f380331692091c0078a6103ba2f8c3698acb1216089c58940338bea2fa4153803315960c8c123854d17c62f947bd81df199635c2019cec700662f9c01a8609162500d676381c3048e00d453082c71b9a1a4438c854d006f35c45f24035854e00cc5f381c30a9a0b445f18be503be411c5c587130e3a1bd43388593043617ac0fa84f30636043c25f8bd680673b1c019854d17c629f45f240339d8e2c4c2a68be517162f8c5eb81df0bbe1afc29a40138a1e3d4c5898b490bea2fa4335857b15960c8c1a286110b0217b436682b3052e09ba004c3711b1e366410a8c3e8003002475d800100260f842a684988013002475a803701a5004e0048eb5006e32540008463010e3aea004c00107220f6c4898f190003002471e812b006e0002006c3371ed500066e48eb700023ae44718d93192a00d4019800d00a21ed2006c0331206238c6c98c95006a00346e480e100023ae475b838f08aa018403e809709fa3afc09f8ebd032223fc00986410c9206fc36486c107f20f5c2a883c70b0e182c06b80cd1d4e34ec12e8dec8067240c64a800d1b92000475c8eb708aa002471e84b71d7a00cc04b83cb1e7a3d1c2d784c109fa02dc3f18ebf112a1b3a019c0091c7a066c4718d93006a000475c8eb7071e115402e8ebb01b201c430a861d0d6e1acc37390cf0fc60fe4019848a80bb3adc0048e3d00023ae47a38e8f098210d43f18d3b11321b2a019c583098239ec75f400d91c6364c6e480e100023ae475b84550822003475d80331d6a00dc39880e71d1e3af2028c6bd0d823d5c30e80ad022900de004848e806737240068ebb08223adc0198d3b018203344718d9301c2000475c845500fa126c74788831d7a064405b860a8067003475d8411001238f4888817120fe126a006c41100023ae40048e3d082a104c69d8eb50cca05c40048e3d026a23c2004c8e31b2600dc0c3800d1d76002406e85071a7600cc75a805d082219940aa81b10cc21a240288eb700d6252a028c00d001234ec0198eb500ba1044028906480bb00340048d3b00ba016c094405d806e003475d850701ba000475c8457030e01f402e81cf0c1a197481e405d80663ad402e8dc9010201ac2c28ebf04fe02c4753406b801a3adc035812d012d01ae0008eb9071e18647e8800d1d7603744718d9307a201ac78d8c94810300340048d3b00663ad4028807f006e3aec28380dd030e13cc0008eb911c6364c33086e1036206cc7a1815502ae0a9405081c51c123a9c12e826501da34b441881d909c1017600680371d76141c06e818700ba3a9c05780b11d7e02043448661207902064718d9301c200cc75a8081006d02c600680091a7600cc75a8051050a3a7c7dc843d108902be4718d9301c200cc75a800d001234ec01b8ebb0a0e03740008eb908ae061c24686e10dca1b8c344870d0cc623fc0d88eb702aa19d45e4886108e214bc75f83c70b1101764718d9301c200cc75a8037001a3aec28380dd00023ae422b818700fa0e7c75f805d091a1b84344808191fe161475b405d91c6364c07080331d6a00dc0068ebb0a0e03740c382a5036616143308eb70d1223fa019c00d001234ec01b8ebb0a0e000475c845b0251003600680811d6a00dc0c380011d72238c6c9803300ba34ec06784170f0602bc311861f09ea1a2427185fd016101760068081006e061c0008eb911c6364c06d8eb701f61f8406a868900b9035600688e31b26020475a8043006e061c0008eb901f61f847e8861901c500ce019800d00023ae40408eb5071a238c6c98043006e115c0c380df1a76036c75b80fb0fc2)) (q (ReplayFast.packedGroup 6 0x100429e849b04c210942b781c50dbe299c0d841c5864e086462f8c7718fa1aec63c41b387de0ea409285e90679067600781a3000e0014029819d0bda1d2c200849b04c218c4533856f036321342f981b1002506760d38f3d06da1cec2004053801e00142f5873d0e960bfc2004041800a153c0e1800f1f26010409b81cd0b65010600781c30346001479c819d1e76168c02940399f460104164800f0066070c0d180050366098416086370f0a00e41dc889114ce0b4c1fa41b3801e00cc0e181a30772082c094c22b112202542be8f3f05a6239c21d82708083003c0944033801e00cc16481290066003c0028063077206cc7fd82d307fe18c47d18f58806700142a7800f000a00cc02081350262168c79c8f930a2206762a186cc808301042a186c50a350106003800f000a17b42f587491e7a0a747284033800e003c00282d1033a392c01983b102a500ce007803307e20752019c2c1109a3912003c00f000a044400381c305a217c40e28063008206747258033076224240ea81cf16e5075616881c31f361c1409981230a35073e16083071c8900ce0e180330eca0b04722419d838604d43ea85a30a8e1442020c0070be2003c00287a50082067460181ad1321067600780070be200143d2804100c6070c08881cf0582067415381df1dd224641c481ad1309073e0198006808307140028111001e2d445ae80411a6e226c5bb41c5800a153a0cec3771411001e00380050222003c0208095038a067402841c58bee300a0cec49f033a07141298c1c838b127c6938736833b28346938a0e812b00142a785a103a901065a88b5d13c2094c5b94007800a0444007800716a22d7424f854f16e6226c6938b7680730f247ac4007801e068c00281110a9e07140038135033204c479d85a310123ce47c983f50d9a299c2a1800b87720a02003c1c5001e00142a7889b0346044400382d31f261f7c7a9800b0b72224407b8133024e04140ed81e50eb6048c18287550a960c8c04488d10b02146c130821f0f4a00e41d58886800f0714002854f1136001c007889b0afa0104827819d04e20d442b1404180820bdc02ac137039a176c2ec80948083003c002857d0b9e299c31881a3021604143ad80410e7a0fbc1fa4041820a003c0d18005022203143c286cd0f52150c0f282f30abe0a02003c0050a9e003c0d1811109360ee402a86c5039a03dc09383050646022402085430f4a17b41218749000d073617b813705ae21f202ac00f0346001408885ef0bd61d242a18054838b36d40848f2d0bb6176416b8177038a04dc43e8094838b05dc1dc8005093636d42ec8f951bc6153c00781a3022206d439e83ef0a06236413385f703830d2400341779b6a0b5c0848f95001e04d482781768367282c67c82fa83630ec401c41af8be62baa0d2c5f315b9068e36186d91ea506760028193857e1d24859418f855a0a9c504417782fa05d411f84ed07b902fe21d8eec80cf267c2fb8960805b257c2fb899c800b00147e688750009001e033802d0d5500162a6800700c6154c00380bf001e00d400380050f51001e2a688a1000d00160028477001e02fc031803510f60ee41158891188a239c4b9406385a233244488d5c806b16f42f682910d99001e2a6800508ee044428881c30aa6003c14082b50b7a170c2f685eb006a069c7658c4504b60b4c7c98007068100d63ce8fb3204a19143fb85030f72063c765810b05e61d042f3803509aa3d82002c0050b7617ac0318e8e807300e4033c067195e08447544067841a08b2031c0050b7617ac2f681a7105a15fa01cc793005b00041078cba800b1534088803902ee38ec00281c30aa61b140c98063034a04840158025003200b4342406380c616bc033896f0502335c63585bd213a3384323845d051214cc44a41938d8a1534088803902ee38ec00281c30aa6390c14082b50b7a170c2f6818f000e179a002c193000905de01c854d022205dc0e180051142064e099851082ef04442a680390bd616f42a988a100ab1b141404039801e01542f780bf02ee1cf40d1803882ef070c1688cc9000902fe16988911ea500e62a680bf0386154c02a85ef001e0ee48528fa300723f6409b403999f21d4401c40bf80aa17ac2de854d000a3bbc0998cc919820b44107817680ab15345e481931e16001467c813300aa0ee46648393198210442bc90a505a202fc7888127026205dc2f38e2b08aa3774728843b03ee35620c9c1c3004621f41dc90a51f4615340e18553001e00e450587510e5a04da0c8c57b21320acc2cf84b2831b2ad4009818b92322b5a0c4c5f301a9061e2f28c58830b268c20441818a1e1e7c0f0907882ef209c000417181f2057e0f082f10b1e08ec349415b83860c8454e41538be6004a09fc92702f504a60cc81bc822b13bc0bb88051c86449a087c1c3083502de05b882081f7070c68c40ed834a03c2073c19f0669038e2b983e281bf254434540d581be035454340df81c6037c3e980e70eda15dc076869f01f62a0c28c888111721684060863d0b2103ee2d7852f0a9d03b654080df01ce1db4076801314ce1c6436a80df01c6203c4328a8281db037c073876d0dae1c642bb8a551502292c0c28d2307e6376c54140e7950229b40098d371495038e51d8e8b01ab03542a68a8281ab292c53680d5150101960328c8481bf) (ReplayFast.packedGroup 6 0x1ec516807502d214046ce90051be2032c327829301fb38441b980fc82d33b948648f4a82c701e403d80e5001a022c07a8a2d02c60a1c70e85e91c42069c4d1800500ea140c27681691fd210bc0659005000e0a446f88e110b6a142c47e416988a601e403d85dd02d206760e18e1282d301ec03c8e2121921e3470288f7065e36842998e1882c7022c00680e501ea17a403d80791c4200140b180930ad5058e03c807b0a3214841978da11c3214cc77c8e0481eb268c0f985650a4a17b2072c08b001a03940f985650bd617b433e90d081cb022c07a89a301ca13740d08e9712ca339c20340e58bde42640cf819d06d9022e002800d0116039c072800d000a01e403e807b1c3607cc14b8163012619420b1c07d00f201ec70d800d01ca3db40e48e0303ae0f0c70581f31e52164c15e816281fb216c2f9884681cb003403c807d00f617b407e8e1b078607cc0728f29081a382c2cb81c9057a380c0b1c2071c4503f6006808b01eb0014073c16d02c5022e03e807700f635241cc81f3011617bc2f6867b1e521034334408b80ee01f403d8d49073237ac0e18d56801b01f403b807b0116068c00680fd02d235241cc85ef0bd642647c280e7005603d41a6824482d3268c07e81a3011605a45168f2d0bde039c203416981fa00340d18d2f0bd503f600681a3011601e403b807b01fa06840d383991a2634bc2f640fd834600340458ef107323e8474b867b00561774281807700fa01ec6a480c908e611bc28e80fd065d003633c808b00ee01f40b4807b1a9208dc11c8399001a051411980751b12032a0b4c1690472068c70b41698346022c51681b302d2385a0d9c0e71346101a0cec07700f6070c6a241698c5635cc45887e70d620d3a0b1c0930bcd03f623e82011a7d022e002819d0116001403c807d01fa236c060801301aa1d5c7c3877681fb058c07e85f7108103f603c807d01fa1d5a0b1c5f7106d03f607e85f70f6d03f638386a30eee027e2fb880c811701d40b1808b02d2027c39b408b813226f446c808b04c613fc19f83650195027e03a809901fa027c03c807d00f6385c70d8263200a06ca07ec90d04720b8419f836701f906ce03c807d00f6385c70d8df904ba388c1bd8833108220dc309885482d30c9c04f8247015602cc03a807900fa01ec2d780610af6064412b8e17200a386c6fc825d1c461ca41b386871c5d058e0b4816d0bce3f6c17d809282c305840b1800f036507064878776836701d40d987cd118a21a4456849f0eea207c3bb869d0dda2fb446f41b380ea06a438386a303821ddc3ba81b2838306a438086ed0f921eec3e284a317da1f5a0d9c1a90e021bb440b881109422fb441241a980f201f43ab8f211151058e0b088db1196128c03a807900fa003c26580d50e0e1a8c3bb8775018105860d9800500ea058c12a88d90ec207043bf888114ce1eb43df81610f421ec20b0c07900fa01dc03d82cb06621a7c35086d70cb2342c0b087e503521da20e0c00504aa23643b0807d0f921f143dd871f0f7e17cc3f2822f0eda34dc3eb41b58a8a3a0a0b1c005012601d446c81630f8617cc3bd416380f201dc0e08163036a195a0e0c07501f21f0c2f988c0836b1bb403c807702c6195434d87770f42205c6e2881a8367001403c807701aa068c3b9801301f2214446586570dda37120d8c07900ee004c07c88510442195a0d1c005033b024c46c419b8bee2f3a00ac2b70af6171c00a84d682ef402413a412996c621c2092c9d106fa0fac11e411f9fca030208ac19b0e5d042e0e581c911123d8a084c41f1c6504160fc89c4812b36540f54063853633441bf405581f2429449f893900aa24d41e583b11365015650e80f91279014e38c80d0809f00641d340418a22044201ccdc306c636dc6af81a1002a17b2003c64f019617b414885c6800b1b1400382d1000a245a019c543211e17aa002c00700c60444002854f05a2213c0e180330352003c0fe85470a8a150428885ed0bd6440c24d857f06c61cd418084a5111604da003c041001e068c00380050a9e044404a805301ee049c08581050072042402a811508ee126c1308a670f523d3c24e81250b02013a08ac0f7001e04541608a670be6004c1a4831905d2120426285b117a1045614087a905e61fba02ac00f03460104002854f00a6042c0828109007204442818f3d00a9042605e875b07dd015600781a3000a03140f487850d9a1d2c140403980a600142a78041001e068c01c8cc9077233e42ec82d305e60fbc1ff87a90f0a0fd2029c041006606a40e64041800a17ac02081e90fbe16ac2a7404f8be6004c25686ef0c1e16dc154818f13b1010600781a3008200142f787490e1e0014007873d05fe17bc3a485eb0e96068c17a804f05020442027c129077101062f780330352003c7c9870b026d00e601981a90be236d4084817700a900ce01985f11f2a04240bb8111007204540e683b900a500e6002854f006617c404a81111b6a0b542ec800f034605dc0848f951bc6001c0da873d1e7a0fbc7a288d909da3a6c133804f0b5623dc2a587f71aca047c01c83a30be60d2201cc487038100ce007803307f6001a019c03303861b1401c82fb0262003c0d183c880731b1401c800f0066070c0d18007000a153c2978041024e042c098810505e606740f487df0eb61d3c0d985eb0e96)))) (q (q (q (ReplayFast.packedGroup 6 0x28c406140b3800a000c5188003000a01444da80811472054406440518222014445080f50aa600140018a3103d6032404080b307963a044f1810e81eb000c00281eb038628c408880510192372c38e869511423f9474083cb00722c5a064c051000a29ec0408003000a2d844ff81e303d60c94061c2a71ced02fe2ef89e6810303ec040819906ba17b42de83848103044407d8051000a000c51889b70aa6030c064859d1346180405980bf0b86194407a871b0e3a1bc434a8a430102297c0668ac8817f02fc1c340f591ca304c8238a00818707ec8948164817f0144002800303d626dc2a987a1026a17e418587a880a3153407d400381f603f425e80fb01ea030c00185930b5a165a001c0fd1e5a045407e800301f602fc07d80f5018606642a68111000a024c02883b1025205c406a412982220ec40028e4b035a05c451c400381f603f479680f5018600440cc80c7022204a408a814700060ec40284147800a15ec7968d9b089216fc4bf8274825303ec07e8f2d01ea030c0088199018e1534088800517923114463802322723e8c10b8115932617dc4ac40c381f603f4796857b0222153408a80c9092235fc4d18d8908de2024394812919ba08d4061825d0bb211046648fa3042e261c4c089e3132d04a607d80fd02220454248857b1e5a20246bf846f13461534049812908823e8c07e8f2d022200140119139029a085c4c389811a6e2662094d04f108a144208ac0cb0aae15ec2cf80070bda0a5c354827081fb03ec07e81990ed2045207ec0fd0229045e08b8859048904862498e8f1afd045607d81150b7617b42f581a70afd045607d854d0222045409080c50b2e095c1b58676822b03ec094909b04ae21ec01a85570386268c08a412981f6153408881218126385c08ac111077203ec2a688a10a22413c1848bc3177622ac5e5410d87963bfa07ec0fb0af60adc83881910e5103ee07e8c0d0bee03ea07ec5f501f7044400280fb14fe2f840f0891917f903ee07d8005031103ee088815303c20ec4296871d0d2a1e7c07d8aa1038600e47d48af681f717cc46e888115bd03d642185f711b9039e53c8ae1019a303a072c55301990366127882b049a39da059cbfb15aa0334535407b838617bc2f6807b0d3204442de85970b3e024c89481150709024e002809280f7001403d8d890bde02cc68885028167039405981b901b202d42a780e5016606e406c816481cb036405981990bda193c03e40d98166070c0128029017202f409083db01b2401c0988e9a81b3005c79880bb0386009c0ff80bd005200940598005037644a40868499022244b41dd808902de1d8c3d780f90fe902d6436891b019502ce002838100fa04442cb86990127024c1908323146e28f451f80ab93c628d2049c1c30116070c192815b153e2aa469b8aa48117001450b8a1d142a278c50f407d800a01ee06e81c300f617cc07d8a2280f7001406e83210646241a03bc125011226b203ac57b11b221aa028c051168d00360068075000a022a03ac161001a02d432b86ed000a1edc41b8c271079003603a800d0bee1e6203ac5f500ea001403b81dd0fc901de002807503ba024a03ac00500fa01dc03d82a704a21a0c32c8074812701dc2a6832f0ede1f5a03ec0b50bee06c203cc4f51e42128c2ef83cb097500360028093001a058403c807d00ee02ac3e687b70ec2035405984a1035a0ed2055c0b50126058406c81c30072039407c80ab0382207a06cc0b50126058407280ab01b2210418f87f881cb22b4009883703521bfc66a40d980f201dc42880ab0cae1fe4347906e815701e403e80771a11022e006816100f201dc3b3808b0f6d024e0498161000a1edc04fc5f701a9024e0b0807900ee02d4049809f106e214407c8d630cad027e2fb8093016a058403c8077108e027c349865910a2004a04fc31f20de004a049c0ab001a024c06087fd1b8636dc1b182d9139e357c06d84db01b208cc0948c45062e15241d940938156058404f82e5012605842f380db0bee1faa06dcdc309a2357a05ac00d0ee600340b085f70ecd02ae00680ab016a17dc3b940b5816a01e403b800501aa1d7400940b58bee02aa059c0050f8902ae006816100f201dc3b380050f6e1ddc35086590117214441b4075801a05843e840459e5a095a006c16100ea068c0598045015601d400685f700f201f43cc87fd01aa022c00940b38bee236a022c045001a05ec05980b5066e036c2b285ec81b7070c03e80771aae02d405580e6816b070c03c807d1c5202d402282d90ffe068c006817b0166159c2548d66816b01140a38dc2816736dc02240ab9f2a011203ac0750346210203ac0750fd600343c3800500f201f43db883701171d5c06d870080eb00343c3804502f6022c4208f9500e9022e16c81c300f201f403b891502920d841af8e291a2a101426340758f6e01e403e807700f620dc3ab87030d0220a44254045801a055405580b5016601d403c807b000a022c4d180e501ea17bc2f583a1008a28b470f80fd12820a546f88163050e103c70e84c10a0e199c27d4163945a01e403d855b0b26445c15e8e1d1c22141c4238799055623f207ec1c300f201ec70940f581ca022c4d1800d00f201ec07a81630bda385407e819d02d103f603d80791c2a28b42ad85970ac2401415e80fd1be105a6002894100f2) (ReplayFast.packedGroup 6 0xa6c44b415b90f226120a9c7cf02a3200406540738afa3f3482780731169044e46c80028213138400140fb800a13640f5802b114203ec5ff8c1507963a0207dc8a10026001426c81eb00560ec408482fd1cfe03ec1dc8065082204d48278133025a38e46988d8f02263702084c3b1000a035401581510212062a0a8c00501aa27240c08a04829327647398aa2828333dc40c412f875a044207dc4330771035e7828f0109863892068c5450735022e4df80f913f50166065855d1bad006e00d8019003a039c1718058807300ac5ab812f153e001451b808b16b628bc01c8af4811705045ae812f153e022c0a4884901f62d5c0028a3703c220fc241860912d6017471d811115ea0a847f280d70d221c6406883e707d63c2a0a4c1410a9a2d72097c12f02822d745ab854d030203ea045c14116ba05445ad854d01f6001451b814916ae07840c08d61153e1c7434a8fe5011505460028a3716ae05045ae854d01f606045178a9f04fa2bd20a4c14116ba15341238b57167205045ae80fb02922a7c0028a370f7a411c38e86951fca2bd4304828f16b6255c49680f482932d5c07d850f16ae001451b81e320f238ca0a0c5f316a904be0028a3681cf006c00e8522810313ac001c12f0102000c60585f31821020600780810282404c2a6829b0006039a0a0c12f00062384440412f828204ba0a3c4810221020604081418006394a040c081025f000c5af4081800a0204001812f03861e845ef8bf9163623ac07c8994825f0014040800317be2fe45708995058a03e46e2812b8de61a5401582ec821f2fbc07c89a481cb0fa408840c9826604d482789ca80c714bc03180cc8127024c064854d0a610326566800514c603945f54093802622dc0a98bef0a9a032408740678056019c0888093076204ac4d5898f0a9a278c4d3412b800a05c43b64093876200143b685f302e2267a033c067002600143b6809315a217cc5fa854d01ca2fc2049c8bd1101019e08a80050eda23bc0338093112605c2049c1110a9a024a05ac57b0e51005647d820280171e8408880b51d1e002c71d8199000a06ec09a812b0772153c2888015038607ac2a98076816b002c3c785f90bd60664327854e80170664436800b0bd61e3c2f785a91e2604ba005c86d0332002c4f5865303fe009c05a88588017002c1ac82f880170664005869900f617b46c484950b5600140138017004a0b8c0a08543026a0102005c86d03323c4c09783ef0a7e04442a6849b026a002a097c005019641540fd40d9849e03641248d4a823f16ec08f4129818e08d207ec4d901f9047e35785ec822b004c087c5f701e900ee01d85f7078103f608f80d480bb17142dd805c814721ac86f801b014605da07dc0fb16b217dc60040fb97b230040888c05000a29c446983b10be630240648adb005605c44c680cf214a2f1a07acea51696001451a81e1005603d454e854d169a143c29380050e3a364451a40f58a9a2d340098005146a2d2c0f0802b0a5e2c9c41c8849168a22841e583ed1d022cdc7e786b1023a282c12c88130a2103ae42480cb0e521d7c3ce40c990920f3c3c78d01073603ac4db40ab86b6281a045c9d7139e2bd2006c00d20ed01e600685fa80ab00343634051890a0302017c0f91da60bba015c051038601ec14d90e3005600bc0e88d9f095201e400280d50156022c19189070386014403d90e3004e015414d405181ea032403d8355000a02ac0e1805119fe07b440e854e81eb01e400280ab0eda03d45348a75093e04446938a8c81eb001403c81888193001403c80ab01160c8c48840c3866e0402055c005015502ce3ee8797148502ae045832300f202cc51e854d022228fc0558a3681170014045807903862842045c1c3018601e40028a230a9a022a061c079038617cc06a800f1bbd01e6190832505ca070c03c8aa500a22b8c0e188030f8606ba03cc11106420c940e181e100f2056c48c8a9e80f30b9403c80b3838601ec1aa91210f86014203cc1e102220c840e1818d0be62b7448c8ad280ab01ec1ae80b480a301440e1807900aa2b8c06a81e1031901560e180550222069405981af110a07842f983b10962290c6758aed0dde2b146738719128614a42e8872080ab070c2a680c309ea015450a8a1f142212bc50e40558222070c2a680c309ea128c02a87f5159e2b342878f9d03c21bf437b82c705ce1c5454a8cdf11ca271c0cb8ad080ab070c2a680c309ea294c57485df07961fc476b86f7075a04bc37580551f1d030e0888ad915b6285c56381e10762143c2508d070a5101e602883210186153403c811114de29c452e87cb076212c428785e1094212ac3a2876d0dde0b2c38c8a29032e255203cc54d0642035408885e309ea128c19080c901ea2a240fc83cb00f23e7476b83f30df60eb43918a570a7614e42bc85810a1a144c2b4876c81eb178c1908bed07621bbc76b8719079629dc3ed89bb0bae0f52064ca6314ca1f745a18f9c81870c8406a88af0642035408880c300a2128c2a785f3151a2fb469386ef0eda1c6453b8865137d030e2f98a74816717cc511405180a20c840028081800629e2028c051038602045704051838601445508325000a2862028c3230642001451c400380a203ec0408003204a16fc7d9879d0b86001a028c081000600140288a39136a02cc50c81c303d6)) (q (ReplayFast.packedGroup 6 0x7ac08880150a9a001c0b090a5027e05ec3de8593114200ac3f48aa7147e2d040678b6e802b15340028015005a013c00d88d7004200d42a9804703d62dbc3de895d154a276c04681f9014e34aa023c021005a15342a9804710c603342fb8c14808f001404f4035804200b400d88d7009e00542a68005167e295c5e989ef05be2b0a010c02d0036235c02780150a9a001401080350096011c5a081811535012e4f881811389011e002854d002a00b4027801b11ae008401a81e100561c94153866d0436011c0fc819a808f17dc560403594662964509820513610086088802d002a0014027854d004203540238925135e00d451f4047822200142a68015005a013c04f8021875e00ac0f080cf0a5a1c7434a82eb0ba200842fb89c9035624ea010caa70292270401a89328037006c027854d000a012c2a68015005a013c00d806b000601cc010804680e70784553895f058a00bc5a64021800a153400a802d009e006c035802b0aa600040f580d30042202a035ca911829012e18780d4808f17dc502402180d6013c00a847880371534450854d005a001c035836700e6164c00d80050bd202a42de85bb002a154c02780471372012c826833300560082023c11103d6215c0928fd7026a11040234073805a001c03583670bd601cc05e850280e717ac0888015000a07ac016800700d60d941b3804f0a9a01cc06e8e3b0a0615fc23c81bd08d61ca443d857900360ee402385f70f7a0492039c015000a013c42b85eb0a9a38ec00a800503d6153401685530fd101ae2f7859700d600b4003801514822a12035c54d0342165c00d404f805a1e84003402d805a3dcc002854d002a00b46808eed03d641fc42b811103860ee474288a102c639fa01ac3af011a02b2016c5e5002a212401685ed1a0217ac1b580311b5a235c15c8f888063140c05e80ea805b16f42dd8015005a153426981f3114204440e18005006a235c1dc8511025a00c41b585e9004213540a540358a9a00542de85bb0b3a00b426981f3000a07ac45081111092070c27880d10da2047408d850300421444032843b227201ac47a402183d63f5c09a80c901b2247447a8020806321242a687f2805b005442485730b26426c3048597090619440d3846b019500562bd85e7002a00c43a386091092070c2418597034e0d0c84d85930af615348978035045e25ac482805d0a0606f41ef83fd025215b428685d9043e09742208fa3074a00140888cc91eb2085c3f6802d00e6013c495892f13c624a2039c949129a278c4a3404f858e422c34e87170bbe00e40f8898a806b0054018909b009d00c600a8303000d0056039800714820054622857b0a9a001404488d7006a17b42f583671026006c2e3803106ce00144508503134602741a0825d0882008c82680e70cbd0276199807704e602743034035800a01cc0038089002a31142a685bb0b7a00c42b1843b013a10b401a88a10c0d022603980071482005462284f11b5a05440398007188a13c46d68a41002a0d9c065407b822201d6015851080e7311406d854d1142044442481c30af6001447c807500ba235c08b807700e6144203bc43b223609ca03ac00511f2013e2788dad1092054a01ac0252052193a012c5eb0bde0d9c327401b829a3c8c0798f70802b001447c4007804a001c1c180050a9a013c00d8015006a04444508f310b760a0402bc00500ad01662fb8038806b009401a404f804a001c22340258a9a154c0559121000a00942bc90a50222013c2aa80c7134616746bf8d8908de1ca420e8f1300b2110482780a100ee00643dc4059800a3e8c8628cf90046165202bd0c5077d013e248811e808f413c1dc81110266028a012c07b07720444005854d0aa6448400380050b7e0adc1a988a10b861ccc2f585ed06ba179c278802500ee03b43dc80ef1ee100968278f31008e013a003c54d00ae235c01383b900ea00140f58553004a17b465085eb016a228408880591b5a048400385e5011203c433d82af00ee413c02381351faa028a03bc1eb00ed02260f584e71c86052c28f807680f7002c1c3402580ea00142a6805711ae009c0f58553016a36b401283b91142044402c85bb0b7a02dc0928511135a01ec04485e901e2390c27440b78aa6413c05b85e900f6000406c8309020a27c205bc0ff0e7902d62a6805711ae009c450811100ea01646d680050172066400885011d461be41dc84e90bde139423c84ed0d8607ac05382af0502011c051c28d014600ac1844027800a25040c2402591ae0ee403a854d000a009c00b802519420b8c2b8812101670444798807b0a2101d646b81210a9a0014062814107720444062805900ae0014059902f0d6201d40c28fcd0b3e02dc2de8011016903162bd841d0b8e0acc36640b78a2216f403d90e51a4101d602c80a500e902ce2bd80591b5a1eac059807f000e031436685bd216d02ce3d5826d056616f4366405980ae21c40f9857b00b217bc26685e6814725d44bc893712ee02cc4bd405991ae015c43881f3065a08c402c86cd0bd237ac2bd84a5030a139427685bd01450166533800b0ed1015e2418501213636b402c8573099e179a018c8f911ae327c358810b016e00c404e8057088105961b390530af60d9439440db86c617bc166869905b20cf462283a901b60b740a6416387ca3a020b0d0bf0406) (ReplayFast.packedGroup 6 0x1140298e2a8037008400a87a1001a009c1c3838106ba00ac6d18e51026636bc71581591ab201fc026801b0db602c40474027804204c40158da28043001c48f4015800e00340108025134a001c4c2849f0efa02d444987951ece019c37786e90e321d644918881002a250c3e089a880430064003800d004100962f98018804317cc4c84019801a006405a80130f4203044cd88930041006601587a1018200640098007016a196c1ab83a5112604bc5e68575008e007e03884988033003400f899f0056006200fc7a10182003405a802b005a266c00cc0190f42030405a801301f2196c84380a30d26002c3788381095a0d0c1ac849d093e3f9c013813900960114466883a80331e84060800d000e006405a8c191406009460b4019816a0b1c01a8066801b06ec0038057093600ac1c380511f9a0034660806b00ca016c02b80a51ab239441c0829102aa00640208f031e9a0c2478888150e9602441c680011e2e187c14484590d66015427183f702fe3c5423785fe80330e1c02b8051014a0062006c38700ae01440528019070e015c02880a51f9a0e041488155001a049c3d08100801b01047a6800f102a1d2c000800d0d62423a006c05f0612007c03280871c963c046ec8f071e0a11640c182890a0e003200fcc73197630b4628801f007e060c4b34051816e001c02b80bf09360e1c04183810522014404c808902e604dc3568075016201ea03acf6507760e5c1ca908d0f71014605b8057017e0e1c1c080c301ee040c3d0805104be179c0b583b9070e02fc12f8113016e001c02b849b01060e04148802b008201d43a58f4d015619345454051816e001c02b80bf0936020c1c38381068602d4139857702f20ee409c819f00561b6c0208fe708e211a4028830911762c3a061c17d02ea04dc0618186816f02fc1c08133209e3cc405b817d0f360cdc0c340bf87020e1c14880070575026e003854e8033015c6c2801907761e8400790c480eb010405f8da100e9006600c8381020e1e8414f4057870e3cb4003904111023cb41c3800710460e041488dfd20821ae414c86790136003c0f6805700f502fe71d8877008102de8278de6816b02d400780d5000e251205ac007001e03542f9800f14ea29a424f889309561e54377876d0e32153c1128015137d02ce0728c84815f04f40a38a08815b44640ff40038102000a055c12300ba3d52054c9a112b5029e2be89010195028e0408f3e814336242ff407580ea035c04382ce813f3cfc1dc409d80ea0b3c0728f0d1c4e130c78440978afa0204222402f83b600ba023c081008e10fa047cf03198201b4785408d800e1cda03ac0751e2101e603c861e81130e1c2f382690a1101d678a84c31c5501ce23285fe80e3169402285ea80df0f94088406d87ce0442035c06d02210196037811080c3121c088405d898212a2029c4c1029d013e2608fa08007139c001404b89d2000a023c4030005011627f8002806b00ac2c54031800e0eca016c02b145d0096015885c804300ac7d4401d8056373200dc2691089005642f8864800f0084003802d000a23e401280150042001c088802d00c242940908303000a23e42bd83b914821534018801b0c5e362423780350032007407384a90bba0ccc1398fcd00e900d60888f3100e900c60038015005a018485283030286001447c8c45077215340b680991142181c059834104ba059200dc0150042001c0168061214a0484181854d011e006c00e810701ce05d40a284a912fa374a00dc015214a0ee42a6811100363cc4450840106f21442016c0071482005400d836f02f600b415c887a805b005485281208043006c00a854d00423cb413e83b9038604442fb8349018200b460a88a1021a2ffa016c00501aa070c7d440218222006c2a685f701f5006e00a8005003623e401081b71102001a010c01b0af6005446c80031e5a04442a680f5004225c40188045000e070c01640318942001401884a1186e349c377805316e900c6693876c805b005400d8f2d022200844b8857b11b2000c07a84a10a9a00140168a3f146602bc255402d805a3d9c01c402d8dde1bcc38c86950fb22bf46768af08043005400d80f5188a059c796811116ce2cfc01583ad08fe0484781401b802a153400281eb0036070c42482290baa1ef4010802d068600d42b9859309061944071803115f628f47f2868b0d36422c10f845321b61fa2018c01b0452175401081c3000a00c407e879113b100c6018854d002a006c42482290baa00840168035090615cc2c9865108d60fcc1b5909b01c600143de81c303d604443c0804713a6017435c8064808f411c38d871d0de21a540238dcc8063005400d884904521754010802d006a15cc2c9865107e6120c1b58005022203543c08a3311ae00c201ac343000a1ef40e181eb048200d40258a25135e39ac3b6404b800a1ef46e5871d0d2a1c6c37881c302220bac023c5d317da03d201acafb147a276c5b882c701be3f92016c01b0452175401081c3000a17b42cb8581005a2bec51e89db00e22dc2016c01b045217542cb85ed0b02008400287bd1b961c4c393802d144a025c4d7402d803608a400281c30baa1ef40108dcb0e3a1a542f6858102223f944e680bf15e9008600d8229038615340028853004215cc2cb836b01d5008651f8b6f15fa28bc5ba401b800a))) (q (q (ReplayFast.packedGroup 5 0x26a007c49b000200ac02f80d913da01844f9400d8056026c0068051001e00540138ae3215a2ffa013c0550bee009a02ad0ad00a9003e007801480a3001406a802f800a1534028400d8a9a001402c802f123e00040068061021d00be0178057123e0002017c015112603e40ad802f12861bcc34a895280af018400980f900ad017e015813d028e02bc02f8025054e3ba202fc12f027a004a02dc01b0ee200ea02cc05101a900260048e7080af0024054405580120162029c00910ad0146004889c809b00242d1404980120372023c0090c6d010e00482be807f002485e403d80121f1a01dc00911dd00e60048038806f002407a403580122cf2017c00912c500b60048b72804f0024552402580122db200dc00901190066074913a80030024003807d000200640588f0a803300647e68005078a446c04740018036000402f8019000a446c35881eb1e060f6c1238f0b00820e2c0968133209e04d40248ddd1b46356472881ef01c2010c30281bf00f1006e00c801b1f9a00142a3911b0081006e0028095038e153a00cc0091d0a001442b8e85048e0064777801b1ab200f410a8cc1025a04cc09a8ddd1b4639440ae818300760e7200dd04f032900660048007032500560048114801f00ac449815e801b00dc009400b9daa3d9a004c02b0016001c006800f013600246cd8131026633e4019804105320e1a004c00f001607ac00c8025002a00246d1801b1d09002600580070532002409a83868013003c005809b03d60094436801500121ea400d89eb0a8e02b400ece811cfe01b4642401b800e02d400781dd0115006601280190056006c0038bdb016a1e8458a82c7001627ec04981dd003a1c9460f86910a0a1bdc03787190b92149a00dc025016a00543d0800701f2173400d85d10ba60b0c1638873095a34041a586ef0b0207d44f587230a6e2c8a00dc0b5002a03e4012886705da224c34986f11b8a001c603400b8032002c09e801a8017008401280150f42001c05a800b00fe021405c80bb017a230c452882f012e029c163802e801700840128007016a22043b5835d004e028c0058ac5070e1b6c03189a30162011423a8bd4804f1dac1a1802d004a02d400387a1110221cc013812b1f1d00b60138025002a1e8400380b5162a2f04051813b00563f9a013c025016a005400c87a1000e0034007894f01f2230c5ed8bc111021dac0518ad3068604ec27a852a8037009400a80190f42001c00680b5001e006c4a780f9058e230c5ed876b0686009c005874d0145009e0128007016a005407c88c30ed60d744408ad300421e8400683870db600ac03189a3016239445f9847502ae) (ReplayFast.packedGroup 4 0x46008804f0cf2434a009c011000e153c00780091f32032a007c00b002e00a41df400b800e00240e1800b00fe021405e830109320004184888f00c22292005c0090016003c450803307b21f3a007c09b0012070c00780410232001c24d800b06d20d8c0028013062a207400e81eb1f7615f48368270803b0024005800f0386010408c801300330c543d440138012001c0e1804109360d8c002801f004200740298027000e126c002857d1e5a376c0268013026e00641364021800a07ac2be8ddb0bce004c21b90e4803f002400381c30082118424c400f8012002c1b18007004204b4827801f01363f343e78007134616a403484410026003a005c009038617b43a5802d00160104096831d20b6074c19d400b8bde001c80582ff00e6002c018402d8bda36240048f990a8a0474065402b801224c4013c86f0011009600481c3000a01ec88d8e80801f09b4007401f807e010c148831c8027002444f831b0c860c72006c09d0095002e003801e8013002c04d854d001a004c00280d500123cb424d8001004a051c5e280351582009c5e6402595ce009460c8027180500260028049056207ac26c80091cee063c0124009800a012415881eb09b2002473b4027912627f44a9400b8bee00dc04d8027007215342f9802d112607840054027805e)) (q (ReplayFast.packedGroup 3 0x41e980110016008c88c83b9001e157c39585db0622000c05085ee801b04b4000c00b2232002400085ed036a0c72000c013001619d40008fa30016026c8798009223217ac0da8c5d002a0e4c00880070386247c00640158026004400580070012070c221896909320032000c00b002619d4004836b0056001488d809b0772001c0e185e90bfe440c040839512d2027c79e800100a602cc01240138016008c6c48013212211cc022809b002a00ac881839500b900560058fa3000e011c002911b001200646c44013800e0b6c2f540118016008c1dc83a50022020400989a3008a042427b849d0036001c01d87950029) (ReplayFast.packedGroup 2 0x583a5000e00241dc91190022004c00083d30136005400285ef0bda37842ff85810b42000c1f9805a800b003400583b9007a001c004809b0562004c88c8001002a19fc00283111ff60f6c40e832d00ee027a006c00b2232000400a800f001a1ea200ac009036a0c542f6400f8012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27284 : (runProg 6 (evenMask 217) (s27284,get4 s27284 0) p27284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3946 := (m.poolC true [47] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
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
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  intro h20 h64 h72 h76 h84 h92 h94 h100 h112 h114 h123 h124 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3119 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u52 := (R u116 Z2666 116)
  have good : Claims4 f s27284 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4346 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),Z5288,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,(R (R Z5797 u107 107) u112 112),Z1903,Z1903⟩,⟨Z3320,(R Z7310 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4502 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5397 u112 112) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,Z6794,Z2042,Z2042⟩,⟨Z3531,(R Z7524 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R Z466 u12 12),(R Z4675 u114 114),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1346,(R (R Z5522 u100 100) u106 106),Z1346,Z1346⟩,⟨(R u127 Z2443 127),Z6901,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3737,(R Z7742 u92 92),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z707 7),(R Z5013 u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5658 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2825,Z7063,Z2825,Z2825⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4392,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1025,Z5323,Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),Z6714,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3373,Z7342,Z3373,Z3373⟩⟩,⟨⟨(R Z294 u72 72),Z4542,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1182,Z5435,Z1182,Z1182⟩,⟨(R u57 Z2089 57),Z6817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3595,Z7572,Z3595,Z3595⟩⟩,⟨⟨(R Z545 u107 107),Z4933,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u20 Z1396 20),(R Z5569 u112 112),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u121 Z2551 121),(R Z6936 u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3786⟩,⟨⟨(R u71 Z746 71),(R Z5039 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R (R Z5681 u100 100) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2862 127),(R Z7131 u92 92),(R u127 Z2862 127),(R u127 Z2862 127)⟩,Z4236⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4439,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1073,Z5348,Z1073,Z1073⟩,⟨Z1972,Z6740,Z1972,Z1972⟩,⟨Z3424,Z7418,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z328 71),(R Z4579 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5457 u112 112),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨Z2295,(R Z6843 u92 92),Z2295,Z2295⟩,⟨Z3651,Z7599,Z3651,Z3651⟩⟩,⟨⟨Z623,Z4962,Z623,Z623⟩,⟨(R (R Z1498 u94 94) u125 125),Z5603,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u116 Z2643 116),Z6966,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3835⟩,⟨⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5714 u106 106),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u116 Z2916 116),(R Z7205 u92 92),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4272⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4474 u100 100) u106 106),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,(R (R Z5375 u106 106) u112 112),Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6765,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3471,(R Z7491 u92 92),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z389 1),(R Z4628 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5482 u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),Z6877,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3691,(R Z7649 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4987,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1591,Z5627,Z1591,Z1591⟩,⟨Z2757,Z7011,Z2757,Z2757⟩,Z4059⟩,⟨⟨(R u20 Z879 20),Z5244,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5765 u106 106),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z3033 57),Z7260,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4358,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z972 20),(R Z5295 u112 112),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1920,(R Z5808 u107 107),Z1920,Z1920⟩,⟨Z3324,(R Z7322 u92 92),Z3324,Z3324⟩⟩,⟨⟨Z263,(R Z4520 u107 107),Z263,Z263⟩,⟨(R u7 Z1148 7),(R Z5403 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z6799,Z2052,Z2052⟩,⟨Z3550,(R Z7530 u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z478 76),(R Z4684 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1362,(R Z5527 u100 100),Z1362,Z1362⟩,⟨(R u64 Z2464 64),Z6909,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3750,(R Z7748 u92 92),Z3750,Z3750⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5022 u107 107) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R (R Z5664 u100 100) u106 106),Z1659,Z1659⟩,⟨(R Z2846 u63 63),Z7076,(R Z2846 u63 63),(R Z2846 u63 63)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4403,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R Z5331 u107 107),Z1044,Z1044⟩,⟨Z1954,Z6718,Z1954,Z1954⟩,⟨Z3380,(R Z7356 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z298,(R (R Z4555 u106 106) u107 107),Z298,Z298⟩,⟨(R u20 Z1195 20),Z5439,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6823,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3609,Z7580,Z3609,Z3609⟩⟩,⟨⟨(R u76 Z577 76),(R Z4942 u106 106),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1461,(R (R Z5589 u100 100) u107 107),Z1461,Z1461⟩,⟨(R (R Z2584 u52 52) u58 58),Z6941,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3805⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨Z1717,(R (R Z5688 u100 100) u112 112),Z1717,Z1717⟩,⟨(R u127 Z2868 127),Z7147,(R u127 Z2868 127),(R u127 Z2868 127)⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4446 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1077,(R Z5355 u100 100),Z1077,Z1077⟩,⟨Z1976,Z6748,Z1976,Z1976⟩,⟨Z3430,Z7437,Z3430,Z3430⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4594 u107 107) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1244 57),(R Z5465 u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6851,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3663,Z7607,Z3663,Z3663⟩⟩,⟨⟨Z635,(R Z4970 u107 107),Z635,Z635⟩,⟨Z1574,(R (R Z5610 u106 106) u112 112),Z1574,Z1574⟩,⟨Z2652,Z6976,Z2652,Z2652⟩,Z3841⟩,⟨⟨(R u65 Z843 65),(R Z5215 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z5725 u112 112),Z1770,Z1770⟩,⟨(R u57 Z2939 57),(R Z7217 u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4279 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4483 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1118,(R Z5379 u106 106),Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z6773,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4650 u112 112) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1302,(R Z5494 u114 114),Z1302,Z1302⟩,⟨(R Z2347 u125 125),Z6887,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3707,(R Z7689 u92 92),Z3707,Z3707⟩⟩,⟨⟨Z683,(R Z4994 u100 100),Z683,Z683⟩,⟨(R u127 Z1597 127),(R Z5633 u112 112),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2766 u125 125),Z7038,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4074 u100 100)⟩,⟨⟨(R Z911 u84 84),(R Z5254 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1825,(R (R Z5771 u106 106) u112 112),Z1825,Z1825⟩,⟨(R u127 Z3257 127),Z7273,(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4318⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4375 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z978 20),(R Z5315 u100 100),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1924,(R Z5825 u114 114),Z1924,Z1924⟩,⟨Z3339,Z7332,Z3339,Z3339⟩⟩,⟨⟨Z269,(R Z4530 u114 114),Z269,Z269⟩,⟨(R u71 Z1163 71),Z5412,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2059,Z6806,Z2059,Z2059⟩,⟨Z3568,Z7541,Z3568,Z3568⟩⟩,⟨⟨Z512,Z4711,Z512,Z512⟩,⟨Z1379,Z5539,Z1379,Z1379⟩,⟨(R u57 Z2512 57),Z6919,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,(R Z7754 u92 92),Z3763,Z3763⟩⟩,⟨⟨(R u7 Z723 7),(R Z5026 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R (R Z5668 u100 100) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2852,Z7089,Z2852,Z2852⟩,(R Z4214 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4422 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1050,(R Z5340 u100 100),Z1050,Z1050⟩,⟨Z1961,Z6724,Z1961,Z1961⟩,⟨Z3386,Z7372,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4562 u106 106) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,(R (R Z5445 u100 100) u107 107),Z1210,Z1210⟩,⟨(R (R Z2161 u46 46) u58 58),Z6832,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3613,Z7585,Z3613,Z3613⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z4948,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5593 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2625,(R Z6949 u92 92),Z2625,Z2625⟩,Z3821⟩,⟨⟨(R Z780 u12 12),Z5197,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1726,(R (R Z5694 u100 100) u114 114),Z1726,Z1726⟩,⟨(R u64 Z2886 64),Z7173,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4259⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1097 u30 30),(R Z5359 u100 100),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),(R Z6754 u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3446,(R Z7448 u92 92),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z337 7),(R Z4602 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1265 121),(R Z5469 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2325,Z6860,Z2325,Z2325⟩,⟨Z3670,Z7620,Z3670,Z3670⟩⟩,⟨⟨Z650,(R Z4979 u100 100),Z650,Z650⟩,⟨Z1581,(R Z5614 u106 106),Z1581,Z1581⟩,⟨Z2719,Z6987,Z2719,Z2719⟩,Z3868⟩,⟨⟨(R u65 Z851 65),(R Z5235 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1787,(R Z5734 u112 112),Z1787,Z1787⟩,⟨(R u57 Z2946 57),Z7233,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4287 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4487 u100 100) u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1126 u94 94),(R Z5385 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z6782,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3515,Z7506,Z3515,Z3515⟩⟩,⟨⟨(R u65 Z428 65),(R Z4655 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5510,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6891 u92 92),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3713,(R Z7694 u92 92),Z3713,Z3713⟩⟩,⟨⟨Z693,(R Z4998 u100 100),Z693,Z693⟩,⟨Z1612,(R Z5639 u114 114),Z1612,Z1612⟩,⟨(R Z2771 u125 125),(R Z7043 u92 92),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4088 u107 107)⟩,⟨⟨(R Z915 u114 114),Z5263,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5779 u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7295,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4384 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z987 20),Z5319,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1937,(R (R Z5840 u112 112) u114 114),Z1937,Z1937⟩,⟨Z3353,Z7336,Z3353,Z3353⟩⟩,⟨⟨Z290,Z4535,Z290,Z290⟩,⟨(R u71 Z1171 71),(R Z5431 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),Z6811,(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z3579,Z7554,Z3579,Z3579⟩⟩,⟨⟨Z519,(R Z4925 u100 100),Z519,Z519⟩,⟨(R (R Z1390 u92 92) u123 123),(R (R Z5552 u107 107) u112 112),(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R u121 Z2544 121),Z6925,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3780,Z7798,Z3780,Z3780⟩⟩,⟨⟨(R u71 Z739 71),Z5032,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2856 127),(R Z7118 u92 92),(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z4227 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4432 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1058,Z5344,Z1058,Z1058⟩,⟨Z1966,Z6733,Z1966,Z1966⟩,⟨Z3413,(R Z7401 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z324 71),(R Z4570 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5449 u100 100),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2209,Z6838,Z2209,Z2209⟩,⟨Z3644,(R Z7591 u92 92),Z3644,Z3644⟩⟩,⟨⟨Z599,(R Z4957 u107 107),Z599,Z599⟩,⟨Z1490,(R Z5599 u107 107),Z1490,Z1490⟩,⟨(R Z2637 u52 52),Z6960,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3827⟩,⟨⟨(R u76 Z790 76),(R Z5202 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R Z5702 u100 100),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨(R u116 Z2905 116),Z7194,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨Z88,Z4458,Z88,Z88⟩,⟨(R (R Z1102 u30 30) u54 54),Z5368,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),Z6758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3456,Z7463,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z341 7),(R Z4612 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1274 121),(R (R Z5475 u107 107) u114 114),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2332,Z6868,Z2332,Z2332⟩,⟨Z3677,Z7636,Z3677,Z3677⟩⟩,⟨⟨Z654,Z4983,Z654,Z654⟩,⟨(R u127 Z1586 127),(R Z5620 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6996 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z3927 u100 100)⟩,⟨⟨Z859,(R Z5240 u112 112),Z859,Z859⟩,⟨Z1803,(R (R Z5756 u106 106) u107 107),Z1803,Z1803⟩,⟨(R u121 Z2962 121),(R Z7249 u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4294⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4494 u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5391 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2031,Z6787,Z2031,Z2031⟩,⟨Z3522,Z7515,Z3522,Z3522⟩⟩,⟨⟨Z459,(R Z4660 u112 112),Z459,Z459⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5514 u112 112),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2406,Z6895,Z2406,Z2406⟩,⟨Z3719,Z7713,Z3719,Z3719⟩⟩,⟨⟨(R Z702 u94 94),(R Z5006 u114 114),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u64 Z1625 64),(R (R Z5653 u100 100) u106 106),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u126 Z2812 126),(R Z7058 u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4108⟩,⟨⟨(R u20 Z926 20),(R Z5273 u106 106),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1894,(R (R Z5790 u107 107) u114 114),Z1894,Z1894⟩,⟨(R u64 (R (R Z3289 u60 60) u63 63) 64),Z7301,(R u64 (R (R Z3289 u60 60) u63 63) 64),(R u64 (R (R Z3289 u60 60) u63 63) 64)⟩,Z4339⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4348 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z967 u84 84),(R (R Z5292 u112 112) u114 114),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,(R (R Z5799 u107 107) u112 112),Z1905,Z1905⟩,⟨Z3321,Z7314,Z3321,Z3321⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4503 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5398 u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2043,Z6795,Z2043,Z2043⟩,⟨Z3533,(R Z7525 u92 92),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z467 76),(R Z4679 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1347,(R Z5524 u100 100),Z1347,Z1347⟩,⟨(R (R Z2449 u107 107) u112 112),Z6902,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3738,(R Z7743 u92 92),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5014 u106 106) u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5659 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2826,(R Z7072 u92 92),Z2826,Z2826⟩,Z4199⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4396 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1027,Z5324,Z1027,Z1027⟩,⟨Z1951,Z6715,Z1951,Z1951⟩,⟨Z3375,Z7347,Z3375,Z3375⟩⟩,⟨⟨(R Z295 u72 72),Z4543,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1187 20),(R Z5436 u112 112),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u57 Z2095 57),Z6818,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3596,Z7573,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z573 76),Z4934,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u20 Z1399 20),Z5578,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2556 u114 114),Z6938,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3789⟩,⟨⟨(R u71 Z748 71),(R Z5043 u114 114),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5682 u100 100),Z1706,Z1706⟩,⟨Z2863,(R Z7132 u92 92),Z2863,Z2863⟩,Z4239⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4440,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1074,Z5349,Z1074,Z1074⟩,⟨Z1973,Z6741,Z1973,Z1973⟩,⟨Z3425,Z7428,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z329 71),(R Z4580 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z5458 u114 114),Z1235,Z1235⟩,⟨Z2310,(R Z6845 u92 92),Z2310,Z2310⟩,⟨Z3656,Z7600,Z3656,Z3656⟩⟩,⟨⟨Z625,Z4963,Z625,Z625⟩,⟨Z1553,Z5604,Z1553,Z1553⟩,⟨(R u116 Z2645 116),Z6968,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3837⟩,⟨⟨(R u1 Z817 1),(R Z5210 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),(R Z5717 u107 107),(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u116 Z2917 116),Z7207,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4274 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4476 u100 100) u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1112,(R (R Z5376 u106 106) u114 114),Z1112,Z1112⟩,⟨(R u71 Z2010 71),Z6766,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3472,Z7494,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z392 1),Z4631,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,(R (R Z5488 u112 112) u114 114),Z1282,Z1282⟩,⟨(R Z2344 u125 125),Z6884,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3692,Z7662,Z3692,Z3692⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4988,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u127 Z1592 127),Z5628,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2758,Z7016,Z2758,Z2758⟩,Z4064⟩,⟨⟨Z882,(R Z5247 u100 100),Z882,Z882⟩,⟨(R Z1817 u107 107),(R (R (R Z5768 u106 106) u112 112) u114 114),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3034 57),Z7265,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4360,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z973 20),(R Z5298 u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1921,(R (R Z5817 u112 112) u114 114),Z1921,Z1921⟩,⟨Z3326,Z7326,Z3326,Z3326⟩⟩,⟨⟨Z266,Z4524,Z266,Z266⟩,⟨(R u7 Z1149 7),(R Z5404 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z6800,Z2053,Z2053⟩,⟨Z3563,Z7533,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z480 76),Z4694,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1363,(R Z5528 u100 100),Z1363,Z1363⟩,⟨(R u64 Z2474 64),Z6911,(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3754,(R Z7749 u92 92),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5023 u107 107) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2849 u63 63),Z7077,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z4208 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4404,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5333 u112 112),Z1046,Z1046⟩,⟨Z1957,Z6720,Z1957,Z1957⟩,⟨Z3382,(R Z7357 u92 92),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4556 u106 106) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1197,Z5440,Z1197,Z1197⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6824,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3610,Z7581,Z3610,Z3610⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z4943 u107 107),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5590 u100 100),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6946,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3806⟩,⟨⟨Z772,Z5051,Z772,Z772⟩,⟨Z1720,(R (R Z5689 u100 100) u112 112),Z1720,Z1720⟩,⟨(R u127 Z2869 127),Z7153,(R u127 Z2869 127),(R u127 Z2869 127)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4447 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1079,(R (R Z5356 u100 100) u112 112),Z1079,Z1079⟩,⟨Z1977,Z6749,Z1977,Z1977⟩,⟨Z3441,(R Z7445 u92 92),Z3441,Z3441⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R (R Z4595 u107 107) u112 112),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u57 Z1248 57),(R (R Z5466 u106 106) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6856,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3665,Z7612,Z3665,Z3665⟩⟩,⟨⟨Z646,(R Z4972 u112 112),Z646,Z646⟩,⟨(R Z1577 u63 63),(R (R Z5611 u106 106) u114 114),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2665 u123 123),(R Z6982 u92 92),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3854⟩,⟨⟨(R u65 Z845 65),(R Z5216 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z5727,Z1773,Z1773⟩,⟨(R u57 Z2940 57),Z7221,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4280 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4484 u100 100),Z141,Z141⟩,⟨Z1121,(R Z5382 u107 107),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z6774,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3505,(R Z7502 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4651 u112 112) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5496 u114 114),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u126 Z2382 126),Z6888,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3708,(R Z7690 u92 92),Z3708,Z3708⟩⟩,⟨⟨Z685,(R (R Z4995 u100 100) u112 112),Z685,Z685⟩,⟨(R u127 Z1598 127),(R Z5634 u112 112),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2767 u125 125),Z7040,(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4076 u100 100)⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z5255 u100 100),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1831,(R (R Z5774 u106 106) u114 114),Z1831,Z1831⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7278,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,Z4319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4376 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z981 20),Z5316,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1925,Z5828,Z1925,Z1925⟩,⟨Z3341,(R Z7333 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z270,(R Z4531 u114 114),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5419 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),Z6807,(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,⟨Z3569,Z7547,Z3569,Z3569⟩⟩,⟨⟨(R Z514 u12 12),Z4712,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1381,(R (R Z5544 u106 106) u112 112),Z1381,Z1381⟩,⟨(R u57 Z2518 57),Z6920,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3775,(R Z7758 u92 92),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z725 7),(R Z5029 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R (R Z5669 u100 100) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u127 Z2853 127),(R Z7097 u92 92),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z4216 u106 106)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4427,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,Z5341,Z1051,Z1051⟩,⟨Z1962,Z6725,Z1962,Z1962⟩,⟨Z3388,Z7377,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4564 u106 106) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1212,(R Z5446 u100 100),Z1212,Z1212⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6833,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3620,(R Z7588 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z4953,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1484,(R Z5594 u100 100),Z1484,Z1484⟩,⟨Z2632,Z6951,Z2632,Z2632⟩,Z3823⟩,⟨⟨(R Z783 u12 12),(R Z5199 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R (R Z5695 u100 100) u114 114),Z1729,Z1729⟩,⟨(R u64 Z2887 64),Z7176,(R u64 Z2887 64),(R u64 Z2887 64)⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4452,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5360 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z6755,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3447,(R Z7452 u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z338 7),(R Z4604 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R Z5470 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2326,Z6862,Z2326,Z2326⟩,⟨Z3671,Z7622,Z3671,Z3671⟩⟩,⟨⟨Z651,Z4980,Z651,Z651⟩,⟨Z1582,(R Z5617 u107 107),Z1582,Z1582⟩,⟨Z2735,(R Z6993 u92 92),Z2735,Z2735⟩,Z3875⟩,⟨⟨(R u65 Z853 65),Z5236,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1788,(R Z5738 u114 114),Z1788,Z1788⟩,⟨(R u57 Z2947 57),Z7235,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z4488 u100 100) u112 112),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R Z1127 u94 94),(R Z5386 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),(R Z6783 u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3517,Z7507,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z430 65),(R Z4656 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,(R Z5511 u106 106),Z1322,Z1322⟩,⟨Z2401,Z6892,Z2401,Z2401⟩,⟨Z3715,(R Z7696 u92 92),Z3715,Z3715⟩⟩,⟨⟨Z696,(R Z4999 u100 100),Z696,Z696⟩,⟨Z1614,(R Z5640 u114 114),Z1614,Z1614⟩,⟨(R u126 Z2800 126),Z7044,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4095 u112 112)⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z5265,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1871,(R Z5780 u106 106),Z1871,Z1871⟩,⟨(R u64 (R u62 Z3278 62) 64),(R Z7297 u92 92),(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩,(R Z4330 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4387 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z992 20) u52 52),(R Z5320 u112 112),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5847 u112 112),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3355,Z7337,Z3355,Z3355⟩⟩,⟨⟨Z291,Z4536,Z291,Z291⟩,⟨(R u71 Z1172 71),Z5432,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u112 112),Z6812,(R (R (R Z2082 u72 72) u100 100) u112 112),(R (R (R Z2082 u72 72) u100 100) u112 112)⟩,⟨Z3589,Z7556,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z522 76),Z4926,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5560 u114 114),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R u121 Z2547 121),Z6926,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3782,Z7800,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5036 u112 112) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1700 65),(R (R Z5675 u100 100) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2858,Z7122,Z2858,Z2858⟩,(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4434 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1067,(R Z5345 u112 112),Z1067,Z1067⟩,⟨Z1968,Z6734,Z1968,Z1968⟩,⟨Z3415,Z7405,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z325 71),(R Z4571 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5450 u100 100),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨(R Z2210 u44 44),(R Z6840 u92 92),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3645,(R Z7592 u92 92),Z3645,Z3645⟩⟩,⟨⟨Z609,(R Z4959 u112 112),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),Z5600,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2638 u52 52),(R Z6961 u92 92),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3829⟩,⟨⟨(R u76 Z796 76),Z5203,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5709 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u116 Z2910 116),Z7195,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4459,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5369,Z1103,Z1103⟩,⟨(R u7 Z1995 7),Z6759,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3458,Z7469,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z342 7),(R Z4623 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1276 121),(R Z5476 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2334,Z6869,Z2334,Z2334⟩,⟨Z3679,Z7637,Z3679,Z3679⟩⟩,⟨⟨Z657,(R Z4984 u112 112),Z657,Z657⟩,⟨(R u127 Z1588 127),(R Z5621 u107 107),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2748,(R Z6998 u92 92),Z2748,Z2748⟩,(R Z3946 u112 112)⟩,⟨⟨Z864,(R Z5241 u114 114),Z864,Z864⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5758 u106 106) u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2963 121),(R Z7251 u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4296⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4495 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),Z5392,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2032,Z6788,Z2032,Z2032⟩,⟨Z3524,Z7516,Z3524,Z3524⟩⟩,⟨⟨(R Z461 u12 12),(R Z4662 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5515 u114 114),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R Z2425 u63 63),Z6896,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3721,(R Z7735 u92 92),Z3721,Z3721⟩⟩,⟨⟨(R Z703 u94 94),Z5007,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u64 Z1626 64),(R Z5655 u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u126 Z2813 126),Z7060,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4111⟩,⟨⟨Z943,(R Z5274 u106 106),Z943,Z943⟩,⟨Z1899,(R Z5791 u107 107),Z1899,Z1899⟩,⟨Z3317,Z7302,Z3317,Z3317⟩,(R Z4342 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4350,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R Z5293 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,(R (R Z5802 u107 107) u114 114),Z1911,Z1911⟩,⟨Z3322,Z7320,Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4504 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5399 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,(R Z6796 u92 92),Z2044,Z2044⟩,⟨Z3534,(R Z7526 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z469 76),(R Z4682 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1349,(R (R Z5525 u100 100) u112 112),Z1349,Z1349⟩,⟨(R u64 Z2462 64),Z6904,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3739,(R Z7745 u92 92),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z713 7),(R Z5018 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1657 u92 92) u128 128),(R Z5660 u100 100),(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2829,Z7074,Z2829,Z2829⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4399 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1028,Z5327,Z1028,Z1028⟩,⟨Z1952,Z6716,Z1952,Z1952⟩,⟨Z3376,(R Z7354 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R Z296 u72 72),Z4544,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1191,(R Z5437 u114 114),Z1191,Z1191⟩,⟨(R u121 Z2126 121),(R Z6819 u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3606,Z7575,Z3606,Z3606⟩⟩,⟨⟨(R u76 Z574 76),Z4939,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u20 Z1405 20),(R Z5587 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6939,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3792⟩,⟨⟨(R u71 Z749 71),(R Z5044 u114 114),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5684 u100 100),Z1712,Z1712⟩,⟨(R u127 Z2865 127),Z7139,(R u127 Z2865 127),(R u127 Z2865 127)⟩,Z4242⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4442 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1075,(R Z5352 u100 100),Z1075,Z1075⟩,⟨Z1974,Z6742,Z1974,Z1974⟩,⟨Z3427,(R Z7434 u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z330 71),(R Z4591 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1239 57),Z5461,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6847 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3658,Z7605,Z3658,Z3658⟩⟩,⟨⟨Z628,Z4966,Z628,Z628⟩,⟨Z1554,(R (R Z5608 u106 106) u107 107),Z1554,Z1554⟩,⟨(R u116 Z2646 116),(R Z6972 u92 92),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3839⟩,⟨⟨(R u1 Z823 1),Z5211,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R (R Z5718 u107 107) u112 112),Z1765,Z1765⟩,⟨(R u116 Z2923 116),Z7209,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4275 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4478 u100 100) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,(R Z5377 u106 106),Z1114,Z1114⟩,⟨(R u71 Z2012 71),Z6768,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3473,Z7495,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z398 1),Z4636,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,(R Z5490 u112 112),Z1288,Z1288⟩,⟨(R Z2345 u125 125),Z6885,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3694,Z7672,Z3694,Z3694⟩⟩,⟨⟨Z679,(R (R Z4992 u100 100) u106 106),Z679,Z679⟩,⟨(R u127 Z1594 127),Z5629,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2761,Z7026,Z2761,Z2761⟩,Z4068⟩,⟨⟨Z895,(R Z5250 u100 100),Z895,Z895⟩,⟨Z1819,(R (R Z5769 u106 106) u112 112),Z1819,Z1819⟩,⟨(R u126 Z3207 126),Z7266,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4371,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z975 20),(R Z5300 u114 114),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1922,(R Z5820 u112 112),Z1922,Z1922⟩,⟨Z3328,Z7327,Z3328,Z3328⟩⟩,⟨⟨Z267,(R Z4527 u112 112),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5405 u114 114),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨Z3564,Z7539,Z3564,Z3564⟩⟩,⟨⟨(R Z491 u106 106),Z4695,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1366,(R Z5529 u100 100),Z1366,Z1366⟩,⟨Z2507,Z6914,Z2507,Z2507⟩,⟨Z3756,(R Z7751 u92 92),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z720 7),(R Z5024 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2850 u63 63),Z7084,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4408,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,Z5336,Z1047,Z1047⟩,⟨Z1959,(R Z6721 u92 92),Z1959,Z1959⟩,⟨Z3384,(R Z7359 u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z304 7),(R Z4559 u106 106),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1200 20),(R Z5443 u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6829 u92 92),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3611,Z7582,Z3611,Z3611⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z4945 u112 112),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5591 u100 100) u112 112),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6947,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3808⟩,⟨⟨Z774,Z5193,Z774,Z774⟩,⟨Z1723,(R (R Z5690 u100 100) u112 112),Z1723,Z1723⟩,⟨Z2874,Z7158,Z2874,Z2874⟩,Z4255⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4448 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1082,(R (R Z5357 u100 100) u114 114),Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3443,(R Z7446 u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4596 u107 107) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),(R (R Z5467 u106 106) u114 114),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2322,Z6857,Z2322,Z2322⟩,⟨Z3666,Z7613,Z3666,Z3666⟩⟩,⟨⟨Z647,(R Z4973 u114 114),Z647,Z647⟩,⟨(R Z1578 u63 63),(R Z5612 u106 106),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u124 (R u116 Z2697 116) 124),Z6985,(R u124 (R u116 Z2697 116) 124),(R u124 (R u116 Z2697 116) 124)⟩,Z3861⟩,⟨⟨(R u65 Z847 65),Z5222,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1777,(R (R Z5732 u112 112) u114 114),Z1777,Z1777⟩,⟨(R u57 Z2941 57),Z7222,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4283⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4485 u100 100) u112 112),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨(R Z1123 u94 94),(R (R Z5383 u107 107) u112 112),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z6779,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3509,Z7504,Z3509,Z3509⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4652 u112 112) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5503,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z6889,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3710,(R Z7691 u92 92),Z3710,Z3710⟩⟩,⟨⟨Z687,(R (R Z4996 u100 100) u114 114),Z687,Z687⟩,⟨Z1600,(R Z5635 u112 112),Z1600,Z1600⟩,⟨(R Z2769 u125 125),Z7041,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4080⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5261 u112 112),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5775 u106 106) u114 114),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),Z7284,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4380,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z982 20),(R Z5317 u106 106),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1928,(R (R Z5838 u112 112) u114 114),Z1928,Z1928⟩,⟨Z3351,Z7334,Z3351,Z3351⟩⟩,⟨⟨Z271,(R Z4532 u114 114),Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z5421 u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2079 u72 72) u100 100),(R Z6808 u92 92),(R (R Z2079 u72 72) u100 100),(R (R Z2079 u72 72) u100 100)⟩,⟨Z3570,Z7551,Z3570,Z3570⟩⟩,⟨⟨(R Z515 u12 12),Z4921,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1384,(R Z5548 u106 106),Z1384,Z1384⟩,⟨(R u57 Z2522 57),(R Z6922 u92 92),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3776,(R Z7760 u92 92),Z3776,Z3776⟩⟩,⟨⟨(R u71 Z733 71),(R Z5030 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1694 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2854,Z7101,Z2854,Z2854⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4430 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1053,(R Z5342 u106 106),Z1053,Z1053⟩,⟨Z1963,Z6726,Z1963,Z1963⟩,⟨Z3390,Z7398,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4566 u106 106) u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1217,(R (R Z5447 u100 100) u112 112),Z1217,Z1217⟩,⟨Z2204,Z6834,Z2204,Z2204⟩,⟨Z3635,(R Z7589 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z4954 u100 100),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1485,(R Z5595 u100 100),Z1485,Z1485⟩,⟨(R Z2634 u52 52),Z6952,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3824⟩,⟨⟨(R u76 Z785 76),Z5200,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1732,(R Z5698 u100 100),Z1732,Z1732⟩,⟨Z2888,Z7182,Z2888,Z2888⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4455,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1099 u54 54),(R Z5366 u112 112),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1990 7),Z6756,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3451,Z7455,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z339 7),(R Z4608 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z5473 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2328,Z6863,Z2328,Z2328⟩,⟨Z3674,Z7624,Z3674,Z3674⟩⟩,⟨⟨Z652,(R Z4981 u106 106),Z652,Z652⟩,⟨(R u127 Z1583 127),(R (R Z5618 u107 107) u112 112),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6994 u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R u65 Z854 65),(R Z5237 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,Z5744,Z1790,Z1790⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7243,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4290 u114 114)⟩⟩,⟨⟨⟨Z194,(R (R Z4490 u100 100) u114 114),Z194,Z194⟩,⟨(R Z1128 u94 94),(R Z5387 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2024,Z6785,Z2024,Z2024⟩,⟨Z3519,Z7509,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z431 65),(R Z4658 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5512 u107 107),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2402,Z6893,Z2402,Z2402⟩,⟨Z3716,Z7705,Z3716,Z3716⟩⟩,⟨⟨(R Z699 u94 94),(R Z5002 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u64 Z1616 64),Z5643,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R u126 Z2806 126),Z7047,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4096 u112 112)⟩,⟨⟨Z917,(R (R Z5270 u106 106) u112 112),Z917,Z917⟩,⟨Z1879,(R Z5783 u106 106),Z1879,Z1879⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7299,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩,(R Z4332 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4388 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5321 u114 114),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5857 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3359,Z7338,Z3359,Z3359⟩⟩,⟨⟨Z292,Z4539,Z292,Z292⟩,⟨(R u71 Z1174 71),(R Z5433 u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,Z6813,Z2083,Z2083⟩,⟨Z3593,Z7560,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z525 76),(R Z4930 u112 112),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1392 u92 92) u123 123),(R (R Z5566 u112 112) u114 114),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u121 Z2548 121),Z6927,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨(R u71 Z742 71),(R Z5037 u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),(R (R Z5677 u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2859 127),Z7127,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z4231 u114 114)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4435 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1070,(R Z5346 u114 114),Z1070,Z1070⟩,⟨Z1969,Z6737,Z1969,Z1969⟩,⟨Z3417,(R Z7413 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z326 71),(R Z4576 u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1232 u72 72),(R Z5451 u100 100),(R Z1232 u72 72),(R Z1232 u72 72)⟩,⟨(R Z2212 u44 44),(R Z6841 u92 92),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3647,(R Z7594 u92 92),Z3647,Z3647⟩⟩,⟨⟨Z620,(R Z4960 u114 114),Z620,Z620⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5601 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u116 Z2640 116),Z6963,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3830⟩,⟨⟨(R (R Z808 u72 72) u112 112),Z5204,(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5710 u106 106) u112 112),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u116 Z2911 116),Z7196,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4268 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R (R Z5373 u106 106) u107 107),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6761,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3469,Z7489,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z343 7),(R Z4624 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1277 121),(R Z5478 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2336,Z6871,Z2336,Z2336⟩,⟨Z3689,(R Z7646 u92 92),Z3689,Z3689⟩⟩,⟨⟨Z663,(R Z4985 u114 114),Z663,Z663⟩,⟨(R u127 Z1589 127),(R Z5622 u107 107),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2749,Z7003,Z2749,Z2749⟩,Z3955⟩,⟨⟨(R u20 Z875 20),Z5242,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1814 u100 100),(R (R Z5761 u106 106) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z7252 u92 92),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,Z4298⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4499 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5393,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z6790,Z2035,Z2035⟩,⟨Z3527,Z7517,Z3527,Z3527⟩⟩,⟨⟨(R Z462 u12 12),(R Z4663 u112 112),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1341,Z5516,Z1341,Z1341⟩,⟨(R Z2427 u63 63),Z6898,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3722,(R Z7736 u92 92),Z3722,Z3722⟩⟩,⟨⟨(R Z704 u94 94),Z5008,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1640,(R (R Z5656 u100 100) u112 112),Z1640,Z1640⟩,⟨(R u126 Z2818 126),Z7061,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4112⟩,⟨⟨Z958,(R (R Z5278 u107 107) u112 112),Z958,Z958⟩,⟨Z1900,(R Z5793 u107 107),Z1900,Z1900⟩,⟨Z3318,Z7307,Z3318,Z3318⟩,(R Z4343 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4356,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z971 20),(R Z5294 u112 112),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R (R Z5804 u107 107) u114 114),Z1919,Z1919⟩,⟨Z3323,Z7321,Z3323,Z3323⟩⟩,⟨⟨Z247,(R Z4516 u106 106),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5400 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z6798,Z2047,Z2047⟩,⟨Z3545,(R Z7528 u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z477 76),(R Z4683 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1358,(R (R Z5526 u100 100) u114 114),Z1358,Z1358⟩,⟨Z2463,(R Z6907 u92 92),Z2463,Z2463⟩,⟨Z3741,(R Z7747 u92 92),Z3741,Z3741⟩⟩,⟨⟨(R u7 Z714 7),(R Z5021 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z5663 u100 100) u106 106) u107 107),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨Z2838,Z7075,Z2838,Z2838⟩,Z4203⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4400 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1032,(R Z5328 u100 100),Z1032,Z1032⟩,⟨Z1953,Z6717,Z1953,Z1953⟩,⟨Z3378,(R Z7355 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4554 u106 106) u107 107),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u20 Z1193 20),Z5438,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2128 121),Z6821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3608,(R Z7578 u92 92),Z3608,Z3608⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z4940 u100 100),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1447,(R (R Z5588 u100 100) u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6940,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3801⟩,⟨⟨(R u71 Z751 71),Z5047,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1713,(R (R (R Z5687 u100 100) u112 112) u114 114),Z1713,Z1713⟩,⟨(R u127 Z2866 127),Z7145,(R u127 Z2866 127),(R u127 Z2866 127)⟩,Z4243⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4443 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1076,(R (R Z5353 u100 100) u106 106),Z1076,Z1076⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,⟨Z3428,Z7436,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z331 71),(R Z4592 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R Z5464 u106 106) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6850,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3661,Z7606,Z3661,Z3661⟩⟩,⟨⟨Z631,(R Z4969 u106 106),Z631,Z631⟩,⟨Z1564,(R Z5609 u106 106),Z1564,Z1564⟩,⟨(R u116 Z2649 116),Z6974,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3840⟩,⟨⟨(R u65 Z840 65),(R Z5212 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1767,(R Z5720 u107 107),Z1767,Z1767⟩,⟨(R Z2928 u128 128),Z7210,(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4480 u100 100) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1115,(R Z5378 u106 106),Z1115,Z1115⟩,⟨(R u71 Z2013 71),(R Z6769 u92 92),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3475,Z7496,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z418 65),Z4640,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1291,(R Z5491 u112 112),Z1291,Z1291⟩,⟨(R Z2346 u125 125),Z6886,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3696,Z7673,Z3696,Z3696⟩⟩,⟨⟨Z680,(R (R Z4993 u100 100) u107 107),Z680,Z680⟩,⟨(R u127 Z1595 127),(R (R Z5632 u112 112) u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2764,Z7037,Z2764,Z2764⟩,Z4071⟩,⟨⟨Z907,(R (R Z5251 u100 100) u112 112),Z907,Z907⟩,⟨Z1822,(R (R Z5770 u106 106) u112 112),Z1822,Z1822⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7267,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4374 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z976 20),Z5307,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1923,(R Z5823 u114 114),Z1923,Z1923⟩,⟨Z3335,Z7329,Z3335,Z3335⟩⟩,⟨⟨Z268,(R Z4528 u112 112),Z268,Z268⟩,⟨(R u71 Z1161 71),Z5408,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,Z6805,Z2055,Z2055⟩,⟨Z3566,Z7540,Z3566,Z3566⟩⟩,⟨⟨Z493,Z4699,Z493,Z493⟩,⟨Z1378,Z5538,Z1378,Z1378⟩,⟨(R u57 Z2509 57),Z6918,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3757,(R Z7753 u92 92),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z722 7),(R Z5025 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R (R Z5667 u100 100) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2851 u63 63),(R Z7085 u92 92),(R Z2851 u63 63),(R Z2851 u63 63)⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4412,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,Z5337,Z1049,Z1049⟩,⟨Z1960,Z6723,Z1960,Z1960⟩,⟨Z3385,Z7364,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z305 7),(R Z4560 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,(R (R Z5444 u100 100) u106 106),Z1206,Z1206⟩,⟨(R (R Z2160 u44 44) u58 58),Z6831,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3612,Z7583,Z3612,Z3612⟩⟩,⟨⟨(R u76 Z583 76),(R Z4946 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5592 u100 100) u114 114),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2613,Z6948,Z2613,Z2613⟩,Z3809⟩,⟨⟨(R Z779 u12 12),Z5195,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1724,(R (R Z5693 u100 100) u114 114),Z1724,Z1724⟩,⟨Z2878,Z7162,Z2878,Z2878⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4450,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1088,(R Z5358 u100 100),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6753,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3445,(R Z7447 u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4598 u107 107) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),(R Z5468 u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2323,Z6858,Z2323,Z2323⟩,⟨Z3668,Z7618,Z3668,Z3668⟩⟩,⟨⟨Z649,Z4976,Z649,Z649⟩,⟨Z1580,(R Z5613 u106 106),Z1580,Z1580⟩,⟨(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),Z6986,(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2715 u84 84) u100 100) u114 114) 116)⟩,Z3866⟩,⟨⟨(R u65 Z849 65),(R Z5223 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5733 u112 112),Z1782,Z1782⟩,⟨(R u57 Z2945 57),Z7232,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4286 u112 112)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4486 u100 100) u112 112),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R Z1124 u94 94),(R (R Z5384 u107 107) u114 114),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z6780,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3512,Z7505,Z3512,Z3512⟩⟩,⟨⟨(R u65 Z427 65),(R Z4654 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5509 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 Z2394 126),Z6890,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3712,(R Z7692 u92 92),Z3712,Z3712⟩⟩,⟨⟨Z689,(R Z4997 u100 100),Z689,Z689⟩,⟨Z1606,(R Z5638 u114 114),Z1606,Z1606⟩,⟨(R Z2770 u125 125),Z7042,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z4084 u106 106)⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5262 u114 114),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5776 u106 106) u114 114),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),Z7294,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,(R Z4324 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4383 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z984 20),(R Z5318 u107 107),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1931,(R (R Z5839 u112 112) u114 114),Z1931,Z1931⟩,⟨Z3352,Z7335,Z3352,Z3352⟩⟩,⟨⟨Z272,Z4534,Z272,Z272⟩,⟨(R u71 Z1169 71),Z5428,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2080 u72 72) u112 112),Z6810,(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨Z3574,Z7552,Z3574,Z3574⟩⟩,⟨⟨(R Z518 u12 12),Z4924,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1389 u92 92) u123 123),(R Z5551 u107 107),(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R u57 Z2525 57),Z6924,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3778,(R Z7762 u92 92),Z3778,Z3778⟩⟩,⟨⟨(R u71 Z736 71),Z5031,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z5673 u100 100) u107 107) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2855,Z7107,Z2855,Z2855⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4431 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1054,(R Z5343 u107 107),Z1054,Z1054⟩,⟨Z1965,Z6732,Z1965,Z1965⟩,⟨Z3412,Z7399,Z3412,Z3412⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4568 u106 106) u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1223,(R (R Z5448 u100 100) u114 114),Z1223,Z1223⟩,⟨Z2207,Z6836,Z2207,Z2207⟩,⟨Z3642,(R Z7590 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4955,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1487,(R Z5598 u106 106),Z1487,Z1487⟩,⟨(R Z2635 u52 52),Z6953,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3825⟩,⟨⟨Z787,(R Z5201 u112 112),Z787,Z787⟩,⟨Z1734,(R Z5699 u100 100),Z1734,Z1734⟩,⟨(R (R Z2901 u52 52) u54 54),Z7185,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩,Z4263⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5367 u114 114),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),Z6757,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3454,Z7461,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z340 7),(R Z4610 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5474 u107 107) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,Z6864,Z2330,Z2330⟩,⟨Z3675,(R Z7633 u92 92),Z3675,Z3675⟩⟩,⟨⟨Z653,(R Z4982 u107 107),Z653,Z653⟩,⟨Z1585,(R (R Z5619 u107 107) u114 114),Z1585,Z1585⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6995 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3887⟩,⟨⟨(R u65 Z856 65),(R Z5238 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R (R (R Z5754 u106 106) u107 107) u112 112),Z1791,Z1791⟩,⟨(R u121 Z2961 121),Z7245,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4492 u100 100) u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5390 u112 112),Z1129,Z1129⟩,⟨Z2030,Z6786,Z2030,Z2030⟩,⟨Z3521,(R Z7512 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z440,(R Z4659 u112 112),Z440,Z440⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5513,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2403,Z6894,Z2403,Z2403⟩,⟨Z3718,Z7707,Z3718,Z3718⟩⟩,⟨⟨(R Z701 u94 94),(R Z5003 u107 107),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1623,Z5647,Z1623,Z1623⟩,⟨(R u126 Z2807 126),Z7055,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4103⟩,⟨⟨(R u20 Z922 20),(R Z5272 u106 106),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1893,(R (R Z5789 u107 107) u112 112),Z1893,Z1893⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7300,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩,(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4391,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5322,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z6713,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3372,Z7340,Z3372,Z3372⟩⟩,⟨⟨Z293,Z4540,Z293,Z293⟩,⟨(R u71 Z1175 71),(R Z5434 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),Z6815,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3594,(R Z7568 u92 92),Z3594,Z3594⟩⟩,⟨⟨Z531,(R Z4931 u114 114),Z531,Z531⟩,⟨Z1395,(R Z5567 u112 112),Z1395,Z1395⟩,⟨(R u121 Z2550 121),Z6931,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3784⟩,⟨⟨(R u71 Z745 71),(R Z5038 u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5680 u100 100) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2860 127),(R Z7130 u92 92),(R u127 Z2860 127),(R u127 Z2860 127)⟩,(R Z4232 u114 114)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4436 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1072,Z5347,Z1072,Z1072⟩,⟨Z1971,(R Z6738 u92 92),Z1971,Z1971⟩,⟨Z3422,Z7417,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z327 71),(R Z4578 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u72 72) u84 84),(R Z5454 u106 106),(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R Z2214 u44 44),(R Z6842 u92 92),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3649,(R Z7596 u92 92),Z3649,Z3649⟩⟩,⟨⟨Z621,Z4961,Z621,Z621⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5602 u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u116 Z2642 116),Z6965,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3833⟩,⟨⟨Z811,Z5205,Z811,Z811⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5712 u106 106),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨Z2914,Z7197,Z2914,Z2914⟩,Z4271⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4472 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,(R Z5374 u106 106),Z1106,Z1106⟩,⟨(R u7 Z1997 7),Z6764,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3470,Z7490,Z3470,Z3470⟩⟩,⟨⟨Z387,(R Z4627 u114 114),Z387,Z387⟩,⟨(R u121 Z1279 121),(R Z5481 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2339,Z6873,Z2339,Z2339⟩,⟨Z3690,(R Z7647 u92 92),Z3690,Z3690⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4986,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1590,(R Z5626 u114 114),Z1590,Z1590⟩,⟨Z2755,Z7010,Z2755,Z2755⟩,Z4056⟩,⟨⟨(R u20 Z877 20),Z5243,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5762 u106 106) u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z3032 57),Z7259,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4299⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4500 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6793,Z2041,Z2041⟩,⟨Z3530,(R Z7523 u92 92),Z3530,Z3530⟩⟩,⟨⟨(R Z464 u12 12),(R Z4674 u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1344,(R Z5521 u100 100),Z1344,Z1344⟩,⟨(R u127 Z2441 127),Z6900,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3733,(R Z7741 u92 92),Z3733,Z3733⟩⟩,⟨⟨Z705,(R (R Z5012 u106 106) u107 107),Z705,Z705⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5657 u100 100) u114 114),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2821 u114 114),Z7062,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4191⟩,⟨⟨(R Z964 u84 84),Z5287,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1902,(R (R (R Z5796 u107 107) u112 112) u114 114),Z1902,Z1902⟩,⟨Z3319,Z7308,Z3319,Z3319⟩,(R Z4344 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27284 ok27284)
