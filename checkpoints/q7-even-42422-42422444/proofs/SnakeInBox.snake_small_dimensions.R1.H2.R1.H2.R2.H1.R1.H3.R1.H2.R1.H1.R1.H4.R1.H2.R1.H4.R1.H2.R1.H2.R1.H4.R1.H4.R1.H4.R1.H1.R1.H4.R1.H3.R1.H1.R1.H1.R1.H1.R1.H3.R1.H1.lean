import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s32566 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981870490002604060) (lf 8781650060673777647638) (lf 90117)) (node (lf 15503646887) (lf 900805695837372444) (lf 15503646887) (lf 15503646887)) (node (lf 1679437) (lf 918844283602698312) (lf 1679437) (lf 1679437)) (node (lf 811091) (lf 7010393326728413020168) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 1116998270033264704) (lf 8191264187117543702566) (lf 614411)) (node (lf 8781505959783715651750) (lf 123156845821996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 14362329174) (lf 14698586323) (lf 14698586323)) (node (lf 991297) (lf 936823494652919816) (lf 991297) (lf 991297))) (node (node (lf 12013756563) (lf 128651921178730) (lf 114361960628286) (lf 12013756563)) (node (lf 35737953558553) (lf 981884780365168694) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101305037) (lf 1130496974353940492) (lf 15101305037) (lf 15101305037)) (node (lf 3375405) (lf 909804095509299212) (lf 3375405) (lf 3375405))) (node (node (lf 14832345237) (lf 963880277192015896) (lf 14832345237) (lf 14832345237)) (node (lf 55530505183301) (lf 105561572507706) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003074085041039229092) (lf 1130500274633703462) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3514795) (lf 111060607123476) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 819754097288069172) (lf 7453367395972985421850) (lf 1597575)) (node (lf 127555161325704) (lf 126454307012636) (lf 127555161325704) (lf 127555161325704)) (node (lf 8707854109071898132676) (lf 1026930674659786824) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 8559955857719852957704) (lf 1859763) (lf 1859763))) (node (node (lf 112711552966797) (lf 109960223506504) (lf 111062083518506) (lf 112711552966797)) (node (lf 3691421747) (lf 100067638165556) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 1117012562812010586) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 114358336749576) (lf 3178765) (lf 3178765))) (node (node (lf 117110136348821) (lf 981870486713761816) (lf 122059750096976) (lf 117110136348821)) (node (lf 1414162721943142426) (lf 105565330604086) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025162959) (lf 1130500273425743892) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424567) (lf 8560289126291302236172) (lf 3424567) (lf 3424567))) (node (node (lf 15033663632) (lf 116556688949272) (lf 15033663632) (lf 15033663632)) (node (lf 117111747289221) (lf 1035947767908483130) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273498697) (lf 1130525563669954602) (lf 57731273498697) (lf 57731273498697)) (node (lf 3285391) (lf 8781343815899115896854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 864791193073483830) (lf 1044925280483213348) (lf 2483200005)) (node (lf 26941055131661) (lf 7084369473998944649260) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1026932873683042380) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7231817306008113594376) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433735) (lf 116557561708628) (lf 130853695766576) (lf 1433735)) (node (lf 1387139475112755220) (lf 8043735278220454035508) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 1108007568553951382) (lf 1117018060370149476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 5682272791614206427148) (lf 3211543) (lf 3211543))) (node (node (lf 963870385950048390) (lf 1035926877187244056) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11732696719620923932702) (lf 954863185017077814) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1859683) (lf 1130507970141470742) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 738671706507608084) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 15435874328) (lf 15235113123) (lf 15235113123)) (node (lf 114912455598217) (lf 136347898544186) (lf 114912455598217) (lf 114912455598217)) (node (lf 1630361895557480490) (lf 138002668585016) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 7010528442413815775254) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 109960491499578) (lf 7453250308979743342630) (lf 319495)) (node (lf 6936768500368374268044) (lf 109962706092076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 123709085524113) (lf 14228111444) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056429) (lf 8781397851398063046664) (lf 2056429) (lf 2056429))) (node (node (lf 11879456905) (lf 15033491552) (lf 13556596792) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 8634103146174271488052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1130496974085505032) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 7453223273088327909388) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 100064014286872) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575601) (lf 128655075131446) (lf 12953575601) (lf 12953575601)) (node (lf 8634112179769926238370) (lf 1130514567479771162) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3375445) (lf 855765297222058004) (lf 3375445) (lf 3375445))) (node (node (lf 15369347237) (lf 9150395794262824747036) (lf 15369347237) (lf 15369347237)) (node (lf 99740291233317385855918090) (lf 8634103152771341254720) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906480301) (lf 1130517869235929162) (lf 15906480301) (lf 15906480301)) (node (lf 117657073008664) (lf 7453340372176197894166) (lf 117657073008664) (lf 117657073008664))))) (node (node (node (node (lf 286731) (lf 94561892663303) (lf 7453250302382673575962) (lf 286731)) (node (lf 15637733541) (lf 8412670146501176623132) (lf 15637733541) (lf 15637733541)) (node (lf 44535388872717) (lf 8486466154184659615816) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 7674476113383164837896) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 954873081494143048) (lf 7453277332776530870314) (lf 1663115)) (node (lf 167129056116752) (lf 1053936879261270060) (lf 167129056116752) (lf 167129056116752)) (node (lf 14430134467) (lf 9150593986731289870426) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 104462731952136) (lf 3195139) (lf 3195139))) (node (node (lf 29139004497941) (lf 16643981323) (lf 8191264200311683235902) (lf 29139004497941)) (node (lf 66524816023605) (lf 1053942375476838454) (lf 66524816023605) (lf 66524816023605)) (node (lf 14832738461) (lf 16845471756) (lf 14832738461) (lf 14832738461)) (node (lf 3211569) (lf 1071933684510556172) (lf 3211569) (lf 3211569))) (node (node (lf 8117414155484147122316) (lf 1053952271081603096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 112713432342723) (lf 954875276826345530) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892455) (lf 1130514568285077542) (lf 1892455) (lf 1892455)) (node (lf 3457381) (lf 8191264177221939052564) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335443) (lf 954862086109429812) (lf 8560199061995336056858) (lf 1335443)) (node (lf 10994736873683535806474) (lf 10470015004) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854107422429315212) (lf 128656283091016) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007269) (lf 6493929528659879837704) (lf 2007269) (lf 2007269))) (node (node (lf 7527046286980976582794) (lf 1053954472319729740) (lf 8191291210914331230250) (lf 7527046286980976582794)) (node (lf 3959840787) (lf 981883680853540916) (lf 3959840787) (lf 3959840787)) (node (lf 14295802005) (lf 126458870415456) (lf 14295802005) (lf 14295802005)) (node (lf 3293453) (lf 7674755336560062316552) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248530) (lf 1116978477548142616) (lf 130857453863016) (lf 954862087519248530)) (node (lf 12685058221) (lf 109963377180726) (lf 12685058221) (lf 12685058221)) (node (lf 123160269373646) (lf 1103492969312894996) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227961) (lf 7010438369321756573716) (lf 3227961) (lf 3227961))) (node (node (lf 1335331) (lf 1117010363385823256) (lf 1335331) (lf 1335331)) (node (lf 7822338331541218279556) (lf 119855223881786) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638257893) (lf 1130507971886301232) (lf 15638257893) (lf 15638257893)) (node (lf 3424627) (lf 738672806019235862) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 954863185621057590) (lf 8781505953182282924068) (lf 11074084997)) (node (lf 1351104630041640972) (lf 864785690750566444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 16577781975) (lf 6272631650169745866760) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 1053959969877868630) (lf 12751192120) (lf 1187857)) (node (lf 1098981675319574692) (lf 954862085505450036) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101255881) (lf 15436071014) (lf 15101255881) (lf 15101255881)) (node (lf 3408153) (lf 675616913677795340) (lf 3408153) (lf 3408153))) (node (node (lf 31337759301641) (lf 98964502642712) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565935550638) (lf 963870384271835190) (lf 105565935550638) (lf 105565935550638)) (node (lf 7181492323) (lf 1130517865746268182) (lf 7181492323) (lf 7181492323)) (node (lf 3408201) (lf 747678905762365460) (lf 3408201) (lf 3408201))) (node (node (lf 55528894341157) (lf 1032216) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638077641) (lf 918839885556187200) (lf 15638077641) (lf 15638077641)) (node (lf 130307900137643) (lf 16845881406) (lf 130307900137643) (lf 130307900137643)) (node (lf 98965106622488) (lf 7453277321781414592534) (lf 98965106622488) (lf 98965106622488)))) (node (node (node (lf 1122313) (lf 125353654517818) (lf 909818389160460326) (lf 1122313)) (node (lf 8707709974640019669132) (lf 112161729380396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322190992) (lf 981902374967394390) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1941725) (lf 93467615510536) (lf 1941725) (lf 1941725))) (node (node (lf 14027202705) (lf 123154631475296) (lf 15972810808) (lf 14027202705)) (node (lf 105015642742935) (lf 126455917625396) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558295504352788506) (lf 16845438984) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326245) (lf 8191102043237306908684) (lf 3326245) (lf 3326245))) (node (node (lf 981870491076804746) (lf 475160) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 12214845494) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339076) (lf 1130534358689366042) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490133) (lf 936830091722686484) (lf 3490133) (lf 3490133))) (node (node (lf 125906229502117) (lf 7822239228152575868956) (lf 125906229502117) (lf 125906229502117)) (node (lf 120410282221763) (lf 126456722931776) (lf 120410282221763) (lf 120410282221763)) (node (lf 69826438324303) (lf 1103512764146368586) (lf 69826438324303) (lf 69826438324303)) (node (lf 126452897726488) (lf 8781505945485701529622) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864887586111532) (lf 882790193923817498) (lf 77978150488493595035746308)) (node (lf 11879620745) (lf 954848891365916700) (lf 11879620745) (lf 11879620745)) (node (lf 121509793849541) (lf 8486484168583169130568) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056439) (lf 6493920521460625080328) (lf 2056439) (lf 2056439))) (node (node (lf 81000833945388945089052676) (lf 1008916276754251848) (lf 999892582073303082) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 819754092120686644) (lf 11879702701) (lf 11879702701)) (node (lf 8043744303020015894674) (lf 125358956118106) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3350935) (lf 8560145008904202862600) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122309) (lf 1032203) (lf 114362363281476) (lf 46732801122309)) (node (lf 11511308769138242404404) (lf 7379562420672666271798) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 69825498701915) (lf 1130525561656688652) (lf 69825498701915) (lf 69825498701915)) (node (lf 3375413) (lf 7674728317161321299980) (lf 3375413) (lf 3375413))) (node (node (lf 4228112407) (lf 1026932871938015256) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 112158642372666) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996386) (lf 1130534359494672422) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3457383) (lf 6272586621870053474326) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 1026919680147488820) (lf 7453232293481722200100) (lf 1089541)) (node (lf 129204361715875) (lf 7822230229749414133804) (lf 129204361715875) (lf 129204361715875)) (node (lf 6376005711) (lf 116561923440716) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 7453160220494521352200) (lf 8523817079) (lf 8523817079))) (node (node (lf 647199) (lf 963886877818667092) (lf 936845484885475376) (lf 647199)) (node (lf 12282388643) (lf 7896071253637961613364) (lf 12282388643) (lf 12282388643)) (node (lf 1540295950055694418) (lf 1117015861346893920) (lf 1540295950055694418) (lf 1540295950055694418)) (node (lf 3260687) (lf 8781587002582412951560) (lf 3260687) (lf 3260687))) (node (node (lf 47830433718291) (lf 954857684640038936) (lf 47830433718291) (lf 47830433718291)) (node (lf 1564735) (lf 8412634131997808754742) (lf 1564735) (lf 1564735)) (node (lf 193520556818512) (lf 1130525562193559572) (lf 193520556818512) (lf 193520556818512)) (node (lf 3391803) (lf 7674521155976508391444) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 1053962166686400536) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 1053968763756265530) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712016101) (lf 1130525564072607792) (lf 16712016101) (lf 16712016101)) (node (lf 3252619) (lf 91269531746326) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 1035927979182309430) (lf 114360215797796) (lf 13221601413)) (node (lf 103915460059301) (lf 1053936877918699564) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632502292496) (lf 117661971955796) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 117656804900950) (lf 1044939574134423608) (lf 3288473609)) (node (lf 1098981675319459988) (lf 963869284760207412) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711950549) (lf 1117021358905032810) (lf 16711950549) (lf 16711950549)) (node (lf 3195163) (lf 7674521151578461880332) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 918834384642424856) (lf 1269787) (lf 1269787)) (node (lf 12819284142) (lf 119858981978166) (lf 12819284142) (lf 12819284142)) (node (lf 15772459235) (lf 1130494776270176282) (lf 15772459235) (lf 15772459235)) (node (lf 3293515) (lf 7231889370199221420052) (lf 3293515) (lf 3293515))) (node (node (lf 10773348927598900822020) (lf 94568469331996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1044949476249731208) (lf 117660629778496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9224444023324234301610) (lf 1130525565012131902) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 105562176487448) (lf 10066788374) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 9740205138888510980100) (lf 1138746) (lf 7453340380972290916390) (lf 9740205138888510980100)) (node (lf 12819243183) (lf 8043744281021662281772) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 125358687682646) (lf 5839167571) (lf 5839167571)) (node (lf 8523735135) (lf 96766150443016) (lf 8523735135) (lf 8523735135))) (node (node (lf 1812127763) (lf 1117018061242564708) (lf 999913472794427448) (lf 1812127763)) (node (lf 1107989974220161190) (lf 136351522422836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 1130525561388253192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260711) (lf 7453250294686092181516) (lf 3260711) (lf 3260711))) (node (node (lf 156132597514260) (lf 954868679756480536) (lf 156132597514260) (lf 156132597514260)) (node (lf 15235326147) (lf 954868679756480570) (lf 15235326147) (lf 15235326147)) (node (lf 128108474425541) (lf 137999715598372) (lf 128108474425541) (lf 128108474425541)) (node (lf 3490135) (lf 104463537258516) (lf 3490135) (lf 3490135))) (node (node (lf 1368103) (lf 864776894657544220) (lf 1368103) (lf 1368103)) (node (lf 129206509461699) (lf 1053947874377547840) (lf 129206509461699) (lf 129206509461699)) (node (lf 131407344877742) (lf 1130534363252768862) (lf 131407344877742) (lf 131407344877742)) (node (lf 136348770959384) (lf 111060741341206) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 1335429) (lf 11543085067) (lf 1044919782925074458) (lf 1335429)) (node (lf 96768164659336) (lf 119857237147676) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912724033677) (lf 1008916276150272072) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056419) (lf 81372987424776) (lf 2056419) (lf 2056419))) (node (node (lf 112710479126669) (lf 13422878792) (lf 104465013653546) (lf 112710479126669)) (node (lf 11879686289) (lf 7896026217641687826484) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 128657491050586) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211529) (lf 7674728314962298044424) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670547) (lf 774704900767711256) (lf 8560289157077627813956) (lf 117108525670547)) (node (lf 32439015923739) (lf 8043645207327418089526) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 1130493676355878932) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506485) (lf 130851279847436) (lf 3506485) (lf 3506485))) (node (node (lf 15100780689) (lf 1026937269984591896) (lf 15100780689) (lf 15100780689)) (node (lf 125908377215173) (lf 981902372551442490) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365787996326) (lf 1130511270018580522) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3441003) (lf 84672461881366) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630585349) (lf 1116991672695062580) (lf 855774093315080228) (lf 4630585349)) (node (lf 1053936882281627786) (lf 98967589650476) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7449862223) (lf 9150566957436944203852) (lf 7449862223) (lf 7449862223)) (node (lf 8523800679) (lf 8781325793804024987656) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433745) (lf 14228185172) (lf 7453340386469849055280) (lf 1433745)) (node (lf 31339638464533) (lf 109963242962996) (lf 31339638464533) (lf 31339638464533)) (node (lf 16577716439) (lf 128658162139236) (lf 16577716439) (lf 16577716439)) (node (lf 3195157) (lf 6272559594774731063308) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 98959939239960) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 918834387998048310) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305041) (lf 1130494776001740822) (lf 15101305041) (lf 15101305041)) (node (lf 3211583) (lf 7453178241490100633620) (lf 3211583) (lf 3211583))) (node (node (lf 11476983971) (lf 15033171992) (lf 11476983971) (lf 11476983971)) (node (lf 57729259970569) (lf 1117021358502264890) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 2007096) (lf 1925227) (lf 1925227)) (node (lf 3539321) (lf 8560036930209727168534) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7231862348606289805445) (lf 1116992772475125814) (lf 8781650068370359042084) (lf 7231862348606289805445)) (node (lf 103915728511117) (lf 8633941012189639344172) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 1026937271729553492) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130793) (lf 7231871349203642138632) (lf 16712130793) (lf 16712130793))) (node (node (lf 1187981) (lf 14630871130) (lf 936856480001851448) (lf 1187981)) (node (lf 31339772698647) (lf 981883683269722164) (lf 31339772698647) (lf 31339772698647)) (node (lf 136354475983060) (lf 1130485978969063432) (lf 136354475983060) (lf 136354475983060)) (node (lf 3326235) (lf 693631312187310092) (lf 3326235) (lf 3326235))) (node (node (lf 32437673615379) (lf 1035927976698888216) (lf 32437673615379) (lf 32437673615379)) (node (lf 4362592305) (lf 1026920779055136822) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 1130507970409906202) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 7231916391796985692180) (lf 3178833) (lf 3178833))) (node (node (lf 125905692565667) (lf 7527082315773431414812) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 981890280339488832) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906726093) (lf 16846143582) (lf 15906726093) (lf 15906726093)) (node (lf 112159514787864) (lf 1044917583901818902) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 900799099506311300) (lf 1035933476740448320) (lf 111061815083046) (lf 900799099506311300)) (node (lf 16040452267) (lf 8634058105779951190060) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1035945570495938646) (lf 5839151171) (lf 5839151171)) (node (lf 1040505) (lf 855758700152291336) (lf 1040505) (lf 1040505))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 1071978764487606328) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 900819985864540214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 1130485979237498892) (lf 14832853205) (lf 14832853205)) (node (lf 3195179) (lf 7674638245168773726220) (lf 3195179) (lf 3195179))) (node (node (lf 10537361549) (lf 12885426200) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 1035933474257109050) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 1130514568150859812) (lf 130307766132901) (lf 130307766132901)) (node (lf 3473755) (lf 7453367392674450538516) (lf 3473755) (lf 3473755))) (node (node (lf 12282290339) (lf 7822284264148849655836) (lf 12282290339) (lf 12282290339)) (node (lf 8634004080183119200394) (lf 7822338331533634011208) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1076488969238724782) (lf 6051162634893771505672) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 900805696441352220) (lf 130851950936086) (lf 900805696441352220) (lf 900805696441352220)))))) (node (node (node (node (node (lf 155653) (lf 1026906486276390940) (lf 7453223280784909303834) (lf 155653)) (node (lf 8486322024707295297670) (lf 112160655638556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 116561655005256) (lf 44535388921925) (lf 44535388921925)) (node (lf 811059) (lf 7231754255613330292744) (lf 811059) (lf 811059))) (node (node (lf 1155211) (lf 105562445430848) (lf 8191291208715307974694) (lf 1155211)) (node (lf 1450033) (lf 125355869110316) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1117010363788755030) (lf 14295916739) (lf 14295916739)) (node (lf 794689) (lf 999873890375630856) (lf 794689) (lf 794689))) (node (node (lf 14161240211) (lf 128651317035019) (lf 122058542137406) (lf 14161240211)) (node (lf 66524816023607) (lf 1008906378532044854) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101304989) (lf 1130500272888872972) (lf 15101304989) (lf 15101304989)) (node (lf 3457325) (lf 936825693676175372) (lf 3457325) (lf 3457325))) (node (node (lf 12684861581) (lf 981894675969933336) (lf 12684861581) (lf 12684861581)) (node (lf 55531042054213) (lf 918844280247222330) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003056068993060733092) (lf 137999849816102) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375461) (lf 114359142055956) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1204363) (lf 864790093830291508) (lf 111061009776666) (lf 1204363)) (node (lf 1400875) (lf 128653330300956) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 8634112164368642523208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 8781316786604770230280) (lf 1728691) (lf 1728691))) (node (node (lf 6346382602072256233604) (lf 963882479772155980) (lf 114360618450986) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 819754096684089396) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 125359358771296) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 122054918258696) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283269) (lf 1026906483658555416) (lf 127557308317776) (lf 117110136283269)) (node (lf 12953559221) (lf 9150449851752004452406) (lf 12953559221) (lf 12953559221)) (node (lf 122610245099727) (lf 137998641856532) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522871) (lf 5682272796012252938260) (lf 3522871) (lf 3522871))) (node (node (lf 15033958556) (lf 981902372551442456) (lf 15033958556) (lf 15033958556)) (node (lf 125907840311429) (lf 1053962166686400570) (lf 125907840311429) (lf 125907840311429)) (node (lf 66527500755017) (lf 1130531061228175402) (lf 66527500755017) (lf 66527500755017)) (node (lf 3482023) (lf 6125057705276382412822) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 864791193341919286) (lf 7231979450987862016036) (lf 4630814725)) (node (lf 24741897609229) (lf 8633895976193365557292) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 126457528238156) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 84671522357256) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 981902375839809622) (lf 8191291214212866113584) (lf 1695879)) (node (lf 103915996995749) (lf 8412670159695316156468) (lf 103915996995749) (lf 103915996995749)) (node (lf 15101255893) (lf 128658296356966) (lf 15101255893) (lf 15101255893)) (node (lf 3227927) (lf 6051207673089068548108) (lf 3227927) (lf 3227927))) (node (node (lf 117659959222406) (lf 1053941275965161496) (lf 117659959222406) (lf 117659959222406)) (node (lf 11732696719620923899934) (lf 8412679167994082541622) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 6913040483) (lf 16845553686) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 7231862348601457147924) (lf 3547567) (lf 3547567))) (node (node (lf 8338730055520019054755) (lf 15704342552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 109964048269376) (lf 15638012101) (lf 15638012101)) (node (lf 131407546245347) (lf 138003608223800) (lf 131407546245347) (lf 131407546245347)) (node (lf 100064618266635) (lf 7453250300183650320406) (lf 100064618266635) (lf 100064618266635)))) (node (node (node (lf 1122439) (lf 112159514787898) (lf 792724797640802342) (lf 1122439)) (node (lf 8707709976289488486564) (lf 900814491930394668) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229322191048) (lf 8265123247394833252438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056413) (lf 6494019600652427411464) (lf 2056413) (lf 2056413))) (node (node (lf 14026940553) (lf 15033171979) (lf 13959299128) (lf 14026940553)) (node (lf 93696104703966975552176150) (lf 125356405981236) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 52232909840411) (lf 1130500272620437512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 747674507715854348) (lf 3227941) (lf 3227941))) (node (node (lf 120407060603027) (lf 105557411708952) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559217) (lf 9150639002936354357302) (lf 12953559217) (lf 12953559217)) (node (lf 1876069) (lf 1130517866014703642) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 882786895388934164) (lf 3391829) (lf 3391829))) (node (node (lf 12148056197) (lf 810733703289798684) (lf 12148056197) (lf 12148056197)) (node (lf 113813212455107) (lf 125357211287616) (lf 113813212455107) (lf 113813212455107)) (node (lf 1067481769849749676) (lf 1130525565817438282) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 119856096296984) (lf 7674701301061115166742) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 286739) (lf 864785690750451719) (lf 8781415875692177211418) (lf 286739)) (node (lf 11879637129) (lf 8634031075386093895708) (lf 11879637129) (lf 11879637129)) (node (lf 1495237412451287052) (lf 117661166649416) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2056437) (lf 8190984947447971807240) (lf 2056437) (lf 2056437))) (node (node (lf 1155085) (lf 963880280480464968) (lf 855777391849963562) (lf 1155085)) (node (lf 1369129474381414416) (lf 136350985551916) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14430134419) (lf 1008926171754922074) (lf 14430134419) (lf 14430134419)) (node (lf 3219847) (lf 7453340364479616499720) (lf 3219847) (lf 3219847))) (node (node (lf 46731190542357) (lf 16644137080) (lf 8560199081786545356862) (lf 46731190542357)) (node (lf 66524279119897) (lf 12214288438) (lf 66524279119897) (lf 66524279119897)) (node (lf 8265136760400524181660) (lf 1103492968776024076) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3244337) (lf 7231979437793722482700) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 13422362648) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 981896874993221690) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 1130517866820010022) (lf 61029942616103) (lf 61029942616103)) (node (lf 3506533) (lf 8191291198819703324692) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597587) (lf 954862086377865268) (lf 8781650062872800903194) (lf 1597587)) (node (lf 10994736881380184383498) (lf 1116978477951549468) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 8707854109071898083468) (lf 1053952272424058952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007253) (lf 7010438362724686807048) (lf 2007253) (lf 2007253))) (node (node (lf 7527046286980775231620) (lf 13690830859) (lf 8560289142783976652842) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 1053941275965210676) (lf 12282405043) (lf 12282405043)) (node (lf 121510330671253) (lf 128657893703776) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 8191264170624869285896) (lf 3162383) (lf 3162383))) (node (node (lf 954862087049461892) (lf 85770362912792) (lf 8560289160376162697290) (lf 954862087049461892)) (node (lf 12685058205) (lf 900819989488533558) (lf 12685058205) (lf 12685058205)) (node (lf 123160269340878) (lf 1130514567077117972) (lf 123160269340878) (lf 123160269340878)) (node (lf 3277113) (lf 7231799298206673846292) (lf 3277113) (lf 3277113))) (node (node (lf 2617548835) (lf 117656200593432) (lf 2617548835) (lf 2617548835)) (node (lf 8412634141899923931268) (lf 15033172026) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 16845766704) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473779) (lf 7010501420816051503126) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 981884783653765174) (lf 107763145932836) (lf 13221568645)) (node (lf 1351106279510409228) (lf 918828887084318764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 53331750395977) (lf 13691240524) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577781943) (lf 6493992579054663139336) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 14362402902) (lf 909831583300042808) (lf 1140957193)) (node (lf 1098981675319574676) (lf 8043744285419708792884) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711950551) (lf 1117019159881777254) (lf 16711950551) (lf 16711950551)) (node (lf 3490073) (lf 7010438364923710062604) (lf 3490073) (lf 3490073))) (node (node (lf 31337759285257) (lf 100059450884120) (lf 31337759285257) (lf 31337759285257)) (node (lf 12886466742) (lf 8265123229802647207990) (lf 12886466742) (lf 12886466742)) (node (lf 6913024067) (lf 1130525562327777302) (lf 6913024067) (lf 6913024067)) (node (lf 3490121) (lf 7453232284685629177876) (lf 3490121) (lf 3490121))) (node (node (lf 55528894275589) (lf 136347898544152) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027399305) (lf 116561118134336) (lf 14027399305) (lf 14027399305)) (node (lf 131407411962027) (lf 1103492972131467326) (lf 131407411962027) (lf 131407411962027)) (node (lf 98965375057944) (lf 8191147084731138834454) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 40133852209157) (lf 126453166161978) (lf 999890383050047526) (lf 40133852209157)) (node (lf 8707709976289488437388) (lf 918828890439909420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 123159664394326) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941693) (lf 7453250292487068925960) (lf 1941693) (lf 1941693))) (node (node (lf 1204243) (lf 15301927012) (lf 936859778536783928) (lf 1204243)) (node (lf 135802505322663) (lf 128654940913716) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245001371) (lf 1103492968507588616) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162407) (lf 765688906225369100) (lf 3162407) (lf 3162407))) (node (node (lf 119857170497674) (lf 136347495383064) (lf 119857170497674) (lf 119857170497674)) (node (lf 11880144581317376901187) (lf 1116992771602710582) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1603338648727339044) (lf 1130494776941264932) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3539285) (lf 999880487445397524) (lf 3539285) (lf 3539285))) (node (node (lf 125905692565637) (lf 8412535038512355262492) (lf 125905692565637) (lf 125905692565637)) (node (lf 129206375243971) (lf 1035933475868033088) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407411994831) (lf 1130534361910591562) (lf 131407411994831) (lf 131407411994831)) (node (lf 128652189450264) (lf 107762206408726) (lf 128652189450264) (lf 128652189450264))))) (node (node (node (node (lf 1106053) (lf 981879286095626284) (lf 10335223834) (lf 1106053)) (node (lf 15637815461) (lf 117658213859356) (lf 15637815461) (lf 15637815461)) (node (lf 112713566560397) (lf 119860189937736) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 666607515399782408) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1008916277022687304) (lf 1044928579018096682) (lf 81000834017446539126980612)) (node (lf 106114751783085) (lf 7084369478396991160372) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1026940570264436826) (lf 1744981) (lf 1744981)) (node (lf 3514795) (lf 8781505937789120135176) (lf 3514795) (lf 3514795))) (node (node (lf 83417800140907063963435012) (lf 1138814) (lf 122058944790596) (lf 83417800140907063963435012)) (node (lf 11511308769138242404376) (lf 7527136373262611120182) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 69825498701911) (lf 1130534357749841932) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391797) (lf 111060070252556) (lf 3391797) (lf 3391797))) (node (node (lf 6375596055) (lf 1053954470104891416) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 14227767354) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 1130500274902138922) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3228009) (lf 693636809745448982) (lf 3228009) (lf 3228009)))) (node (node (node (lf 872488965) (lf 1035926879402246196) (lf 765702100364902436) (lf 872488965)) (node (lf 783720904639398026) (lf 8043591158634331406380) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 9150539935839179931724) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674521149379438624776) (lf 8121147495) (lf 8121147495))) (node (node (lf 9961593097067841011718) (lf 981901276328181844) (lf 999895880608186416) (lf 9961593097067841011718)) (node (lf 12282388627) (lf 8412580087702768582708) (lf 12282388627) (lf 12282388627)) (node (lf 12618104422856248672278) (lf 126459138850916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3293455) (lf 8781650052977196253192) (lf 3293455) (lf 3293455))) (node (node (lf 47832447000599) (lf 1053936877918584856) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 8486421108292781178934) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321425) (lf 1130534358286712852) (lf 15101321425) (lf 15101321425)) (node (lf 3440955) (lf 8781325800401094754324) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 14630469656) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 15435874362) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 1130534360165761072) (lf 15638241481) (lf 15638241481)) (node (lf 3375481) (lf 7453232285785140805654) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 12214919222) (lf 7674755351953225105444) (lf 11074183301)) (node (lf 95119232770189) (lf 11543199788) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502259728) (lf 119860995244116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147497) (lf 7674584199774221926408) (lf 8121147497) (lf 8121147497))) (node (node (lf 5435957257) (lf 117657073336406) (lf 1071961172301299768) (lf 5435957257)) (node (lf 1499191) (lf 8265123228703135580212) (lf 1499191) (lf 1499191)) (node (lf 16711852233) (lf 16644030584) (lf 16711852233) (lf 16711852233)) (node (lf 3244315) (lf 8191029985643268849676) (lf 3244315) (lf 3244315))) (node (node (lf 32437673631771) (lf 954863182198259736) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581121) (lf 981884782781349942) (lf 1581121) (lf 1581121)) (node (lf 15369789635) (lf 1130496975293464602) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 7453250299084138692628) (lf 3342667) (lf 3342667))) (node (node (lf 11611185315) (lf 6715425576528734748700) (lf 11611185315) (lf 11611185315)) (node (lf 1663051) (lf 963875881829974080) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 16845930564) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 105562444922904) (lf 909809593067438102) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 9740205143286557491204) (lf 136348770959418) (lf 8191210143922015158310) (lf 9740205143286557491204)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1026938371241181270) (lf 6107603027) (lf 6107603027)) (node (lf 8523735103) (lf 7453277314084833198088) (lf 8523735103) (lf 8523735103))) (node (node (lf 10134659219) (lf 1053968765970890854) (lf 1044949469739221048) (lf 10134659219)) (node (lf 1107989974220161174) (lf 12080627764) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224362949183415074970) (lf 1130531058946473992) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3309863) (lf 7674611223571009454092) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 1026926274868150296) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 963875879145439290) (lf 14161633475) (lf 14161633475)) (node (lf 128108474425509) (lf 1130507971080994852) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359067) (lf 7453340371076686266388) (lf 3359067) (lf 3359067))) (node (node (lf 1324087979878400006) (lf 954848888547131420) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 129207314800843) (lf 136352327729216) (lf 129207314800843) (lf 129207314800843)) (node (lf 1076488969238724782) (lf 1130534363923857512) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 9329164312) (lf 114359276273686) (lf 9329164312) (lf 9329164312))))) (node (node (node (node (lf 1597573) (lf 11543863340) (lf 104463939911706) (lf 1597573)) (node (lf 127555161342116) (lf 123155772080156) (lf 127555161342116) (lf 127555161342116)) (node (lf 121510062301325) (lf 8486529204579442917448) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056403) (lf 7453151213295266594824) (lf 2056403) (lf 2056403))) (node (node (lf 112711552868493) (lf 13422362635) (lf 7453340383171314171946) (lf 112711552868493)) (node (lf 12953460881) (lf 8043600170231632674868) (lf 12953460881) (lf 12953460881)) (node (lf 1531270608053633044) (lf 1053962168028708954) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 8191237149027105013768) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283283) (lf 819740897712504856) (lf 114362765934666) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 8412580088802280210486) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451359) (lf 1130494775867523092) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522869) (lf 7674755338759085572108) (lf 3522869) (lf 3522869))) (node (node (lf 15101075613) (lf 1053958868151468056) (lf 15101075613) (lf 15101075613)) (node (lf 117111478853765) (lf 1117010363385823290) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 16845717546) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457387) (lf 7453178242589612261398) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1409392645) (lf 1116991672963498036) (lf 11006312484) (lf 1409392645)) (node (lf 1053937981793255562) (lf 9150395803058917769260) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14027448523) (lf 981896877409255500) (lf 14027448523) (lf 14027448523)) (node (lf 8523800663) (lf 6272586614173472079880) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695889) (lf 14227767307) (lf 7674728336952530599984) (lf 1695889)) (node (lf 1387139475112869924) (lf 112162266251316) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 14967038103) (lf 1053967665586847844) (lf 14967038103) (lf 14967038103)) (node (lf 3227925) (lf 6493920523659648335884) (lf 3227925) (lf 3227925))) (node (node (lf 118209782145171) (lf 900818886352863256) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823216705591) (lf 8043735279319965663286) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843421) (lf 1130496975025029142) (lf 1843421) (lf 1843421)) (node (lf 3244351) (lf 8781343814799604269076) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 123153758814232) (lf 12013854883) (lf 12013854883)) (node (lf 57729796874249) (lf 128651317035066) (lf 57729796874249) (lf 57729796874249)) (node (lf 61030076604459) (lf 2056248) (lf 61030076604459) (lf 61030076604459)) (node (lf 3187075) (lf 8781397859094644441110) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 100064887291958) (lf 765703199876530214) (lf 1105927)) (node (lf 130304007577741) (lf 105564659515436) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085573321) (lf 126458065109076) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708437736) (lf 91268592222216) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 999906875724562488) (lf 11879456909)) (node (lf 65424767508503) (lf 8634085131775761973300) (lf 65424767508503) (lf 65424767508503)) (node (lf 136353804878024) (lf 1130488177992351752) (lf 136353804878024) (lf 136353804878024)) (node (lf 3375389) (lf 84671790792716) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 1053942375476805656) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543153) (lf 8634112154473037873206) (lf 4362543153) (lf 4362543153)) (node (lf 15504007331) (lf 1130511268944838682) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 7453277320681902964756) (lf 3211601) (lf 3211601))) (node (node (lf 125906229436579) (lf 8043591149838238384156) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 123158187999296) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726061) (lf 16846225512) (lf 15906726061) (lf 15906726061)) (node (lf 116557292929048) (lf 1071939182068695062) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 106507) (lf 1053947875249963072) (lf 114360350015526) (lf 106507)) (node (lf 12819226791) (lf 9150566939844758159404) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 128657222615126) (lf 5839151123) (lf 5839151123)) (node (lf 1040481) (lf 882780298319167496) (lf 1040481) (lf 1040481))) (node (node (lf 10403111059) (lf 126452897923174) (lf 107764890763326) (lf 10403111059)) (node (lf 35737953558581) (lf 918834384642457654) (lf 35737953558581) (lf 35737953558581)) (node (lf 14832853197) (lf 1130488178260787212) (lf 14832853197) (lf 14832853197)) (node (lf 3244331) (lf 855760899175546892) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 105561572507672) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530236715075) (lf 1053947873035026490) (lf 55530236715075) (lf 55530236715075)) (node (lf 128108474179749) (lf 1130525563267301412) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490139) (lf 7674728321559367811092) (lf 3490139) (lf 3490139))) (node (node (lf 15503515811) (lf 864776898818342940) (lf 15503515811) (lf 15503515811)) (node (lf 8634058124478226456714) (lf 7896125307828606435400) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 974947) (lf 6124949611188743929864) (lf 974947) (lf 974947)) (node (lf 900805696709787676) (lf 7674755344256643710998) (lf 900805696709787676) (lf 900805696709787676)))))) (node (node (node (node (node (lf 286725) (lf 1053928084040663068) (lf 7453232287984164061210) (lf 286725)) (node (lf 11879637157) (lf 9150503880653881835548) (lf 11879637157) (lf 11879637157)) (node (lf 44535388921869) (lf 8043744296414825070664) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 76974940848136) (lf 679987) (lf 679987))) (node (node (lf 1269899) (lf 918844284475113544) (lf 792726996664057898) (lf 1269899)) (node (lf 1369129474381414416) (lf 126455380754476) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 8412724223781565628506) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 1044909887320424456) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 128652189614186) (lf 127556100358206) (lf 7748434236364146507923)) (node (lf 66524279136281) (lf 1026920777309962294) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832804045) (lf 137998104985612) (lf 14832804045) (lf 14832804045)) (node (lf 3522861) (lf 999876089398886412) (lf 3522861) (lf 3522861))) (node (node (lf 14832345229) (lf 1008916274136809496) (lf 14832345229) (lf 14832345229)) (node (lf 55531042086981) (lf 13422362682) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1130507971215212582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391845) (lf 127553281785876) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335435) (lf 900818890580885556) (lf 122056126218266) (lf 1335435)) (node (lf 58827831877675) (lf 1053928083168247836) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707800064226900869260) (lf 126457259802696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 5682272789415183171592) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7526974222789667537028) (lf 981896878281670732) (lf 130853293113386) (lf 7526974222789667537028)) (node (lf 3959873587) (lf 864790088797077556) (lf 3959873587) (lf 3959873587)) (node (lf 14832804037) (lf 9150612004428334268512) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 127552476479496) (lf 3244301) (lf 3244301))) (node (node (lf 810733704834072708) (lf 1053928081825431576) (lf 127558247841886) (lf 810733704834072708)) (node (lf 12953559213) (lf 864791192469504054) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708973774) (lf 1130507970007253012) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3178809) (lf 6272568606372032331796) (lf 3178809) (lf 3178809))) (node (node (lf 123158188490896) (lf 1008923970718318616) (lf 123158188490896) (lf 123158188490896)) (node (lf 125908377182341) (lf 14630469690) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500738633) (lf 1130534359763107882) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 6272631657866327261206) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 900819990092513334) (lf 104464611000356) (lf 9463472261)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1035940072937799756) (lf 16040845519) (lf 16040845519)) (node (lf 16712130775) (lf 7453178234893030866952) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695919) (lf 1008923973335646294) (lf 8781650074967428808752) (lf 1695919)) (node (lf 99517816152213) (lf 116560312827956) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430150857) (lf 1053968765098475622) (lf 14430150857) (lf 14430150857)) (node (lf 3277079) (lf 6272568601973985820684) (lf 3277079) (lf 3277079))) (node (node (lf 13745439023113) (lf 12080021528) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732696719070832541726) (lf 117659958689846) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 7181475939) (lf 1103492969447112726) (lf 7181475939) (lf 7181475939)) (node (lf 3457347) (lf 7453223277486374420500) (lf 3457347) (lf 3457347))) (node (node (lf 1351717) (lf 1117021358502264856) (lf 1351717) (lf 1351717)) (node (lf 13490495625) (lf 900825487046672448) (lf 13490495625) (lf 13490495625)) (node (lf 131407546245323) (lf 138004279394360) (lf 131407546245323) (lf 131407546245323)) (node (lf 85771235328024) (lf 8191120063133374562326) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 1237127) (lf 119856096297018) (lf 7453277330577507614758) (lf 1237127)) (node (lf 8707655931444491223180) (lf 7822338316140471222316) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8265082710607389065360) (lf 119861129461846) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056381) (lf 765686707202113544) (lf 2056381) (lf 2056381))) (node (node (lf 1450129) (lf 15033524320) (lf 14898937912) (lf 1450129)) (node (lf 105015642841255) (lf 1026919679543509044) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 137997836550152) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260709) (lf 7231871351402665394188) (lf 3260709) (lf 3260709))) (node (node (lf 85772310036618) (lf 116553870163992) (lf 85772310036618) (lf 85772310036618)) (node (lf 106115624304816) (lf 1053942376819408950) (lf 106115624304816) (lf 106115624304816)) (node (lf 57731139264581) (lf 1130525562596212762) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424597) (lf 9932570644) (lf 3424597) (lf 3424597))) (node (node (lf 15369412773) (lf 819740897981153308) (lf 15369412773) (lf 15369412773)) (node (lf 120410416455883) (lf 1026926276613275712) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438324327) (lf 1103509465611436106) (lf 69826438324327) (lf 69826438324327)) (node (lf 123154362794008) (lf 8191210135125922136086) (lf 123154362794008) (lf 123154362794008))))) (node (node (node (node (lf 548883) (lf 900814492802809900) (lf 7453277323980437848090) (lf 548883)) (node (lf 15637815463) (lf 116558702215196) (lf 15637815463) (lf 15637815463)) (node (lf 130306155323595) (lf 963880279876485192) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007267) (lf 5682263782215928414216) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 963880280748900424) (lf 11408965674) (lf 42334217805837)) (node (lf 167130062790672) (lf 11543756844) (lf 167130062790672) (lf 167130062790672)) (node (lf 14698569923) (lf 8486529214475047567450) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 7674701293364533772296) (lf 3252619) (lf 3252619))) (node (node (lf 46732801155093) (lf 1032199) (lf 8781560010671462629438) (lf 46732801155093)) (node (lf 66524816023577) (lf 1116992771199549494) (lf 66524816023577) (lf 66524816023577)) (node (lf 1826911) (lf 1130514566540247052) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7453340366678639755276) (lf 3309873) (lf 3309873))) (node (node (lf 4228112411) (lf 109959619084312) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 13690830906) (lf 125907571876035) (lf 125907571876035)) (node (lf 13208400242012188368994) (lf 1130525563401519142) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3539301) (lf 8560289130689348747284) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597603) (lf 963869285364187188) (lf 747687701855387684) (lf 1597603)) (node (lf 10994736881380117200906) (lf 6715425585324827770924) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 136352864600136) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 7231799291609604079624) (lf 2007221) (lf 2007221))) (node (node (lf 139275) (lf 13691347020) (lf 855780690384846896) (lf 139275)) (node (lf 12148170915) (lf 12080070708) (lf 12148170915) (lf 12148170915)) (node (lf 9003002017000365523092) (lf 136354475212896) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211535) (lf 8781559980984648679432) (lf 3211535) (lf 3211535))) (node (node (lf 954862087519248516) (lf 810742494416699416) (lf 8560289163674697580624) (lf 954862087519248516)) (node (lf 12684992669) (lf 7822338321638029361206) (lf 12684992669) (lf 12684992669)) (node (lf 122610177982670) (lf 1103496267847827476) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309881) (lf 82473304375316) (lf 3309881) (lf 3309881))) (node (node (lf 2885984291) (lf 1008926169741606936) (lf 2885984291) (lf 2885984291)) (node (lf 8412670170696942895236) (lf 15301640250) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016103) (lf 1130514568956166192) (lf 16712016103) (lf 16712016103)) (node (lf 3506547) (lf 7453223278585886048278) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000375941) (lf 1026920779659116598) (lf 7674728330355460833316) (lf 10000375941)) (node (lf 97318390292645) (lf 981879282807029804) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553310987325458780586000) (lf 1117004866230616140) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 7231862342004387381256) (lf 16577650871) (lf 16577650871))) (node (node (lf 3288473613) (lf 14362435670) (lf 936853181466918968) (lf 3288473613)) (node (lf 1098977826827436180) (lf 8265105214304626065460) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711868617) (lf 136355146301546) (lf 16711868617) (lf 16711868617)) (node (lf 3522841) (lf 7231799293808627335180) (lf 3522841) (lf 3522841))) (node (node (lf 1261038683667218452) (lf 864791188308672536) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12886466734) (lf 8486484158687564480566) (lf 12886466734) (lf 12886466734)) (node (lf 7181459523) (lf 1130534358420930582) (lf 7181459523) (lf 7181459523)) (node (lf 3195211) (lf 6494019607249497178132) (lf 3195211) (lf 3195211))) (node (node (lf 10773132750418740527108) (lf 6641602571436743295004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107132035209) (lf 954868682575216704) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234498250) (lf 1130514569895690302) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 100064618266648) (lf 855766396733685782) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 40133852274697) (lf 128652189450298) (lf 1044926379994841126) (lf 40133852274697)) (node (lf 11879702699) (lf 116559775957036) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229187940496) (lf 9150593984532266614870) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1810621) (lf 7674611221371986198536) (lf 1810621) (lf 1810621))) (node (node (lf 1543675923) (lf 15301640203) (lf 999910174259494968) (lf 1543675923)) (node (lf 135802505322647) (lf 9150639001836842729524) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956933029675210) (lf 1130514566271811592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211559) (lf 7010528436916257636364) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 8456192024) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 900825483422728250) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 1130496975964553252) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 1044916484390191124) (lf 3359063) (lf 3359063))) (node (node (lf 125906229436549) (lf 100066027552796) (lf 125906229436549) (lf 125906229436549)) (node (lf 129207314784459) (lf 128655746220096) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407411994799) (lf 1130525566220091472) (lf 131407411994799) (lf 131407411994799)) (node (lf 1105944) (lf 7453367393773962166294) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 1138821) (lf 1035922481624170540) (lf 909811792090693658) (lf 1138821)) (node (lf 15637717129) (lf 9150548916650155622428) (lf 15637717129) (lf 15637717129)) (node (lf 130305886871693) (lf 981894678385999944) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023635) (lf 7010429355525432049672) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 1026930675263766600) (lf 1071950177184972842) (lf 81000834017453136398098442)) (node (lf 12953460911) (lf 7379517383576880857140) (lf 12953460911) (lf 12953460911)) (node (lf 186922681647172) (lf 8634112174264247173210) (lf 186922681647172) (lf 186922681647172)) (node (lf 3547567) (lf 107761266884616) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 136348502573176) (lf 127556503011396) (lf 83418980732527781374738436)) (node (lf 11511308769138242387992) (lf 7822284278442500816950) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 52232909938767) (lf 1130485979774369812) (lf 52232909938767) (lf 52232909938767)) (node (lf 3424565) (lf 114358605185036) (lf 3424565) (lf 3424565))) (node (node (lf 6375858207) (lf 13690830872) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 1117009263874179130) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 138000118251562) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3359083) (lf 7010456384819777716246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409359877) (lf 12080701492) (lf 7010528450110397169700) (lf 1409359877)) (node (lf 8633859947400709554314) (lf 8486313016404165951532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 9150548943038434689100) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 8191029983444245594120) (lf 8121147479) (lf 8121147479))) (node (node (lf 1187979) (lf 1008922874092453972) (lf 1044931877552980016) (lf 1187979)) (node (lf 819754100241744018) (lf 8633941016587685855284) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1540295949585891350) (lf 9150621013826612281444) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3326223) (lf 5534689831825006821388) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 11543085080) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244511) (lf 8633995060882726027318) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 1130488178931875862) (lf 1843423) (lf 1843423)) (node (lf 3473723) (lf 693635710233821204) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 1117012562409111576) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 126452293746746) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 138001460478008) (lf 16712016073) (lf 16712016073)) (node (lf 3408249) (lf 7674593214670058078230) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 12214951990) (lf 8191264186018032074788) (lf 13221666949)) (node (lf 97318390243469) (lf 94566456180780) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632368042000) (lf 123159530176596) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8121032761) (lf 8191093033839028895752) (lf 8121032761) (lf 8121032761))) (node (node (lf 5436219409) (lf 1008926172627337306) (lf 13153894456) (lf 5436219409)) (node (lf 34638441930791) (lf 8634058110177997701172) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950537) (lf 1130480481410842632) (lf 16711950537) (lf 16711950537)) (node (lf 3277083) (lf 6125012663782550487052) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 981884780365135896) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356228145) (lf 123157516910646) (lf 35738356228145) (lf 35738356228145)) (node (lf 15369789603) (lf 1130500273828397082) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 8191120062033862934548) (lf 3457357) (lf 3457357))) (node (node (lf 12148056227) (lf 810733698726395932) (lf 12148056227) (lf 12148056227)) (node (lf 50032947060803) (lf 8265123235300205346880) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224444022773874507946) (lf 16845979722) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 109960223064088) (lf 936831191234314262) (lf 109960223064088) (lf 109960223064088)))) (node (node (node (lf 13490004101) (lf 9329164346) (lf 107763280150566) (lf 13490004101)) (node (lf 11745452199) (lf 963864886713696300) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 126458199326806) (lf 5704933443) (lf 5704933443)) (node (lf 8523604031) (lf 7674638242969750470664) (lf 8523604031) (lf 8523604031))) (node (node (lf 10403094675) (lf 15435874315) (lf 1071971067906097208) (lf 10403094675)) (node (lf 1107986125593821334) (lf 1116991672091082804) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9224371956382669815962) (lf 1130534357481406472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326247) (lf 792710503989641228) (lf 3326247) (lf 3326247))) (node (node (lf 156132597465100) (lf 1035933474257109016) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 981890277923356730) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 16845668388) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 8560145015501272629268) (lf 3391835) (lf 3391835))) (node (node (lf 1324114368157466630) (lf 10469457948) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 129207314768067) (lf 12885934144) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407344681134) (lf 5534653800828964536328) (lf 131407344681134) (lf 131407344681134)) (node (lf 774704907143184412) (lf 122055857782806) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 1204359) (lf 1116987274916986924) (lf 7453340374375221149722) (lf 1204359)) (node (lf 127554490237064) (lf 125354795368476) (lf 127554490237064) (lf 127554490237064)) (node (lf 130306155323533) (lf 125357748158536) (lf 130306155323533) (lf 130306155323533)) (node (lf 2056371) (lf 7674512142180183867400) (lf 2056371) (lf 2056371))) (node (node (lf 95118293049477) (lf 13422911560) (lf 8781505956480817807402) (lf 95118293049477)) (node (lf 864788446912544912) (lf 8412535051706494795828) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 186922681532436) (lf 136354072559706) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 8781532959386884407304) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626117) (lf 85765799510040) (lf 127556905664586) (lf 99516339626117)) (node (lf 1414164371814629402) (lf 8486367065097252634678) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195735) (lf 1130496974890811412) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 8191264172823892541452) (lf 3359031) (lf 3359031))) (node (node (lf 15101075601) (lf 14227767320) (lf 15101075601) (lf 15101075601)) (node (lf 125907571875973) (lf 117656200593466) (lf 125907571875973) (lf 125907571875973)) (node (lf 1908841) (lf 1130514568553513002) (lf 1908841) (lf 1908841)) (node (lf 3506539) (lf 7674539171474529533974) (lf 3506539) (lf 3506539)))) (node (node (node (lf 2483134469) (lf 98965375664180) (lf 909817289648832548) (lf 2483134469)) (node (lf 1417261) (lf 810742499382820908) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 123158993305676) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 693629113164054536) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433739) (lf 14228217940) (lf 111062486171696) (lf 1433739)) (node (lf 1387139475112869908) (lf 9150503893848021368884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 16577650839) (lf 136354743648356) (lf 16577650839) (lf 16577650839)) (node (lf 3293461) (lf 81373255860236) (lf 3293461) (lf 3293461))) (node (node (lf 100065692762246) (lf 981883680853491736) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705567) (lf 116560447045686) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101305041) (lf 1130500273559961622) (lf 15101305041) (lf 15101305041)) (node (lf 3277119) (lf 6272631656766815633428) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 15301640216) (lf 15235080355) (lf 15235080355)) (node (lf 1477237857751474244) (lf 16643981370) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 1630363545429098570) (lf 134703730999352) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3219847) (lf 6494019608349008805910) (lf 3219847) (lf 3219847)))) (node (node (node (lf 73735) (lf 105557411708935) (lf 7010528451209908797478) (lf 73735)) (node (lf 103915460010125) (lf 864785694911365164) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 128657088397396) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056427) (lf 7453232278088559411208) (lf 2056427) (lf 2056427))) (node (node (lf 14026940557) (lf 119856096591962) (lf 1044942872669356088) (lf 14026940557)) (node (lf 34638307581975) (lf 123157382692916) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475983048) (lf 1130493675550572552) (lf 136354475983048) (lf 136354475983048)) (node (lf 3440925) (lf 7453178237092054122508) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 12214255640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691421873) (lf 126456051843126) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442819) (lf 16845586458) (lf 15772442819) (lf 15772442819)) (node (lf 3244369) (lf 8191147083631627206676) (lf 3244369) (lf 3244369))) (node (node (lf 12148121765) (lf 8412526031313100505116) (lf 12148121765) (lf 12148121765)) (node (lf 99739700883462732043010058) (lf 9150593972437638709312) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906676941) (lf 16846274670) (lf 15906676941) (lf 15906676941)) (node (lf 116557561364504) (lf 7231979443291280621590) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 221195) (lf 12886007872) (lf 122056931524646) (lf 221195)) (node (lf 16040452263) (lf 981879285223211052) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1053959969005453398) (lf 6107586627) (lf 6107586627)) (node (lf 1040449) (lf 9127264264) (lf 1040449) (lf 1040449))) (node (node (lf 12013723795) (lf 15704342539) (lf 7453367415764194721854) (lf 12013723795)) (node (lf 31339772813337) (lf 954863182198292534) (lf 31339772813337) (lf 31339772813337)) (node (lf 14832853149) (lf 1130493675819008012) (lf 14832853149) (lf 14832853149)) (node (lf 3260715) (lf 882782497342423052) (lf 3260715) (lf 3260715))) (node (node (lf 10537312397) (lf 918844280247222296) (lf 10537312397) (lf 10537312397)) (node (lf 46734412128323) (lf 12885426234) (lf 46734412128323) (lf 46734412128323)) (node (lf 130307497435301) (lf 1130534359360454692) (lf 130307497435301) (lf 130307497435301)) (node (lf 3318163) (lf 8191237155624174780436) (lf 3318163) (lf 3318163))) (node (node (lf 12282355879) (lf 7527172387765978988572) (lf 12282355879) (lf 12282355879)) (node (lf 8634058123378647646346) (lf 8043699260418551283784) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 974931) (lf 6272523563778688778248) (lf 974931) (lf 974931)) (node (lf 954848892238331932) (lf 8191291199919214952470) (lf 954848892238331932) (lf 954848892238331932)))))) (node (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 8191102050933888303130) (lf 548869)) (node (lf 11208532105) (lf 8043735265026314502172) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 8265105225299742343240) (lf 42336231399437) (lf 42336231399437)) (node (lf 1666396739890462770) (lf 7453115184498247565320) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 954873081225707592) (lf 7010555475006696325162) (lf 1400971)) (node (lf 167130062790700) (lf 128654404042796) (lf 167130062790700) (lf 167130062790700)) (node (lf 14698602707) (lf 123159932829786) (lf 14698602707) (lf 14698602707)) (node (lf 3187075) (lf 7231979435594699227144) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 16644104312) (lf 7674755366246876266558) (lf 1220629)) (node (lf 35737953542169) (lf 1035927976698921014) (lf 35737953542169) (lf 35737953542169)) (node (lf 14832803997) (lf 1130507969470382092) (lf 14832803997) (lf 14832803997)) (node (lf 3178801) (lf 1044912086343680012) (lf 3178801) (lf 3178801))) (node (node (lf 103914386137229) (lf 1026930672914726936) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943859833552900) (lf 109959619084346) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 16845684774) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3424613) (lf 7674755343157132083220) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597579) (lf 900818890849321012) (lf 7674755346455666966554) (lf 1597579)) (node (lf 10994520700901422022666) (lf 136349911810076) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8707854109071898132620) (lf 1035937873914544200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2040053) (lf 6272568599774962565128) (lf 2040053) (lf 2040053))) (node (node (lf 7527046280383705464964) (lf 1008918476045942860) (lf 7674755355251759988778) (lf 7527046280383705464964)) (node (lf 3959840803) (lf 954862082686664756) (lf 3959840803) (lf 3959840803)) (node (lf 14832803989) (lf 1026943868799320160) (lf 14832803989) (lf 14832803989)) (node (lf 3260685) (lf 130851011411976) (lf 3260685) (lf 3260685))) (node (node (lf 954848892909928580) (lf 10469212184) (lf 130856782774366) (lf 954848892909928580)) (node (lf 12953559197) (lf 7527172402059630149686) (lf 12953559197) (lf 12953559197)) (node (lf 123160269373654) (lf 16845537300) (lf 123160269373654) (lf 123160269373654)) (node (lf 3211577) (lf 675621311724306452) (lf 3211577) (lf 3211577))) (node (node (lf 15033958544) (lf 14362001432) (lf 15033958544) (lf 15033958544)) (node (lf 8412670172896167502018) (lf 1117012562409111610) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1621361843598295112) (lf 138000520904752) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3391859) (lf 6493992586751244533782) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 900819990360948790) (lf 7453340379872779288612) (lf 10000343173)) (node (lf 1351106279510458404) (lf 819749698637578284) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1071978771065200842) (lf 128656551526476) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16712130743) (lf 7674539163777948139528) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837190414745734) (lf 1008923973604081750) (lf 882809985133166648) (lf 927837190414745734)) (node (lf 103915996881045) (lf 9150539922645040398388) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711868629) (lf 136354877866086) (lf 16711868629) (lf 16711868629)) (node (lf 3293463) (lf 6493929530858903093260) (lf 3293463) (lf 3293463))) (node (node (lf 31337759301653) (lf 1116991671687872536) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115691372719) (lf 9150548930943806783542) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 1130514567211335702) (lf 6778806339) (lf 6778806339)) (node (lf 3342661) (lf 8191093040436098662420) (lf 3342661) (lf 3342661))) (node (node (lf 55528894275619) (lf 16643981336) (lf 55528894275619) (lf 55528894275619)) (node (lf 128106595131529) (lf 7822338327135587500096) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307900334283) (lf 138004682096696) (lf 130307900334283) (lf 130307900334283)) (node (lf 94567328481304) (lf 8781415873493153955862) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1368199) (lf 123154631229498) (lf 11140530214) (lf 1368199)) (node (lf 8707709976289488486540) (lf 8265060173910305767468) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 941365585509941392) (lf 9150566962934502342742) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007229) (lf 7231889363602151653384) (lf 2007229) (lf 2007229))) (node (node (lf 1712273) (lf 1117015862219309152) (lf 15570108472) (lf 1712273)) (node (lf 105015642841239) (lf 8634112153373526245428) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 1130507969201946632) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309861) (lf 7453232280287582666764) (lf 3309861) (lf 3309861))) (node (node (lf 119857237680266) (lf 119852807700504) (lf 119857237680266) (lf 119857237680266)) (node (lf 1597507) (lf 136351656640566) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1130531060154433562) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473749) (lf 909808493555810324) (lf 3473749) (lf 3473749))) (node (node (lf 15369281669) (lf 7084369465202851627036) (lf 15369281669) (lf 15369281669)) (node (lf 129206509478091) (lf 8634112159970596012096) (lf 129206509478091) (lf 129206509478091)) (node (lf 61030076833871) (lf 1130531063375659082) (lf 61030076833871) (lf 61030076833871)) (node (lf 125353386082328) (lf 8560145016600784257046) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 548899) (lf 954857688331354156) (lf 855768595756941338) (lf 548899)) (node (lf 15637733513) (lf 9150539909450900865052) (lf 15637733513) (lf 15637733513)) (node (lf 114912724082829) (lf 8265123239698251857992) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 6272559592575707807752) (lf 2007219) (lf 2007219))) (node (node (lf 80999653353768227677749252) (lf 981894679258415176) (lf 909820588183715882) (lf 80999653353768227677749252)) (node (lf 1369129474381414416) (lf 1116987274044571692) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14698569875) (lf 8634103167064992415834) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 8191210127429340741640) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 1106046) (lf 8781695118660283990078) (lf 46732801187861)) (node (lf 11511056563710617616408) (lf 100064014319670) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 53332690034775) (lf 1130517865075179532) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326257) (lf 8781505939988143390732) (lf 3326257) (lf 3326257))) (node (node (lf 6375596059) (lf 954875276826345496) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 1117004865827602490) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407277777063) (lf 1130531060959739942) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359079) (lf 8781695095570539806740) (lf 3359079) (lf 3359079)))) (node (node (node (lf 7158066364012550996100) (lf 963869285632622644) (lf 7010510435711887654948) (lf 7158066364012550996100)) (node (lf 129204227498147) (lf 7527082324569524437036) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 13422805064) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 82472499068936) (lf 2023543) (lf 2023543))) (node (node (lf 253969) (lf 1117004867103031372) (lf 11811618864) (lf 253969)) (node (lf 12148170899) (lf 7822284277342989189172) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 15033417824) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 8191291192222633558024) (lf 3244303) (lf 3244303))) (node (node (lf 1237015) (lf 819749693805658136) (lf 8781695136252470034526) (lf 1237015)) (node (lf 864795044384964764) (lf 8043699250522946633782) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1843297) (lf 1130517865612050452) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 7453160227091591118868) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 1026940568519524376) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 125352782102586) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257865) (lf 1130517867491098672) (lf 15638257865) (lf 15638257865)) (node (lf 3539315) (lf 7674584207470803320854) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074117765) (lf 1035927978913873974) (lf 111061680865316) (lf 11074117765)) (node (lf 97318390292621) (lf 1035922479140782124) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 8043744303011894837332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1117028512710705334) (lf 90169080578056) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5435957261) (lf 1117010364661170262) (lf 999903577189630008) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 117659824472116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101239497) (lf 15704506474) (lf 15101239497) (lf 15101239497)) (node (lf 3162395) (lf 7453160222693544607756) (lf 3162395) (lf 3162395))) (node (node (lf 1261038683667202056) (lf 900819985864507416) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 105565935550638) (lf 8634058111277509328950) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504023779) (lf 1130493676758532122) (lf 15504023779) (lf 15504023779)) (node (lf 3244363) (lf 765693304271880212) (lf 3244363) (lf 3244363))) (node (node (lf 10773348923200854310916) (lf 7822194192156302082076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638012041) (lf 8486466149786613104704) (lf 15638012041) (lf 15638012041)) (node (lf 9224444023324234498218) (lf 1130517868430622782) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 9328607256) (lf 882787994900561942) (lf 9328607256) (lf 9328607256)))) (node (node (node (lf 9739988966106397196292) (lf 475147) (lf 104464745218086) (lf 9739988966106397196292)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 1126034063100707004) (lf 8781415865796572561416) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1812111379) (lf 15301959780) (lf 1044946171204288568) (lf 1812111379)) (node (lf 855784546461073558) (lf 1053941277307781172) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 1130517864806744072) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227943) (lf 7231889365801174908940) (lf 3227943) (lf 3227943))) (node (node (lf 15944730714125) (lf 900825483422728216) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 918839882200645690) (lf 14161584323) (lf 14161584323)) (node (lf 1603338648727093284) (lf 1130500274499485732) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3408215) (lf 1071938082557067284) (lf 3408215) (lf 3408215))) (node (node (lf 8412526040113556504708) (lf 819740902544556060) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416439491) (lf 9150639008433912496192) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407344877774) (lf 1130534362313244752) (lf 131407344877774) (lf 131407344877774)) (node (lf 136348502523928) (lf 7674728322658879438870) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 1204357) (lf 1053936880133685292) (lf 999883785980280858) (lf 1204357)) (node (lf 15637815433) (lf 8265123215508996046876) (lf 15637815433) (lf 15637815433)) (node (lf 130306155323589) (lf 123158724870216) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023603) (lf 7231790284410349322248) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 1053952273296474184) (lf 7231979454286396899370) (lf 95118293082253)) (node (lf 12953460909) (lf 7822239241346715402292) (lf 12953460909) (lf 12953460909)) (node (lf 186922681647124) (lf 126458467762266) (lf 186922681647124) (lf 186922681647124)) (node (lf 3178761) (lf 7453367386077380771848) (lf 3178761) (lf 3178761))) (node (node (lf 99516339626131) (lf 136348771008632) (lf 8191291225207982391364) (lf 99516339626131)) (node (lf 34638576050203) (lf 7896071254737473241142) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 1130488178797658132) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473717) (lf 122055186694156) (lf 3473717) (lf 3473717))) (node (node (lf 12953297041) (lf 981901273039798296) (lf 12953297041) (lf 12953297041)) (node (lf 125907840344261) (lf 116556688949306) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108013067185963174) (lf 1130507971483648042) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391851) (lf 7231817313704694988822) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483101701) (lf 12080021515) (lf 792723698129174564) (lf 2483101701)) (node (lf 1053937981860438154) (lf 8633886968994110799916) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7449731147) (lf 119860458373196) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 8559964864919107715080) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 1053958870366240852) (lf 1071953475719856176) (lf 1187975)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 1035953267077333092) (lf 14430134423) (lf 14430134423)) (node (lf 3178773) (lf 6051198665889813790732) (lf 3178773) (lf 3178773))) (node (node (lf 84023517438318590189256710) (lf 819754091852234776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 112162400469046) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321425) (lf 1130493676490096662) (lf 15101321425) (lf 15101321425)) (node (lf 3506491) (lf 7231817312605183361044) (lf 3506491) (lf 3506491))) (node (node (lf 15235063971) (lf 119855223881752) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 15704342586) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 138001863180344) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3449251) (lf 8191102048734865047574) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 1116992772206690358) (lf 8191291207615796346916) (lf 13221798021)) (node (lf 130304007577765) (lf 8043645201829859950636) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912858317001) (lf 125358553464916) (lf 114912858317001) (lf 114912858317001)) (node (lf 1693419988264484920) (lf 6272640657369000624136) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 9731940489) (lf 1053962168901124186) (lf 909834881834975288) (lf 9731940489)) (node (lf 34638441930775) (lf 119858847760436) (lf 34638441930775) (lf 34638441930775)) (node (lf 123159665344712) (lf 1130484879457419272) (lf 123159665344712) (lf 123159665344712)) (node (lf 3293467) (lf 6272586616372495335436) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 1026920777309929496) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592313) (lf 125356540198966) (lf 4362592313) (lf 4362592313)) (node (lf 15772475619) (lf 137999044509722) (lf 15772475619) (lf 15772475619)) (node (lf 3490125) (lf 792714902036152340) (lf 3490125) (lf 3490125))) (node (node (lf 15369281699) (lf 7084360458003596869660) (lf 15369281699) (lf 15369281699)) (node (lf 58829979623499) (lf 119859653066816) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906726117) (lf 16846028880) (lf 15906726117) (lf 15906726117)) (node (lf 109960491499544) (lf 999881586957025302) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 13490069641) (lf 900825487919087680) (lf 7674728331454972461094) (lf 13490069641)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 9150621006130030886998) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 8191147077034557440008) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013707411) (lf 15436177510) (lf 1044957166320730168) (lf 12013707411)) (node (lf 1107989974220062870) (lf 864791188308705334) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101305051) (lf 1130484879725854732) (lf 15101305051) (lf 15101305051)) (node (lf 3162411) (lf 7453277316283856453644) (lf 3162411) (lf 3162411))) (node (node (lf 10537361557) (lf 1053947873035026456) (lf 10537361557) (lf 10537361557)) (node (lf 1017928978064244931) (lf 1026926274868150330) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 130307766132933) (lf 1103492970386636836) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440987) (lf 107762072190996) (lf 3440987) (lf 3440987))) (node (node (lf 1324114369164140550) (lf 85770363158556) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 8043708269824413548682) (lf 1116998269160849472) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 5682227753418909384712) (lf 131407076245678) (lf 131407076245678)) (node (lf 810733704162213916) (lf 127553416003606) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 1335431) (lf 94567329153068) (lf 8191210137324945391642) (lf 1335431)) (node (lf 127555161342088) (lf 1026906485403975708) (lf 127555161342088) (lf 127555161342088)) (node (lf 130305886822541) (lf 9150611991234194735176) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 1117002667811340360) (lf 107763548586026) (lf 112710479093893)) (node (lf 1466419) (lf 8633895980591412068404) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 14630764634) (lf 14295916741) (lf 14295916741)) (node (lf 3293449) (lf 111059801817096) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670533) (lf 864776894657298456) (lf 130855440597066) (lf 117108525670533)) (node (lf 1414164371814563866) (lf 8633941017687197483062) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025195727) (lf 1103478675661520916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 8191291194421656813580) (lf 3408183) (lf 3408183))) (node (node (lf 12886179984) (lf 1117009263874179096) (lf 12886179984) (lf 12886179984)) (node (lf 125908377247941) (lf 1026940568519524410) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 1130517867088445482) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539307) (lf 8191048005539336503318) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630618117) (lf 100064886734902) (lf 999889283538419748) (lf 4630618117)) (node (lf 26941055131685) (lf 819749694074175532) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 125358016593996) (lf 16040730831) (lf 16040730831)) (node (lf 7986798647) (lf 7010456377123196321800) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 1117009265149542484) (lf 114361021104176) (lf 1695883)) (node (lf 1387137825643986964) (lf 918833288486420532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122609976631447) (lf 15301853284) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162391) (lf 7453151215494289850380) (lf 3162391) (lf 3162391))) (node (node (lf 117657878806662) (lf 1026919677798285336) (lf 117657878806662) (lf 117657878806662)) (node (lf 11732417495893935570974) (lf 9150539923744552026166) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1843409) (lf 137998776074262) (lf 1843409) (lf 1843409)) (node (lf 3309887) (lf 6493992585651732906004) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 125352782102552) (lf 12013887651) (lf 12013887651)) (node (lf 12101532530700077006856) (lf 1032250) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 1630363545429098538) (lf 138002265882680) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3416479) (lf 765694403783507990) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 105562444922938) (lf 93469628776486) (lf 188423)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556881) (lf 136353669906516) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056411) (lf 7674593206973476683784) (lf 2056411) (lf 2056411))) (node (node (lf 1187977) (lf 1035951068658057312) (lf 1071964470836232248) (lf 1187977)) (node (lf 93696104730989123407855654) (lf 1008905281033994292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136354475966664) (lf 1130494775062216712) (lf 136354475966664) (lf 136354475966664)) (node (lf 3490077) (lf 738667308461096972) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 1116992771199516696) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575613) (lf 1035927978309894198) (lf 12953575613) (lf 12953575613)) (node (lf 15772442787) (lf 1103492969715548186) (lf 15772442787) (lf 15772442787)) (node (lf 3342673) (lf 8781442893991406600212) (lf 3342673) (lf 3342673))) (node (node (lf 11611185285) (lf 98966515908636) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 1008911878103760960) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906676909) (lf 1103496271471706186) (lf 15906676909) (lf 15906676909)) (node (lf 117656804573208) (lf 104463671476246) (lf 117656804573208) (lf 117656804573208)))) (node (node (node (lf 352267) (lf 12886040640) (lf 7674755353052736733222) (lf 352267)) (node (lf 16040583343) (lf 8634085127377715462188) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 136353804124246) (lf 14430150867) (lf 14430150867)) (node (lf 991329) (lf 909801896486043656) (lf 991329) (lf 991329))) (node (node (lf 14161207443) (lf 15704612970) (lf 111063425695806) (lf 14161207443)) (node (lf 66524279136309) (lf 963870381587251254) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101305045) (lf 1130494775330652172) (lf 15101305045) (lf 15101305045)) (node (lf 3309867) (lf 9395699724) (lf 3309867) (lf 3309867))) (node (node (lf 12684861589) (lf 954873077803057176) (lf 12684861589) (lf 12684861589)) (node (lf 46734412161093) (lf 1116998268757737530) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229124) (lf 1130496976098770982) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408225) (lf 8781532965983954173972) (lf 3408225) (lf 3408225))) (node (node (lf 15503581351) (lf 109961632350236) (lf 15503581351) (lf 15503581351)) (node (lf 8634058124478159274122) (lf 112163608428616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 974899) (lf 6493884492663606050824) (lf 974899) (lf 974899)) (node (lf 963856091493089308) (lf 8560289131788860375062) (lf 963856091493089308) (lf 963856091493089308)))))))
set_option maxRecDepth 524288 in
private def p32566 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c606a91631bad4726041865f0cba4722917c17d033d48ae1128bb2a44b00a411d5209833614a28dbc0e719ef14fc0d34993810a46da386cddd0cc6198432f865d04f61c348f6922524560d341a882e9040233dc6818da71a7a48240c991e102ee36c40cd8d210a6e14a40a38daf088236b421385bb080a264a67bccf7048248a632e8a8524522a1a67bc65d1a0a33e40c58cfb23c205dc67b8147245b27044e485e5138548ae6ee92250e1a47b413d8067069a0d4417482011b5634241a9865f048247642168433087248ac06380e7033a14a46f6522b8cba207c40b85e5102948a62f28a8ca44f017c01980cb029246c28ecc07f048203348ec52258e1a47b48e58ddd1b26340491380cd00f609ec912834d06a236541a982d305d234ec8ec9221048a33841038d6ca44f1c348f691cb1a0209ec33186610cbe0d341a882e91b2a34ec903819323c205dc6d0819b1a3a14dc29481471b3e11042138d9d080a2652912c65f086610e46cf85371b41488e07580f12332354a910c05f01a2052405986ab0d5e1a1c34686970d86487e03780030269487606a84332369486e047828524331a8c90bc7bd0e114856044843b018d484e32e8b0b148a08945b05211a3fa02ca51aca350165483e3d886c2a41b19745fa8bed0bca2fa28fec6c3147b1ec43574a358d62459c09a470d84f6036451a808323f6019c6ee834d06a2031c1a982e923e628f411e91fc8d1f1a3c38651fd8cbe19748fe9207241611046ae818b1a8e16ec5db815b1931482e9058d65032634d2905c18b031e352a8fecdab1ade10b48ec80d1040e33a28ecd1b500be350a6b7c07d00fe354a68cc0d501a233ba51ec1b1009e020c33286610c3a186c30c860b014e46bc165810503de06dc10483910afd28d613d808323f6019c6ee86650cc2187430d860b04c647f41a6835106a60b4c17482c901b2031c8f991af020a35bc68c8a3523b20ae469f8da7147a355a8ecc61d0c3604146908d151a2e28f60c591d8946b197451e8a370402179451a51d980fa10b4041861b0c32017c07891b501aa034490592051b824764672520b8106186c30c8cd71a5e4766022843b014e06dc20c83769a33353c8ec8d189adf35bc8ec9207047e48266aa818b1a79481e6a9818b1a75476669b818b1a9d35be332866104c646bc30e860b05920d4c6b791d91a9e346603e8d189adf35546b78d3d1b4e34840789204a35f020c0be91aea40b017c15c8147061e04d4901d2010e494766041823f1aa634ec6ca805f01e2480c0518031009a011468e91d919c1480e0be8d1d0572051c4a24d19885a199433082630106187430d8d6f1a6e353c6b68d7100be03c490180a7014610040be81051a3206dc0a3836707c604d46bc86c10b761a2c3a683dea407017c018804d008a346466e91d9828e4762900c7bb0d7d46c603780b323621a5a8ffc7a10da947f613d81f906a147ee32e81b9047545c68b88284a3f3018405991b50d5e0d4c346834b0dde0b4c0f951f7a37a0d4c169834aa3a7474c37551f5831604d28f9c17923c147c601a814b00dd47be3dd86eaa3db1994330865d23d3099c135808704ee47a28f5c26b23d306cc11d51e78da247963de86aca3c709c41b0834ca3c3197c8efc08502cd46b630e861100ca019c17a91aca3bb03cc09e51db8d8a1e8437851d981a2475e09a806f23ab1afc8e9c7bb0d2d47463de86b8a39f01148b151cd8f821e928e5c65d2383021c8e051c9881e0fea8e3c6c7035e07cc8e2c68f0de51e5e3df8796a3871bcc059868f0d6546de32f91b6a38309dc11b51bf810a46da8dec1af03e546ee25d852ca37314d429451b781f605aa8dac285016646ce38391b18f761aaa8d7c04d014546b60608350a35702e41a851a99516469e33c8a8ca34b07948bb51998cbe1c8e042816a8d2b1a5439141bda3321cba0ddc1bb037a189204cc0990855468e0ab81708e271efc389519f8c5a467a8d0c63d0961467e15582caa33b0314295519b836a00ba38ec7c10e391dfe3b187bf0efd46663e08710a32f11cc24b47a982660b823b2c7a90c0d1b7636e86cb8f6e1d92349c6930d951dee3bd87810e6d1dce3e08772a32b1d843b6c7c10ed9464e15e91918e321a4c3b48496a31f461c312518d857a462e36e87158f6e1c528c4c47709cd461e014802b0ac144fe30c860d227d4616193866e88db09dc119423584ea08d2231c463017611b28c1c4710929460600b802b075145fe04381b304ee08d2128c1b304a208ca8bec4ff034145ee28081a0a2f30b1407b8124a2ef18b419182c8a2eb30fc624859f188545ce14491718dd645be3dd8706a2db0c94337516b817606828b4c06301be01e28b3c7a10d8906de05f80c3005d06d60da81b70c4945963228526a2c7018c07383cb00f1458606f819ea2bf1114063449181f212428aec501084d456e06f81a0a2b3037c8abc063078a01e28aac4e10a6e450a8a9c0f3024d4546280842aa29f10f4235514d8cba2eea8a5c3632293039414e514784e617da8a2c53d0cdd450e67684e319e114de29b843d0a510f0603180e3078201e28a0c509065a19ba89fc327227b1424337513b84f208da89cc1b904651e163df8784a26f1404337446187ae13a222dc45b08c2031a89ac483090a00ba899c2a506660c6a898c1b904ea080a1dec44b0779) (ReplayFast.packedGroup 6 0x146e2c58cc2815f28dc6ee8437012e36ac386865f0cba187430882f5069646ac8ee8353017a031413b868d1a7634fc2dd80af23b233e48f98d35136208f411f8d37009e028c0cd85291a96138c28d8b4e9363020491c451b8cca197c32e861d0c1605f44d882cb05fa2b52057cddd012e1c348ee82770d1a34ec2dd80c50c22187417a834b1b56197c32e80af23c247cc0cd91ed19f214a41208d4b1512146c53c40af815e377404b870d23ba09dc3468d3b0b7628dc21b80811b56491469a468d8e1a025c8ee8277018a184430e82f5069628dc6ee865d0d1a062c0c98d1905b2455490385bb16c1455632f865d2332478407a819b0a52368469885bb1ad7051c4ad4d198cbe355c6b58dc28d1b1c3404b91dd04ee02f4308861d05ea0d2c1a991ab146e377421b80811b56197c3468d9523b234148f98d5701e2346429b8dc309c6455406891cf19c945560d7806123f202cc11e823f0d5a35c4345804f0da2028c0b6815e9a333774386809723ba09dc6ca85bb146e10dc0408dab1b820354922468d8e1a025c8ee82770c22187417a834b06a628dc0308ddd086e0f4c0408dab0cbe197416c9221244e487467085bb23b246f45a78cd50dde47cc3468cdb0d5e455468c80b2a43b477413b80bd0c22187417a834b06a646ac8d6843707a61994330865d0c32085413181c32462487491f92230b7647645218cfd847e33f291fc04722d1487610a8081079a363c2dd8d6d1a02367c122921ca447488c6b692051a3948c630e861b0c3247cc02291af014e0414017807907120dda913c6190c22164c6c785bb1b4648262c58b5c9b1f19745b04a379bba10dc04080971b561c3432e861d0c22182c69c92191afe16ec17a8d83069646ac8ee8353018a28dc904922719be08546c7865b0caa3332913c05f01a2052405991b5244e1aac11e8cff0d0e46bc34b8d1b245700d403752098cbe062c0c98d511b1a35ae90491e0946f360c6bf86650cc2197430e860b04c635ac164823f146e290c17e8932a43309dc8eec61d0c220bd41a840978e1a197404b808704ee08dc11d923103a6086c1e791dc812f1c3404b8d8694fb486404945e78f7a1a8a04bc993012e48fc6ae8d9b1ade06bc0308dab1baa492c9158ddd1b56197c2f385e524a232548f68d0914fa2954066924ea4a336ac32f8dd7193e2efc06a924f82b647e2925cddd0b16376c6d5823f048235d46848215192a375c68c8433248a17941128bbea48b06bc030865f0cba32645db924502b61a1c05987070d5e0a3434683530dde0d2c921c2d3237948fe4c98d5d0e1a361c6ee8d9b0b7610dc1e989931ade025c6d5865d00c206bc2c59239247e490c92286870e0e0a34924c67d199d491635586f70166056c11652438cbe197464c523f847a264c32f865d0192035406880cd1a12375c64c9155248e47241e68ddaa47306bc03085bb245708a437b86f90d0e1a2c38386ed237a0b4c1a591cd86a60a1a64dc607239a1e0a338c671193548a602780a2a3bb47b403280452491293e11486ed147b1ef437c45e9947a1bba1e5c0612465025e38686190c22166c92580970cba48ac6614097949e492c03f870d247a184430c859b132637746d580971aa206bc91986eb0dda1a1c34587070df208a42dd8d61192a358c06a923e812f492c8ee8a4f00fe0f2c386923d0c2218642cd8ddd1b5648a4921924f0106264c32f865d248a330c64b8bb31992025c8e480a10bd234641fd80c52471493e03f865f1bc22ec46c480d5035e47e464b815b176548a69258a4f07961c3491e86110c32166c4c98ddd1b56037464a9243248a472491452438cba48ee2dd8cc2a4533624676923301a245ca8eec70d0c2218642cd92291bb9293e1e58dab1bba197c8ee8a4f086610e46eb85371bb147764c980c901aa03440668d0f19aa472453bc53f22b5293e8f6924b00fe1c3491e86110c32166c4c98dab0cbe477405c80bb069a293c0ce82410a5229da8eed1ed24961c3430886190b36264c6d58ddd247601fc91e89930cbe14dc53b824123ba293a53bc07f19fe33ec68892432465293e32f8a772472293a925c70d249648c46cd51dd9326019433286630a7e069c0d0834723ba0622926c6ab0f761a82918c65d010e09dc11b923123d9492e1e580650cba366c0438277046e08ec8f680192493035c03c52478106011405152458cbe325c5d981571441472603280790cca198c35ac045008e06221e5c3cb23da472c6cd83cb23da1c3430886190b3636ac684824115090f2e38686110c32166c4c98dab1bba0f2c9188d6f248a1ad468c923a8d6b1ad464ac43b23911ad632f865d17621ad40688cdb19da45542dd8c94976310dc6ea46b5a47a197c32e8d871aba375491985bb0dde2ec464a868d02b64902348c0b30d221ad2922c70d2462366a921c6ef031e1a34920c6af016548c6041865d04ee08dc129821887971c3491e86110c32166c4c98ddd1b56197c32e9231079623d46618c97176633242f4923904ee366a91cc993069a0d441a982d3051a1c1c34386ab0dd602cc0fb923887970f2c91dd23d0c2218642cd923aa47f19746618bb3044a0a2291ec0611b0d48ee03f865f0cba375c2198cc3192e2ecc11282890e0e1a1c35586eb016648cc91cc15b1aa148c66d58045246148de0fa9235835208ea919c1af03e9)) (q (ReplayFast.packedGroup 6 0x1974480833706662d92480c61d0c220bcc32e8d4116c236d4332860b0c3a184432e82d905f60c0c6c28205041a0b244ad46eb8cca182c30e86110cba4534528829705222dec1a686eb13260bcc58483391a8236d416c82fb1b0a2aac10282c88dd735643758d568d731ec437791bc854f0a9c35c475186722c22390c20505e11bae8a686650c161874308865d06722c241788205041a0b2432d8aab06122ee235cc65d176d0b6e2c485ee854f1874308865d054e496c6ae8993063e0bd410091e305b50b7e8f18d5485b717c404b42a985460aea153c2a70552356411e833d0dd6365a153c2a9054e1ccc3db872105a60a943a88993063e350435c8db505b6240416f46b985a60c7c4c98d4105b236d219ec0850cba0cf216fc99305a60c7c6a0805f010a08f430586110cba361416f8a9f1ae6081c0d88209040a339c11c865b1b5249940a48d9701a209040378d070d32498c3de8d250d7203b493382fb05fe2fba54fd1990c3a199430581c505920b4c18f8085047a184432e802901ea08e46928d97057208fc55a8da9060608344adc65b15d92406169831f010a08f4332865d1b6a0b641b28d85052a08148f982371ae6341c1218d968ea30b4c1548d59063f496c1a842a9847a19744ad82a905a60cec4828901063e354c11c80290372354416e813d1a690c7e32e8905047a264c18f833d847200a48cc431f9a760b5c6ca42a992b60cc411e86650cbe1874308865d063e0cdc154808513260bcc58f8365052a05ac11b80f51a7636546b58d1c855308f432e8d53067a021c154431f92b60cc411e865d120a0c7c4c98d53067a0aa60d48238854f0aa4198895b06420a9c15282a3067a264c04286650c16197c30e86110cba0bcc54f82cb01ea05aa19ec23d0cbe19746a98087047208dc00c802d036606e405c80c504da09e41ff8d4f1aa235546b48d61048a01840f98081086e33ec37980a70efa1004359875107be0da46ad84191ac60354059833d199d256e1988ad515b62bbc19b8ae7047a182c30e86110cba355c6689213040a084c178865b16c60c2c4ad52138cca19741b28bec99a31994305861d0c2219746688365156a2c7c0f282f117c208041048be70cb6359c68bc59f17dd334630e8611040a0bc49094ae7847a1994305861d0c321844330865d1a9e08fc1218d5519f60b2468b82f10402083432d8d670b0233445708ae70b3e2bb2668cd57047a334268bcd570cba2a7c668c2b91a2d2bbe198865d16ca33446a7823f1aaa1994305861d0c321844330865d05e20b241068aef0b02072465d4cd18662199430e86110cba0bc46ab82051aaa0d941aa8bf095b72b5432e833b06662fc456d83310cca0d946ab820505aa354256dc60b0c3a1864330865d1a9e45dc57781c9197616042d88d5705fe334256acad5067619746674ad586621bae4c9823d0c3a18441799212863f1874308865d05e62d92154c6650c16187432e831d063e0aa415282a30dd62bbc16582c9243a356492d8ad524be336a56ac23d04223554120925719f51bae11e86eb24d2497466d8ad519f6090c1208d4f0422355256ac08301ae491c031925b0cca182c32f861d0cba0d3406391e324ae066c04b82cb15b6111456a85111ac9345e92b8d16a4d308f46ac8ce724c2341c06b8179248d498612182411ae608446d446eb8cbe49846ac8085132635040b591f301ea341c69280cb028a499402e806f0d2e1a643dd87bd0dd61ae48de8d8524ce341c12182411ae608146d45267810a197c9318d25022605b40b35263810a197c9315265810a197c01980351a0e3494931c0f502f605a2930d25b24ba497e1a68361047a35541208cfb0cca182c30e865d1aae495c68b82cb0296250a92ec6650c16187432e921d1326489c16591e31a4234f46d381471285496e13f8271012d489e4c9861d0c221974141809704fe0d4491382f4a4b30a9419d831ca4af03648d752558cba09fc21f85f4a4a7354c2dd8d60a287450c66d52518cba493e22285f4a4630a0c04b827f06a2472c9158283012e09fc30e861105a60bd41a6835324620354922924b887e375a922c65d0be948c64c982850e161ec4377923d1ade197491881f7247316242f85231a47a19746a885f5085a11148da818f1b1948ae141809704fe19741a89227840217c2911c0d7248d487607a919899f30a8c67c51e58166479437c4ddb8f761bda67ecddb19fa340290cc08704ee197411b823b047a06a48fc52178cbe19741fd840f080200cc04852098166481e2f491bca3ef1ec437751d99a7634746709155828a04d26f3c0d1019a335253cca791af1376e12282411ad934de3d8869a8d0f018491540af80be02cc8fe8138812f1c346c380971b561c3430e861105ea0d2c8ee80c504ee02bc6a186871b7528de06a80b28d0f0d4c16c8d9b00c246f437586870e0e0a3406a80cd081d02be386809723ba09dc05e86110c3a0bd41a58353235646b403080af1bba36ac33286610c32351c6df8a3705b206bc0f986eb0d0e1c1c68c828d01a203346768d0d042a098c0e192309a33186430885932412379a67cc2bb037a0c72397c7c10e5d2d3e2c58dda94f308f411f91cb1b3928de90c8d9c881f197c32e808907f634242078dd68d1706bc03082290dee1be4343868b0e0e1bb48fb828493631be4346d2170511) (ReplayFast.packedGroup 6 0x366c20982771b91104e6cd815b24be484c32f865d011208ec01683fd08020ffc21d8237047a17a40c7807d00ba02cc35587bb0d421d648fc8d090826482428884511bad025692f80890cbe197404a80c507fe00b46cd826d0472485c06880d31a0632546d7521782b6197432f925f01120ffc1b683fb0bd2063c6ee8677241211245df807d00ba02cc35587bb0d4202240ab9216a413198c330842b014248245144095a4be484c04a526396c6366a909c0890cba032406880cb01a6484c11d801f018e10ec6d7824f1a1d02560ad865d0cbe497c04485e9031e01f46ee86771b3608dc11d802d07fa0254904c157177d47e60198092812b100411e805d01661aac3dd86a1012a34240508a28a38708342c842db9a6e1bea0adcdd905b647e413c827d04e60314271818f02b601f49048c951b36340c02e91c31b0d340e06880cb1a05482613c827d04e6031402e8d9d1b5a362406891c3835e19742f785891a2a14645df42dba3f209f4062865d24120b6c6eb818f00fa017406984312386361a8fcd1f924bf138c6ea520989c6497a0adcdd924c648240ad843f248949ae01080c682b7498c0ad920984fe37220adc15b23f3110c922415ba4c6138c8fc815b00fa48346e68de104fe0d4421882d323c636b49108dbea3f337649318dc924aa498c6e4827f09c6056c03e865d23f249a46f08431241147e693184e302b647e46cd843124ba3782934c4430be9482602e8dcd1bc209fc069835105a60ba49048d88a4cf09fc2fa51f980ca198c32f86610cba47e4044844307f649741ff8d9706da09fc215926581b2031a8fcc07d0cba36746e68de1010e09dc4ad8237069a034c11d8d89047a06a48fc82971b59498e271831724bf366c6ea925d810e197413c823b005a197c22183fea49b162468a5235887e48ae32e82790be9487e29f846aa42736846808d9f09c632546ce46718ce23732007c3170cba003a906cd4b09c6351a8fdc0b30d561eec34b807087b7059c9298d68801f16ec3398bba801b0c5c006800f02c20f6c1164bb1976237728f3c6ab0165470e0d78d14a36746cc1464d15a38607d2338c5bb0ce11efe68a80b28f4f1efc3d38606a3af06bc18b823d044d2d4e32f8b5306660ce45d44bd98cbe2c645ec833b16e9378e02e8de2a2df0c5c19f514d9a6e1c2a6f1c03700dd35ae2c485f89acf16ec6f14d5b9b9a0b5c6df4d4180ba345c3be86f303e6002c00291d69a2f017434f86c7243d17a621c8ddc83ef17a40fb4b538cbe2d4c19b8b009a2b1ac439ec7a10e7933ee138835099a303c40c5807f062e0b740ae8ad5241e1b4a359c6b3044e1df437f4b1f83662c7a5f8c065097604fa5f3c18d00fa2f9a127c0830cba093c11b4bef84e617d25f3c33f02ba1cfc5f0c77d0dad2ee692680b296f71ab40594b65862e02cc8f3815c96c7021c4ad4b1f8cba021c126823895df19e465f4aed8c3218442cb4ae7828a348a56dcd370d492b560788134956b11dc28784e6953f09c41a64a598cca198432e826b04d2293e136823a92b719744ad47318f7e1cc2521c7a10df9282e37f877d0d51266e04180db04aa48a2348c6910ebd256e0dc8275047524964928109021a282a492c99b021e24923bac7bf0ee924ce35980b28ec735644c98d408ea3478c8f6468b9a6a487468a43359a7e264c6ab431f8f7e1d8a153c2a3057907c6151831c82cf0a9c375831f03e21a2c19a8da90cbe05ac0b391f301ea05b46838d2500f6033401d808f0d1b1a343514335932619943a883350c3a184417947518c3a184417983530cba1d420f8c31f0cba35640f8893306a61d464ad8751229924ce18f8d5903e21bac332833586ca0cd237bc6f722de0a1219ac65d066907c60f8831f0c3a18440fe82f0920719745288a89066e2962480c1af10f7293c8de41f1863e1bac153887b03e2354243dcd590d16199432e91fb10f608044808a5115120cdc1b28a58920335546ac86650c161844330865d04c608240f08d5706ca196c6b3835517c2345c5f3487b9aaa3564332865d1aae0d941aa833592b62dea0f8c6eb063e19940f8836506691a2e33286610cba021c0418267102d0cd63758d55063e356432e833516f60d546ab4335863e1a2c0328d510dd635546ac82a7066a032406880d5019a067c0d38cdb1ac633ec8e4808308b50cd64ad82d300c2197443d8337066a241448086f30efa1acc4998903016524ce32e842d018e17d40738d690866358a480c0610cba240243dc0610cba21ec142870b0f621bbc480d1bd03e648d46a9468b9aa2356430e86110cba34d417c82dd12b62c2218fd25b069a1bac153831f1aaa48ac6a88061246247b4041809724b619741a991ad01b20d4406382d3088610fc6b08d630102035434582851aa61c2c11d87b103521bbc0f9431fa4b6199430e86110cc219740428993063e48748cc802905ea08ec8f9922b04ce24cc69e8d21028e369a375c2a70cba1bac14b8a868dd70a9c375925b06991bae375865d120235645218337199d290e37589011ab2290c14b895b052218743088a9f04020bc254fc65d0be248346b44a438cba2a1a4adc65d12b60ccc19d8bf092b719745b28337163d24064c980850dd6197c30e86110cba0bcc48082971512290c19d816b1a8236d407a8d25028e24ca480c65d17da187430882f30dd6))) (q (q (ReplayFast.packedGroup 6 0x36c20d4cdc9012a003406880cb01a62f640d4840f04de482434d80c90cbe197418b8ba310ca49ac21e8671252a359a338c09517b2103c32f860b0c3218443308205041a16046f985910cb62e7c5d0859f174d103e34d8095001a034406580d317b206a432f865d081e49e46838ddd1ba23254338440f812a1a6c18b8bd90cbe2ea432e8ba30c3a1864308859b174217946c882f1081e371a34dc00d01a236ac00680cb24fa003406580d30d362f6494141a98cbe1864308865d1b5e373c6f781a9062e4a545d18ba91bda16ec2f28de11742110492e859a97b300340688bd9087e2fbc6d54bd9801a034c06580d1012a1994305865f0c3a18446d78dcf03520c5c5ec8205041a0b246e0865b15522e9c185896697b3373c32f861d0c22362c1788dc1081f0b54580400d801a103c04b840f192e10b493d440f9b922f6432f8537081e37622f4c16d033d103e04a800d1932325c21685e91ad62f6418b92070446199432f8661081e325412082671499481e64b84351ba92f6664c8dd696a72d4c5ec45e9992e326490385e8a46b197c9368df0a45710b4915521786aa0a32903cc99249648ac6cd4c99992e10b42198ddd24f632628fcc31705ba2c0264cc4331bba197421685f504f2366c04a865f246a372264bc00d1932025c64b92811b91325e64c8095192d36ee32f927e992f18643088ddd0b36325a6b5c00d1b553266006807d02a2326413f835105a636ac6b5924d05d211146dd920b2442350a6b5c00d1b5649ec13f835105a601f402e84451b0e37640c792190166481c6cd4c99812a197c64c8b63242e493264cd28d23f201f432e8d6b1b0a48ac64c8d969ad701f402e80b30d5a1ef436891f9012a19742f78d6b062e05840058b1f1b0d35ae6b591f980fa017432e80c5088a475c05986af0f621bbc91c8d8700ba48cc91b4c99835e47e264bc65f0cba327c64c85e5192d1d366d492951b6517a62f4874d1bb1497632f8ded1bc24974294526fa4de366c9498dc91bb24a5632f83170cee2ea2949d24b1bb94a46222843f1bd94a3e2dd8dd4801b478c006528d831a3722006cdc9001a4a065b180950cbe366c91ac3171749485e2228dc91b3629f46ec51d7831a063c6e8400da3c600320fbc1f7016500360068dc88e9b197c2169216801b1d3400692348e9b4a043a6928294fb0c5c33a8ba88e9b492c006c00d1b910f863de874c801b0034216843317de3772006c00d07c229f26e9c08704da031a53ec65f0a5a12bc53e8d868d4302241fd43e1801a361c03e818d00ba02cc35687bd0e9a1be435587bb0d42110406280bf012a19744ad8dd51ba60f841ee85bb000e475a006c00d1b914a2e2188dd8801b0034940c09517de4a02944c0e5018d4a1e02e80b30d561eec34b8071000a3452942c0e5034100366e4809500ba0034941c0952503197c6ec8ddd24ff19dc64f400d831a10b406280bf00fa19742218dd51b0e02cc35586ad0f761ef435086d10df21d346e983dd000e00348ebcd9b02b608dc684823d0125374e05d80bf00fa100420184051ba634240ad80511b36475c053527d9a0e056c6cb52718c3a18441788142a42f14a42998dd682ab197c9364095a4e2025492692170e1a055204ac09524e249f40aa80970cbe14b430e861104e20d4425d82f4a4fb49c40aa927b8cba499a0aac1551b9149e632f85371b9d49de32f865d24eb02241ff5273a35a031a938c155012a11146e48097242f055490b526f887a375a0aac0950cbe05548dc526b80ce09bc0634155812a11040aa4d758cbe14dc6d7469b8cbe14dc0d4cd0f02b6367a0aac15501a6032c0688095087a06a46f08daf1a1e056c0078d9e82ab0554044865f0cba025422083ff06da374c294852f07f610046ba803900ba0edc038869b0f621d7422a5263876e113292ec0890cbe19741ff836d00420fec330826f2412031c06d915094fb29f425d8d4282ab375404a8155085e48d632f8d7482ab055491a800f1ba948d604a895b1bba48d4926c65d24d548d604a895b02aa01f40c6865d1b0e06bc6ee91f98bde2c7e02e924c94fb063403e91f892b711146ee41a9887a11146f74155831a025403e865f0cba0554044844107f60ffc200802d06da06a46cd925d047608e4136823d1bba36ac6e984330072103c53e82888353197c22080890cba0ffc010802d00ba366c4ad823b04da02cc0d48d8682ab025491a8bb124c606346cd8155031a01f46c3805d01662c7c06081a9810e1abc3d886ef0d561eec383805d0cba36ac144823d047200a40d481f305a60b7409e8d429aeb14dc6eb4b1f810e197411b823d0d561eec3838dab06b20a120aac08700fa0174059865d04da2c7c0ad8237047608f40d48dd50d5a1ef434486ab0f761a8403e805d1aea342401b8154a4db14cc29452358cba111491a926b84fa17d291ad26b1baa366c21792351bad49ae222818d1ad701f402e865d01661abc3d886ef1b3648dc13c8d6aa46f017432e8d871b36021c13c9236a4bf11145f7c65d17dd47e607882dd015d0f5632e8bbf049f17945db4095812a37620adc26d049d05568fc808f07aa0554008409582b6025492f80971b91497e04a9216a413022432f865d2411485e8f18dc8812b056c04a83171bba19dc5df521386da036c2155209887603a493583fe88270b546e34095812a) (ReplayFast.packedGroup 6 0x4f407584131b9a36246f58137062e2d3c58344138c2218642cd865d082636146ee8b4f2475104e32e831717ce104c355c5bb176d104e2098d908d170bc409e42e9888e11246ea8dd909c649ba16fcbef04e6003430c86110cba0ba416f8cda85d311140728d9b00ca0034332860b0c3a184434582e91ba236346788317081e1aac1a982f11b8604f416a80eb01e6252c5f38d3105960424548468ba47a03940068ced1b9a362420786ab0d1604dc357c6b90e751aae0d3916109924722345c353026e45ba174c2e91b35103e032927087ff003467442e985d237221fdc04522b10cd6271800d0cbe29f467342e989c6197c53e42df842e05562cb85f0826f362416a8dbe801b04dc8f18155026e0cd491382df026e0ffc3868335010a09ec03391e1069a0d440cb80c7088a0ba40068d3d032636c219ac13705be09ec1a882e916c6003490581a917450b7e64b83ff026e025c09b899304fe4772006c00d07fe055609b83fb012d003609b800d05be478c4ad400d826e1d3413d834d00ce017432f8155010a47840b5921d01d6065c063842d001a02cc03f8081081d003609b827b06a20b4c02e86ab0d5e1eec3d886970d86003409a814915cd003609b827b06a20ba4006805d0d1647c419a4155826e1d3413d835105d20b4c5b1800d1ac235bc6ab8d3507fe35540aa92208e9b04dc30e86110e9a0b7c4c9895b05ea33ea16fc0d1026e003416f474d826e1d3492d899323ba04da3a6c3ff001a35546b08d510e9a05562168435085e35940aa8d628e9b00346b08081026e017405992190d5e2e8c6a987b104fe1bbc921835087ff478c09bc1371b9106a6222924c826f06a400681370e9a2d8c5cf8b1f0cba197c044800d00ba184430d8ddd1b5635746cd80d1132605ac03f802b07fe0ff4216843b088210040598dd71bb213043558dbb0cee1eec64087590a1e11425cfc44324991d3609b800d0e9a2c7e04a8441173d1d360d4865f026e02240068dab1aba361c068899302d603d45d043fb801a110c93b802b2332357209bc00d02ce04dc1fd8b631746264c64a8dd5026e0fec5b18ba30cbe02140b580f50352256c4c9805d01021d345d880b28e9b00340b38b630d62017435587bb0d2e2c7c2dd874d1a392c7e35587bb0d2e01743a68d3287f7325c4c983fb0322350a1fdc1a9192e197c042816b01ea256c4c98d2f026e06a464b80851326256c32f816b005203ac07a83fb163e2ea421a8437085e48d46f74ba9867a020432f808502d603d4075895b1326017405986af0f621b0c5d4808100ba02cc35587bb0e0e08f41444ba980ba34f46908ba91b012c7e32f808502d603d407589931ace343a358cbd91a9919c66d68d930b7636ca1fdc65d018a08ec64c41378ce249343388b9f035219c464b80851326256c32f816b01ea491413c80eb00ba340c29684af163e35fc69c8d1b1b1201fc0a281370d7e1b143dd87a10d2e1ac41fd80b2963f19c432e85ef0ce2197c681852d095e06a464b80851326256c0b580f5248a09e4075805d0b1234ec919807f035e1bcc58f877d0d3e1b1c1fd8d4705ba04e21fdc65f085e14dc1fd4d039b0e06a43388c97010a264c4ad865f02d603d492282791a7635246938d029a9319742f74d27835e01fc02e8589163e48cc21a86f31a9634c43be82dd028a345a5d0cd431742349a69dcd1d174234ea697cd891a07351c6958ba185ba05146a04b9f801a197c8dc809492b747cc6814671801a017432f80bf085a10fc2228b9f012a325c4c9816b01ea37546a18d27010200d40a291b087f72e7c6c58d491a5e051434341a99b9219c4331865f0cc219740d48d6916c609bc5d0895b1746112404483fb07fe484c9354d698352003432f865d1ad202241ff8d5d005605aa6b4c671035200340b3865f192e02144c9816b174203ac07a826d1a1e4a3c4c98d9d1a7606446b34d0f80ba35346d28d9103220b748e38d0e9acf197c042816b01ea03ac4c9800d02ce017404084370b7635fc68e8d3b028a0b7409a86c50f421ac405980cb23e634025d0c65f17412e8e00683da92b700340b38d631ad2482492941a9801a06a406280bf02ce197c32e92931aba05ac014823b1b3616ec6ea92091bad06a606280c3017e19c432f86190c2206a464b899302d600a45d141a9801a06a404a8d668353031405f800d02ce256c220928f0351359e069842d018a02fc02e865f0cba325c4c9816b005203ac07a823b1b36361c6a18d2700fe0b740a28a34993310b4006816700ba326403f80b30d5e1ec43618d0f0b7636246a38ba91a55343e02e8d4d1a662ea46c84c99885a031405f805d00d2103c6bf8d3b01020b7405991fd23b1325e0068d5c9747470c5d14c95832235346a38bd98b7634ea5d4c2dd22a92e8e30e861105e6080a338c6711b912e86042816b003a4a22338c65d04e61a6c5cf86710be92e7e00680cb01a6343c8f98d628ce300342228095085a02fc338807f00ba02cc35587bb0d2e003402e865f1aba264c0b58d4301ea349c3a6c035028a01ba34dc43f17dd19c65f78273017e06a6006865f0cba35740d48d9a881f003432f865d1ac236740d4d22502d502560c881951a96264c6b2400d801a032406880d3012a06a46818daf0106025c13f843f24e506a68f18095801a034c068809517b21a6c0d48d750e9a)) (q (ReplayFast.packedGroup 6 0x343328661026e2d8c0078d5919b6354c1ed827d03523554103925106ca355c6a782631aca0d5411f867514b906a60078137001a082c66d400f826e2d8c00686650c16197c30e86110cc2003c6738dcd1b2e0f546d4820f040e196c1b28db51ae6098c164823f0d56138c6e881a914a11aae5198a7b0612295a1eac00d10b9003e09b8b630cca182c30e86110cc2003c38683170d56083c103865b06ca098c1648863101606a4481860b0c22196c30c859107aa0d545bf8aa50616258a1eacdc707aa2eca481c65d0ce22eda431cdad1b7e218c6bc480b8c3a199430582c9062e197c405890309c62934554823f1ae1240e6e18d7b10c70d5411f8a48901736c46d384e315511aae3868317001e04dc5b1800d0cca197c67186ab10160d94672835516e9202e00681a922851aae0068ced0d5633d2386c13716c6003c0c68d6f001a1994305861d0c3219846708d931b3a083c1038da30b020d946ca82631ada0b241aa870d008a495c68e82b91566159c8ac8d988e1b197c6808cfd019a240c52b880b07b246d2007c1370e1a29f4105800d19da003c67a470d826e0034386813714fa082c18b8ae701ca0034332860b0c3a18444318083040a339432d82c916022a44554c65f16ea2e9c1848aa896031874332860b040a0b240068ce519ba020c072865f052e49ac92b844519ae450c15c8aa895cf09bc32e858f0be1218e006869b19de0394331865f0cc23354213840510c62e2c548d143088a49aa53ec13716c600341058ce094a337742dd8b631b2e36a40068ce70cca198432e82071ae6098c11f8a869497322c33e8bd4946f081c131485d8416339a386c20b19d90f068f2822c826f199430e8611012a04dc6ac8d5505e20d946ab83550e190d66043913a826f04dc6e4435780960f0209bc137012a1874308885d1bba0d5c17883590e1b2df45fa833b16410d5e42e861d0c2236041788da705aa0d5c38649f185d20cdc59c424f8cba27c419d824f176527c65ae85e51b1d259e8d980b28d57003432e8ce1062e1aaa42ec66506c9202612280cd23691c363398b2483eb01840fa46d1810e1994330865d23d608da09bc095031a01f433286610cba04dc0438279046e08ec11e801f036609ac06c922b018e1b4421f8dad1bc248f406a870d1b7d1b463308665012a197409b808704f208dc11d81b304d6036400f823d031a01f491580c7088a48f43688a7d09c64a446e180d50e1b0d548da42278b5e01e20aac6190c2219740aa4137812a199430e8611044e36b46ce831705e20d946df813706aa2bda359c0d5086202ca19ac06312cd089e04a865f044e14dc386885d0d66473c32f8537001a0cd467846b3862e02540c6807d0cca197c330865d04ce2b9c12080cd149a202452884e307b2363405981af0d65217632f85370da11c3632f853713e11b465488db0844f02540c6807d0cca1c341138d8b1afe360421780d5062e28dc2228a4b0da208f41b28d8306aa21748da4a4b9b0235fc6c586650cc61984133842719fe10141208a4a946f2a446c64227812a1c3432f8227088a46e24f2c42f146d1b46022808301be018c33186190c22198432e80a7084201e41e385970bdd089e030818d13ca27c418b81af152237b421780df00fa36c406a80b30d5a1ef436886f9044e08f4923925702da34c4077815c93e32a446d049e58cca198c32f866104ce109c4f2831715ce27c46d78ded0482138c5264ae79a222a462718a7d8cca187430882f106ca2d4a4f8c65f080a292c5c5824109c636c24f2c65f0c3a18446808da11b3e138c2028b8b18760cec1788b2e92cf132403c470d831a01f40068cdf19de3384671806101aa10bc18b81af01661ab43de86d10df2089c11e8241047e335466e8083009e495c06c8cd7014603bc0b6815c8d1737bc6898df3080a45d2207c06119a10ba632f865d16122c041eb8afa812b357404a8dc882b7103c6c785e516d102564b380950cba021c136823b003e1874308868b05f20ba44f28dd50cc2198c0ad84270c2218642cd8ddd0e1a1d363a68d3905ae360a386c15b0e1a103e32f865d081e2d32386c65d1bae34242028b350bca2ce2207cb5b07ae2cca174cdd5012a1974043826d046e259c1ff8611042e1a2c30e82f9081e0ba4386440f8c2218642cd8d870cbe103c5a68b4f1bb9103e2718df1169e103a4f2c0e9087a031a345c0950cba021c136868b0475259e6ae8dc90cba0254043826d04761a2c6ea925f0c22187417c865d010e09b411b8dd909c61c3614b8b528d1700a400f861d0c221a2a16fcbb90125025616f8095251a0f6a04ac70d1ab2497c04a470da4be475a174c4e3241a0b746c642df9b9237546cd82e907b6187430882df05f21c324adc9e5067227c2386c3170e1a1d340078d908e9b0b746a1470d8cba2c242dd8ddc881f19cc5af42e99aba0b7c6cd861d0c220be492f82e91b92186c308925f09821a6c18b870d081e3752386c65f16022e644b381331a720b5469f440f8cc6198432e920d09c6363416e8b0907ae2bec1fdc42707f61082174c61d0c220be4006865f19be3364673914323f10b7e6cd82df07b60ba42074413852a031a207cdc91baa197c8dd83170cba37742dd8bbb0cee3762174c2df1b360ffc20780bb00ca187430c86110b360ba4290915b034e05b41a982f1042e) (ReplayFast.packedGroup 6 0xc5c345815c815f02bc05990712172407484d8fe1035e03c40c5807d00c20a2c786824104521bec3d886ef21960b648de428ba19606bc03082d9237a1bc43d086ef0d8a1ec409a86fb028e08a47b9823d24ad02ce059900d20ca42247e4807d031a0c5c07881af05ba08b437c86ff0f7a1df439c86d722de05741a9816d22c102ce059833d214201fc0d7834105163e6a1a0c2dd035e01fc03083411dba090443d434185ba06bc03f8061062e1a8a19ed061200a3ecc773807f031a0c5c07880cd048208ac37c86ff0f7a1df438486d702ba05b406f828505d30d4c0cf40b381660cf48048fc305d2011406b8083211e051c7a9817d24ae45648b180a522f6178421042e9808a04e435f87bb0e0e0ba414680d522c6429a19ec33d1f36064416e8345035e01fc03080d7237a1bbc3d886fb045208f480a814706810d160d7807f00c2035c8de86f30dde1df43d886c70df604d411480ed047a0d068d78f38867b06bc03f828b862e08b437d87b10dde058603082df237904e60c6806105ba2b52059c045200a02cc06a916320fd02ce7d980f120c20c5c059816d05be41a41aa8be68167035c9238139047a1be43de8709050a0d5483440afa1fe02cc145906520c239748028fb305be02ba09cc07f010608b411581ad047a48a481840af81e20634068805d062e01fc19e816102ba05b4057908101b2093a057c341015e04e428c86c70c160d121a0c5170a2a1efc1a2433d80ba01fc36986d50f621e8436186fd15aa08ac0a2823d24ae3d2a145c0b305be018429b8e45201a40247cd80d100fe06bc0c891bd1a821bbc0a287b11e721bec92b823d0451093e29a81a0816743fc127869b067a41948308e5d200a3b9c03f831701a20634019824104561be437f87bd0efa1ab438487390d52023c0b680b321020a2c1a986aa8167034402e80b30d66146483f834106a614fc0d1433d85ba0cf47cd469b8d3643fc127807d031a14dc83290611cba3ecc773831700ba03440788033048208ac37d86f90dfe1ec43de877d0d861ce4354813922de0d14047851706a605b484086ab8a6a068a29bd0bd00c201f429b8317035e1a8e11686b90df514de0c68fc31cd614dc847469ba00a403476e900900c201ec12089008d170f6411646718a5214ac24384f287b3290c36a433d80fa0b747e48e311f863b3c0688317035e09044d8822c849f093c19e818d05be0f6483290611cba3ecc834835501a205248b78d170c171df439f43d9831a0f643058e731f923bdc0a480cb1a81182e0c6835507b63f0c735853781a205246a043db80c20634357916e87b301840c6807d211e3f4c18b80f1237a05845f086f287ab19b41b2433da0e242e47458fe1219603440a482f983160b646a042e9a1120d5484742df84fa3ecc16b906884fb0b7416a8fd2849f401480e8e45201a40547cd82dd01a205240c88d408353144c538416b8e821d4a0b3d1e3001d04de3dd86ce801f0034332861d0c2219840078151132604dc1b282f302ce06a46768dcd1b5a36fc6a38d5b06aa2bdc0b58b631b3a089451b82e882d71874308800f13260bcc09b866506ca06a46a38d5b1b5a37346df835515ee064402f800d19da05440b380850cbe36248f991e102d634340bb80eb019a34ac12792051b3a35e4368821504f234646f5424fa37a08948b841a99b92003c8f0817723e602040a8861d0c22264c1798167026e19941b2866103522d4c1ec83d7049e2d8c1338d4300be064413e820719fa0ba416b8d711a46341402080cd05bd0ba65208a3f066e291a13ec00f132604dc332836523e6054430e861105e6059c1278b631a8606a406f865f010a05ac00e86630cc2369c33882d704fa0f54063843f084d093e00781510c3a18444c982f302ce04dc33283650352197c042816b002e47cc33186610e9a0f548b18426835302048f0817702da47cc4c9800d0cbe338c66c8de719aa335c02f8191007606a404786a30f7a1ab44f280b319de10d429b8cf08353003411e8241067a338209bc00f13260544042800d0cbe1874308813716c61bac102820b05e6339c6768cd919c2339466e81910b760b5c8f98cf523c205ac34d817701d60d4c9028cd682b700ac1d74137801e264c0a88085001a1994305865f0c3a184417c91f323c205ac0bb80290d6204dc3b18ce71b0a341c6928d97042249846da82cb1ae6296416c868a826f021432f816b00521ac4075801723c205dc8f9815102ce264c1ed874d026e1a6c8b1874d0cc6198421386ab035236fc6a381471a5504de305899302a2059c8f980850cbe05ac01486b10c2247840bb83db042e196c30c82110cc2160452c874d0c3a199416580eb002e00740728353052a031c0aa8aed00f204dc12784571b360ba40ad82251afa34cc6e3868b857228b2127c6630cc2109c34541378e9a04dc6df8d471a56051c127468b82b61a2a358c65d149d1aae09b86630cc2109c0d48d9d1bd6351c6f08d0d00fe064409a8433019e484234dc15102ce198c330869b084e37541eac3d516a50f6e00686630cbe198466f8ced19b2335c6708ce505ba16ec0a38cf512aa1a6c1eb842712a1093e0c886190c22164c09a86c50d861e843d886f10e760d0c1278d91237a36920d4cb530d620f5c0d482dd1afe16ec6c843d587ae06a64f88b12826f017c0308d38801f)))) (q (q (q (ReplayFast.packedGroup 6 0x1acc70d42879ca2217473f422b81aa032483c8045050e05f491f80a5034208ac22e80f316010a1e02280d5019202bc143823d047e029c3c99223030a060c02280a700c6020c03c890115aa37846ef866e95ab115c4e18af7018d1e4e11e9223030a060c3c98d770d5e414a143c0af20f20a1c56a4b1f84be2c2620e80a6850f06bc11486fb23ee07cc1698a3d0e120114031808301aa032403c828712020d4c0cf81a7030a2c245738b009613116c57b89c2960343ac53d8ffa95ef09fc2e84aed818a0d42573c25d1bc2377c4314ad5808a0354064807904360f347c3905310ba43aa559c5db04c50d6e83c835b07f52aae12089b087f70fec52b4aa98de21cac1874a5986122512481cf0114f63b3a1fdc2411e25099603f8a33068a0904770426184ca19ac130435ba0f20d6c0d7807f01b20ba692b817d047a0ba41a2435ba0f203641fd8e1b1cfe2174728804f06b608f4051818504ba33ac377890286b706bc03f835b0689097602780d904ba060c05143fb94b2011406c823d014e488c0c280790f62240455481a708ba0fea554c0d9120201140539223227e174c4e14a91842a447253ec21501b2011403c9223030a060c0538063010629f45488aa5067a0d1c063845722352a9601480fd059607ba548c3970bba44fc2bf4a7d9a8e35143578ffa8f6301143d8807894f70b6453cc74d23b61cfa538c27f018d296683c8a57835e26c2528c57b07591dc63b88762949f480439f4a4d80fe0a141a2870b000a34dc03742db835a00dc11482db00dd290e2ed8266941700f40d6808f141608a251bc23d02da488a519c07f047e06b41a24a2d85a60d3a4f8c0e7034126c64d8822893cb060c4c9c1850cdd0dc64aa866e86df0dc41b7862492ab013c12f841f014d1a2e12f868a92a3063c2189240924b063c3a1490381b219bc480c04f04be029c2ec89c290f701bc8ea873e90c7011419e802901fa0b2c09e825f0cdd04f606c813d014d217611f8041039b06b415c8229039a1b8e37186fa901705bc3db480986a645823e0c6fb0f7f47dc3a646b3809a1aca3dec22d147a1ce23ddc13f0c9a0bc23dbc0ef01650bde11686fb23ee07ca177c2ef0c2e0bda057c0af21411ec61e7821a815f41e400780af05a606bc3a686ed147a08b487f831720451ebe37e873d067d1eb603d921a8f5701ec40447a580c234520fbc06103ed089e03282268f47034c93147a18a1245ea3cdc50722f9055606281548f2b00348a1479394f2003a038c05d00e101be02e806e80e70174039415d80fa05720f9c06103e5024e03d8092845301fc114415f80fa057a047c07b011d0f7e04083de826b017c09a43dd81020f72048c07b012108b603f822c8ecb1edc3b247878f6e1e1a3c0c7b10f251ca63d887288dc71ec437146bb8f621aea3a1c7bb23cd1a163dd86848e371d0c38d47058e861c12370c7430dc11b363a186cc8ee31e043b847698f021da23abc7810ead1d2e3c0874a8dbf1e0436f436b8f460daa3c8c7a30f351e3e3d187908eab1e8c3aa47898f461e22344c7c10d111df63e087948ebf1f043c747418e821d7a3a3c7410e8d1cb63be872c8dcf1df4373472b8f421caa008c7bd0021181e3d786068ec71eb430347458f56181a344c7a50c0d0dae3a2836a80231a2400846858d0a00423a9c317031a0cfa3a6c06123791cfe078805f23e908d6043823488db021c236473b80a645e2128c08704a10fde04483f68157020c05540a78106029a2c0c6290b010b3631682cc859f18b416743f981120fe21fec08907f9173e32e85ce8407019c101423b810e08ea119c087046508de04382368e1b021c89c4239810e08e2277c65f09dd174e32e85d289e3197c27844f38cbe13ca276c65f09d9050e032814280f3018c03c40a581060292051c083014502a604180a8828301940a0413f80ca04fa2bfc6290afd161e31485868b0718a42c145858c521612256c62b0959174632e85d08bab19742ea45cd8cba1732165c62d05950b4631682d0859318b4164465b8c4e196a0b2c08502c905a6042816889eb197c27a46b1810e1ac2381c04b22b11bfe03391308df3003467a46f7801a33c2379c00d19dd1bbe0068cec8dd7003467246d7801a338a36ac00d19c11b4e0068cde8da3003466e46cf801a335a362c00d19a91b0e0068cda8d7f003467346b9801a33ca359c17d0c151abe20e866e8d17097433740af815e43fa1aac6ab1ee50d1637b82288457011406b9247068a0774092413d8a6e07ba057c0af0d1604f4806906521123bdc03e818d062e06bc11686ff0efa1b5c1aa413da142408c3558065031a0c5c115813d035e03ac0598f8102de3c4a1ecce1b02de381a115c07f1dce3d2c12080ef02de08ac1ec815c8d171a2c85046ad8aba00ba355c0f306791aa62ec866e8d471c5c34dc7a30e051a2e057868b20f11a1e06886868d1706bc032813d002e03ac07985e92045182e06c8083014a028c0cf85190bc20c9413145e981b2020c18b80b302da029405181a1033e178428083250cde18b4315860d1a52174c4928aaa8a6f1774337451981b2020c05280a30342178412e913686ab0cf403e80eb01e605740b78f5a868b011406b8083248e0294092834186521784131433d80ca04f2145c2290df21bfc3de877d0e121aa4142808f06a617a2059c07f031a) (ReplayFast.packedGroup 6 0x1fc03080af0106011414987cf02fa060c55490cb1ee61aec37d8229047a029c0638211085a0b4482392410572063c4a191090bb211142e84293815e04e483c8273052605f455490cb221a3dcc0778211042e411c88581130b161e0435b46bb81de432c35d8113155708448234aa9835e0c5c059822d01de1bec7b391f705aa1d32548c1af04521bec8fb82170e9a0b5481e90ef21ae159c02181ce946f0a5c9114139946e05b483c81af00fe01843e78e8b1c0e0c5c0c68083045a1bec51e920f16f604e42168e3114fb019406347cfa0f206bc03f8061015e018c3d88f0d062e06341168a3d16f610b43e780c68f631ec49114a579fc21abc8654a4d831a062c7f04a3782da0a4c83c47afa41e04e2149c0af033e06bc1a98293146e3c347808317031a0b543d7822c946f488c7458e7f0ea70b541ed415d8a8615b2005c0cb006601ba002c3530ea60b4c35582de8007002c34b806f00060014059400b862e04dc6ed815d001608b2505c36104e2036c12a829c82bb0c5c0c6815c8dc70d840cf41cf835a08a437181ce938b049c09680f7059125462fb85f51203155c2e9474580761d12431c1cd10bb08f414e47b1852e45823d1c1ad01de01040598a3703991e4e07981408f0347bc1e5437d88ea0dae1be836a8eb30b4c3a6474584860732057c0af2179044e02082b902251bd61b783ac8d5f0b6439f413d888a04f21b5c36b0e89182e13f915e8b4f15442e940afa14202bc811451b81e60cf409282d3056e1466554874c897f1cac37844bd8486282a1b8c2a306350a2e1d685dd22b90a1e05c834c84cb00b41d5425f8c4e19ba115c11703aa00ba09ec27f0bed02be12f813d20f202bc14580b901ce03440d78265050e08ac555806100fe3c040a48ecf0d5603cc1698bf10e9a3c741add1f712a10a1e0d7828701a22aaa132c0d1035e0994174869723de376c0f9822905a60904355890285d301bc0198f1284cb06bc174869723de0d140f982d304c90d160d791ef05db28b40f942e981a21a1c03780331d7d0a2e12f813d20f206bc78980d100fe0904019828a850f3afc0a58f0084cb034403481af00fe0d4c1af834504ca08f41208ebf12063c04343833d0d2e005c07e8aa523de0b2c0f98287043e0bfc2bc85730ba6250a173c5050cdd0a1e19e802903de087c2d885790ae6174c4e2425f827a034483c81af00fe02bc06c837105d20364068800d00d206bc030807f06b605140a58fd31b7a0a1c81e804f04ba14640c282e7034e14bc29f853521d643b4337818f0862097c4aa8743014e12f486b42e7809e14640c2825d01b201fc1a983450cde08f405385dd083a12fc55282ed05ce04fc16584b708af06d40f7435b81b20344006806100fe3d9c694835b02923d14797804f04ba14640c28457034e14bc29f85351f0e3e24337818f0862097c4aa8743014e3de425ec75908021e8a22bc00d1a52013c28c818504ba03640688069035e01fc1a983450cde08f44aa80a71ef2107401c8f87097e0edc169807123a61d321fdcd3700e10dc606c800d0a36013c12e83fb097a08f492b80a3030a115c8e2869f0d0e169c694837088af013c06c84bd047a028c0c2816d014e495c53d825d001a06bc0f982d308ae107430586291a8a2a9419e460b84ba19ba2d3c0d10d0e01bc01c8f7888af06bc0f982d314f6034403484570d321a7c8e8868f097e3cbc077803502260bec14644bf867a2a942ee84210af6087a22bc00d0d0e34a422b8f2e897b03440d78a4d04520d4c37d8d3709790fee02784bf001a06bc030807f1b7a1acc28c8f6702da0fea28dc069043112fe068823f05b512f606c8901033e060c0be81a70a0600343438d290cdd0fee0778687006a1a5c34c91ef1bb61a148e881f3079608b42a58113022a18fc18c82a908ea1a24388413da0f204f41fd80cd1e2508ae0d7807f1e3643ac120822904560d121adc1af047e28cc114822b86021f0209ec0d9027a035411586ef19d63aa43598e1b1cfe2174728804f04ba182c0c28b1f0cdd08ae06a804522c6446a09ec0d9015e020c1159079027a1bbc67586b31c360a1c728804f04ba182c0c2835b047a029c73f81471c621abc032840119d61bbc030807f1d52115c169874d0dea47148f787410e0e12f47568433051a169c22844bd84fe031c21684451266063c7554457867a050c07f80fd154a12f42ee86250aea10821adc1af00fe08a41a286fb23ee07cc1808e7e850f06bc11f89b0827b0364057808320f2018c0228079050e097410a8a57047a488c0538185027a117420e8457034e031c89f827f24b6174c2ca866f1bca146c6f4413d808a0364053840124ae097403c83b306b62a443c9813d097e1d3437a91ef0e821c1c22a828d0b4f14bc1a981a6897f0b4c1808305067a0a34552870b0ac61e042d3413d808a036405384012446061492b825d00f20ecc6df8dbd10c60b4c17682e70e9a0b2c37a813d0e8200a40da844f027e12fc21890ec8f2704bc911818524ae097406c80451bc2377c5738a7d05ce069c1658335027a00a409f435ba1c23e040a38ff0850f03643d8422b86b60334789835b01aa032411586ef19d63aa4143804f04ba1e4c11e80a3014e06143574793a0f208ac14380d51d5203240d78229147a1c2467586ef239a09744809145034d0a1e67586ef050e)) (q (ReplayFast.packedGroup 6 0x54e0c582ed086214d482a409581ca02540a986e321fd054e4048a4d05be0f6a04ac047042203942078187012a271431580ea822702bc0729079035e01840a983cb1c8a044c0b682e904e20d840d385351d56063c1bd411381ca093c0cf8eab06c2063c21881131d150f2e05780e504220f2c79c901520060ae402081cd0e8a1c0c11e8edd2042011491181850306029c10b82d1078310841e09028879702bc108907901ca0e5420d836b04e20d841e5441b815e41e41ca816d042206140c182d123c60be60578217008a08440729079035e025423a80ef0166411c865910b00820ae417c80a70e06108487e83c18bb217742b38ae0872b084407287b10dc60daa1bdc43105d9054e0728ea9204e3e1c1089053008243ac0e68745047a3c6c3d1910704e2054a12ec07f16c908a61b08cf6839f0cac164411380fe0c5c1e040eb81c2011c03c8211030e495c0be825b052e27140d180a5228a0e542808420815b474c0fa4003a142408c00180eb01963c4c00180c9015e02b420780ad20f206bc92b823d04521bec90791f70e9a0b4c35582df14ad02b605791e3000603ac06980ad019241e405781cf08ea03bc2a590cb006a06bc030825d009e014482390fd0572073411e841b02da0dec089441b9b960034054841b083a067c1ecc3630cdd09768658035035e018412e8213208e0ae40e6823d0146029c0b68419022643f41bdc6b70d7a474434286e70d3207441bd807284bb0f646e5800d00d208744cd825d1325152e0d78317045a1bec8fb874d05aa438223ac1af1ee60c647b341cf835e441c18b822d0df647dc3a682d521d503ae0019079015e073c72280eb1dba033c813901508ea3ce428dc04722c503ae075901d0192103c075901d01923ce41089003008209c41b08863202903ae0758edd019e409c10883572006090c54844758e8a1bc2075c0c901d6146a0e7c00320f202bc17081ce866b03cc19a440f86c248ba0c3c259030e488a1ecc25b16110f2e0d3850306fb06241aac32d22950b86064836110b90a4e3c0874c839f0b84057907900060a4c1a28211042e058478690472216033c01e8243039e441c2b3835721f905860d78317045a1bec8fb81610e9a0b4c3554293820e05f4149834485c341e40d780af0006032417082e9012a0d54108836b85ee3dcc78690cb0e8a411a17bc1af062e0bdc09b4355835e01145548dcb1ee6432c35d86fb045208f491180a7030a060c108904705a20ae4354894285d33a2c3db8e1a85c30d14108834502da0f6417082e922c20d4c51b8a4d1e190d160d78e8b1cfe0c6618b82f785aa0bda17cc0ef035e08f411486fb23ee1d3417c9047039a432a17cc1af05aa39fc02285e885d306bc20782e912060104911823d0452073437d90cb0f5e3f4a174ce8b1c620b7453c42e18526386a16dc2710539054e1b0829c82730aac1644003a14241e405781390006054c16d8a0b209d0b6e1388de30d2e47bc3a682d306a10566011833c82a709c400680e506c20d1434b806f02a600cc01a8d0b0f9e3afa0a9cde300de00cc77040038272000c83c8153203a3b74019806f0d2e47bc3a682d52029054e80e81af202a0b543a686ed238a28f434f822900de08f401a92571e7104de4058f00800704e483c81af00fe018405782f9025e000c0c681371e1a00cc03786970d3247bc6ed85e723a21d341e5822d05a618fc18c815302b21aac04886851ee6152c1be8114826f06340d7807f00c20a0c04582db24ae3dcc077803500de1a5c34c91ef1bb61a148e8874d079608b4114854b0c7e0c640a9811508ea1a2430387010d2a0b84089824a800702bc83c813905f206bc03f806100060ba4116831706323c34019806f0d2e1a648f785e723a21d341e582d30c7e0d5409b836a85d31bec69b82e8800702bc83c8139000643fa23ec5d90ba5000e0d78317000608b40b686fb133634dc6f1904e86d703bc0b7868502be024408a854b08fa0daa526c1af07b60b541698f010d56202e4058f6685f306bc17c8fe1062e000c116816d0df634dc6f1806f1f5a00cc53d42f985f229346a082dd219529ee4cd8ece85b708f412a82db208d04e605791e30271217613881af10ba28b43a6485d84e21e063768a3d0f011f3e1b08271034e067c281817f0f8319bc12b829c8f03217411447598aa215fa207cfad14f640f219ac335027d0bb60d7807f00c249048fb82ec827302bc0729079015e04e480e8e45081e05b40758edd097a1bc6108900281d705b4022817d1e72405416a87591f360844801874d05721bb437891d10e56044c18780eb06a604fc19a81a68eb3405416a817d1e7206443ac440f835e146c76e821120064054121840e8eb303b409a86c7238a1d3228dc1af244608f480a840f84520b543e04139a0f202bc09c81af07b2146c74583171016103c1168e1b1c621bec3c086aa8a3712f455581af062e02cc11680eb0df647dc0b0875906790f6604581af02da05bc1498e8b07b20c5c11686fd0e7a1f3a149c2931ee6011c8658a7b1fc245841a9851a852706bc18b818d045a1bf439e916106a6001419f82d51ecd04e609c9079035e0a4c7458e07062e02cc11680ef0dfa386c39e817d0f9f00140cf4293827241e40d782931e1a0c5c059840f045a03ac76786fb067a1e068fb87588527018c09c9079035e) (ReplayFast.packedGroup 6 0x2145be88a5110a138c7128f9d076e3e5a474cb5316ca14344748b8b8112021427e84f096fb2df476884031d992df620284071fdd2d965b2885496f714245994b65895e2cd40ac80bf017a0d442958b64966b02f40128203166a2dd6321865a96cb021c0428b4f16b60cec18b87f302663f125add0cf1fca0b648394b53816a06825a7d0171f3e0b6480348e9969e235428b88e8969f143c46c4b4d9e0a3b4c16c8ee8966b02f401285ad04052cce044808316660f241e18422966702fc05a80890106009c00a8b33017e02d404480830bba202a599c46b075a108a597c5b50cb52c7e05f8089010a185429584f4961302d440484fd03412c062da84d695ef143423784b30fe52b9e33c891294f7022404380b30106009c00a85d914f52b8676c8ec105b23b5256dc76315ab1da424a4aab8ed21d8a554c509084d2a462fb85d494f710a4213845d075929e63c4871694ef07841304a578542042415e4a4d85420af251ec4b30fd528de2a2856a91bb02f40448351001d20ae2a282250b7d1fde044808509f223723eec7f710561f2c08787dc9057042c084882a8fef1f143fb810d0ff91ea632087a894171c644c9c7690b4d12ce3208133021612cc8ca849692870af4481c71b0ed5237624084f291071e4439a48638f1215a242ec33b1105212e46e833b10950df6316837c901711ac21348098112021424384f28f9f014405341bf837e070431247c18a6a14aa074c0e908d11ef67b483b71ec50936136824d0f6f06cc11947b1a15e33ec8644049809201e23d7c67919911e8e2d28c248f03168c2cf8c1c8ebf19e461747458e7a334c33e8bf28e7b19e43408bf48e0b15142b646fd8baa17641fb46fb9fee3fe42c58fb08de3138c1ee46ef8b760f7a373c0b9069d1b8e56d808e8db7021c13b80c68d7b17642e746bb81a201ba35bc057005d1ab62ac864b0c491a7e155832b05951a5606d80a68d0b11148a345e98a8615aa2d3c471092d159e3af87828a97121c277412d81ea0592094c12d002e04a229ec27904a10ec62f083a7874e006c1d845238c26160225ec6210b0911d61f680ea88370c7c3c285690c021252207c48109590f2e32684c087831934179439586460794168437d864619ba1bdc2ab05990dae19182ca86b70e7c2c24345837a0a9a19fc5510b990cd627d83ed09d90c663bb86cb092d0be608f84ac85ef15542a9802e85db120427642e98332031a170c121059d0b7e382824885b71cbc36d42938aa2160213ec2a306410966040807f04b1096e14b836484b315142e0425788e613a2116c08324c908a6335866d0841073627d84f2835b014405241a38d4249d41b69150832306440c581a2832306447ca8193203d06460c8818d032a3e7a0d1c18f031a3f920c2c0d30196034477c41838aae17320b0c0450149054e291848709d904de07d816482271784214410382020592075c48709ee147427640e581ea05dc0b240b38bae169a057c16523be040c2764041847e06b44d8400380064282002c0e50165000e00180af20f20014064804101a6032c00680eb02263b7480a813702963ce2089c00d022604dc780815304523c3209bc22d24ae05f4026825b04b209540d189c50c564512089c00d23c6095c09b8cf681d7003478d82db016705f4116819e808300140578041016635846af8e4501d6146c76e80cf204d02ce0208005019241e405780b306c2069c29f8005019202bc83c804101660d840d3819f02fa0584079813f099248fc70380cf1d51010600280c9015e044c7228f39202a0844801804105721c0c0e68745204208f476e9223030a060c02282d1042e458c1e080a6822700140649079015e09f429f811306c2069a089c3450422044a13ec00520f202bc17080af20f20d14108836b015e41e41a282110f6205b40c2818305a20be20b0c2df000a032483c81af015e02cc1388361033e05f40b0827d05b20a4a16fd079000602bc8f182df1fc2054c7e942df88ea051c870427d9ff6033c7674161a1d6033c78040b382c243fa04ac55f0d59001681180af000641e404a80b3000a0b7c13e4005835e0d8400290fe84fb02bc0019079012a02cc8f180e505d2018403f81a70a96441c86581491fc214d413e86aa85d306bc030807f000a441c86581491fc203cc3558bf104fb0b4c884835b0e9908b61b180e524ae05f4026825b04aa02944e285050c560f6209bc1af062e08b437e873d031a0d4c13e833f05aa04da16fc0e519ed02ce8f180b285b73e1c0a590ea8167095c17b800d04ae09f40d780e5033e05b405980ef08e909f60d78317045a1bf439e818d06a60cfc16982d504fa3d9c19e80ef002e17a212bd0cb02963dca0c3d1ef0e9905fe283866e82a706bc18c4095a0f206bc05780e5012a061c28d86ef1c8a33ac0a9819f034e05b40be817f1c0e451425e8e5104ae0b6c1a2418781ca06bc0c38e4505be05b411482e885bf03943718344830f08440c3900314ee05b425e91cf1db9061e10880e5072a044c1388361034e14f41be80630106011422d80788227473c1b54095815e039483c81af022602543778e4519d6054c0cf816d02fa06040bf8e07097a39441a282710f81054e1b08e8b000b0c5c3de8004812b408c05780470422039483c809502da05f40b090ff04e20d840d38f13097a414c0a983351f59))) (q (q (ReplayFast.packedGroup 6 0x13ae27585288b3319ec48a45958b32184c2ca4b8b8bc245b2528c021002629425bdc5e1014210aa504c4b914112d360e4856e941319fc48348fb8fb239f2475c02100260ecc1d6806700ca22e447583831fd60b6483a48e9816e069a25cc4b90fd923462a18568919711c48d047d9876e435225cc4b90c4e030c05b806700ca018c00e801311a2196446588d505de0bd48d6862311d204ac50484cd098214a444881a111f613f43378b4d16021f6473e8b65828e38ba3ecc3b7028a1f62580cb01166b0edc7bb4b0180c63862504cb3511d3030c263852b1411232e25c806511d2232c58083b716ca052c0a48f2d09523faa5b2c0651fa243540a28b4f89523d92580c8e909a62262465c8e9098e232c4298133098e030c03280630a5638d2474c8d1169e23a42da8021002616c41d68b0111312d4e16c8e2e9603019403188b910a623ac1c18e7b05b238b2474c8d1160212e446885b10042004c26683ad11220edc86a8021002623a40a480651fd52d3e5a7806720ce019c03281491f612d3e03380631cb52d3601080130aee0eb259acb0111a3196c4688a0980ca018c8728ea302923fd24eec5df0cdd237e322865a91ab191c5044289a29a0a22468c0c30c8a14aa25cc7ed11be2344061852b098e12e400e801311aa196c5a68b35025628242d889dd21c601940a48ff293bb018c4ee8e80969b01940318b4d1d02051c7194b4d829605147ea4b3580ca018c7b48e1d02923cc2468c8df0fda235446848fb816e069c19381a091a343c4032806311a1237e3f680c3099a14ac47d8b3516ea237a59ac0c30182019c2c485f720fa44942c5912691f7019403183c921e223467fe81491d5d2316468867b1189237e47d867b11bd2246450867b11212cce323865a96131c4c15e4af7865644f2570c4fd0cdd2b0e08688d3147b240c15344bd8bbe07a425e82c89413019c03282ab05e927760108013075a019c03280631c66397c74c82d9108a21241c1884c9247019c480c54f0b2d23a62d883ac8ee318f43b891a091ab030c05b846a91a704342d348cd8c3e188c0e143fb889a0fec3ae4045808a035c03c48c98176069a463c36d07ed230e02f81931265230624488bd86ea189245bc05509520eba45ac4fb07ca054a459c3a500a616123bcc7910ef11df63be87108acb1c4438d86890f72159432b48b1916222cc491810d141122ce084810f133122c649f89dd02162b0a456c065027e008c0634805811a201223fc47f1153193431248a5870617fe2a285688bfb17f42ff91929147121c2604893870216942b448558cba377413f85f090970e0c20d453d8aa202cc29e85cc905f0fb42144811855e046c167480f865a17840508266873b0e341ce802e900b05d436e849a82b7005c0ad480380a202aa3ffc089010e24022d5c6430b56196a3fec083010e177c0f482688feb020c04382970fc7077413040ad815a01c23e2d0931e0e090485a45258a4a21c23bfc2d7205d14960ac88550a4a066c29884cb0efe20443fa80890046005404284d1024e203c3e38471021604cc2598f231e5e1434271853b09e2204a3bfc4cb033605643bf87ff0fc6201411280b50046005404384d109aa049c3e2807902663c947df814b1c4d1f8e26587ff016a02240138023002a021c059880309a213543fe81270f8a1fec03c83ad02660e0c7958e2d0fb3052c7e7477f966a132c0ac877f09c2055c042808315c2023404384d109aa14ec29f8535169e1f8c14588a911461f6411281331f210a2e0448083004e005414584228fc702d400a80790112009c04380850b7202cc53d8003075a228c3ec813316c91dfe59a84cb033602240438085105e1dfc11280031096134426a8089010e02cc0ac8083004e00541d688930a0213dc29c88c3114a1f8c0998b7c912729ec44948a7817e02f404480870c26190c548489382b2020c0118015024e224c46188b3114a1f8c046810b02663ad2449c089010a14d4278484b8996022404288d711921fdc27b84f109e622dc286846f147920be19d84d1109613dc2658089010a13c427988d315ee23023bfcb3502b202f404383510efd1f8608585a68eff41747e082d9211514c6573890a8a4b2b9c485885502b202fc05a8083004e005459a88e911622d4c29287e10c8a2c24266865b16f611941d48531116a224c46a88a708e60dfc24a88c70ec21dcc272840516fa41dc16c90d88a63056442a8b3511d222c45a98525117a1f84266815910aa2cd447488b116a61494322865b16f62c2444e88d9115a11cc225837f092a1dfc29847e191d22332292c327017e020c04380850fee141c2638189102214940908b4d169e1f8441782fd21220c5c1208b5b06c242ca463cecd1dfa0b6477248b191d202fc05a80890106009c00a80850a1a2ccc3fb8b09163e13c45c58811118e1ffc45884fb165e0ea423288a3111a02341bf844b1e212cce05a81a1166a21540ac8b330a122e6447f88d9103602240438225173e3f0c84782d920c12e7e1eb88ac97332ccc3348089010e174405f80bd0112021c4a84b33864e23a45cf865b0c4e23740418085031219bc599850d173e196c0ac80bf017a009c04385ad0bee1bf430f84c117312e7e3228b999186231c28888d296672374313866f017e02d404480830b6a16c42f1846b166612a42114b658106) (ReplayFast.packedGroup 6 0x4fc1774acb95962b642878ad09597144c2888aca9a4b02140418188987730ec214489f83ce160a42bc377005d1fbe44f88570fde0bf400f4c138896304a690c64b0402153c2d4859297ab11bc3028bd5095934762d68b749a37488c1e843fd86da0ff268cc33d098122ae08488aa9a2f29e42f44cb58a9232d2636c5170a2231b268ac17b0959344e17f830b12ad05ce150810905fa46340b94d118aaa075c2c04d0f89f21204686c0571a17014c2564ad595aa17fa684c4711a0f0e0c4528ad595aa1e2a682c47308e2319a681c66d0855026628480989a03080c10c4ca78cfe329a67fc10d092d12562398383092933f602b83ac99ef0e1420d4cf581b2028a679c10b129133c60878c990e0933be0868c9699db15a464bcc970f1533ae150863f0d1116362a485e50b19221e00f888699d30a8415d4ce783fa0bba672c64b05e9338e3258cca96f72dec15f4ce1870612724a1c94311a5337e32a856a99bb0a8417d82ba99b7013c05548bd85420bfc15d437386e622f266bccd7057933660a884ee99af325c38c4cd58a9217942de4ca5998219ec6524cd1809e029264cc78b0f1a1c6c3b48c99057d332e1008596995b07841314c998c0a126a64bc769093932561ba8560991b043c1c2849c99170e148c14bb9864a2ee2622c5a513fd30ee93a843b08550be628283a105f1307e192825e8f0f1e643c385fe9837318433c8c5e97e3318433d8c5497df2fbc5f8867919592fc66578bef8cf619fc6694be1995619ec6674add95ba2f7e33d8af297bb2f7433f86810cf22f7a5eecbdd0cfa1a0c6584bdd97ee19ec5ee4bdb8056006c0954bd98bca32325eac10705792eee3408bec97730a5c1354ba9891200ba0dec1bd06e12e9e3b4878a973f1ed4389831f057a2dee3028496969f039c2354b1f83c2161a552c29703c209aa53dc517224d1ef63de8e1294a317946124a358bca32a2516c5e518b524ae087810d1255282624586248797122c09d83ca923f043c086891e8eef1c543bb49098c1219ba47ecbcb0cfa318247ac5490c7a23b61518aaa8ecb1d943cc85c08fcb23b434187e491db2fd433d8bda91c70e0c8c148bba4922fb2455c2ff149907ae1d181eb0b09226e7b08f6f0cee3daa437cccf0cf2333241bc90f0cf2241a417caf30cfa2ada40cc67915e51ff61d1842a8fcb32bc33e8bda8fb30e0c38247c3974e127213ac1b904ea08ea1fdcaf30cf22bc212ec0d307f508ae0f1822a831b063412e47ad81e62a923d1c0cd0f5917c606a828c887b10f4295444988922eca01ac0350be10a2e280828a8a7b19ac29e479f89f620ba23fc62b08fd1e762cf87a28eaf09c494444b388e212ca113c0df044d1d562848b7a8e6b140453d470d8c8a2c7a380c07d1ab9030e32e80c100ca008432f80c324ea019c8ee800e867f175c19f425184ee094216fc3290ff9096613a870c849320dc03d807f04b2176c2eb881911da072412487010e5e0b7a205c04f03dd0c8635083f909020db425642df8eaa21ba12cc83711fa0b7c200807d00fe096440c85e310de102c15187350641096647e825905bd1d5603e807f04f9102e040807b00fe1a6c3aa87910492102c2e081c506f215042a485830b5223d212cc08100f6177c47682590f3a1d5c2058385070222ec44d84cf09a6238c33f890885bf0b7c2ee88aa85bf23b403d807f0f8622ac2ec88fd103209640e482df0f3d1f0e2f088aa8f6318842cb47a58aa2175c2c046fd8dfa173a359c62305e9001600286b28f0318f431a863b19951d0e613838118891a6660f878118350586019869881af035c0b046e3808e454a360c48109dd1aee2ad802e879b038c1e68078846b06e411a469981961b8c03745f1829601ba275c44109d512f619484bc8bdf17642ae83eb0b9914e601a86ba88cb06c410144198bde03142f843c780a2028a129c04b078e01e20d2c505095904d60bc80a4822b11cc24a40ed8a7211aa02dd0f921da16ec848401f8766030c05b8b9f003e1f6490f90e2803f2e7c3d280651fa2051401a83b3018602dc00e801f21ce0eec871853f08ca100420c8eff019601bc34c85e7012205b40b781652025007e3d280651fa22e7c0a2803507662d3c87180d317522e7c3d280651fa2051407683b3169e438c06981150a6a43940c984310f860cc4900813505a61ec4033806300b6007c14181a4822b2e7c1d987a500ca3f440a28b4f21c6034c076806720ce018c02d801f0fca43940c984310f86045485786870d2e06963a1807f00f6423477f821904a611b208acb9f0f4a01947e8814501da0ecc5a790e301a61f94872819308621f0c06080b706c206940b68115145a04d208acb9f07661e9401a80651fa205145a790e301a603b4360916723a21a7408a8de30926294481d47c380ca3f44033906700b60bbc86482dd0f8628d23f2cb9f0f4a01947e881450a1a28243f24bb397660edc1dc9122976744441dd91149763187c25647a5973e1e941db83b3169e438a5d4c69700dd1e963d290d483e706ac0f94ba78ed61c6c1604b4f818602dc90f47a5969e018c37583b30f49245633c890e8f4b24547b241af835e1e925d1c1c9058229e42b74ba19d52101c7044b9f80c639f25ccc02100260eb42ee83a8922b008400983ad0752177448a4af78a9e160248ac01d002604ac093862d15ed)) (q (ReplayFast.packedGroup 6 0x3fc61c085689fdf447483c858b223d3f86478881d039220ea3d1c0330f453f4e01481249f9f009c1d54fc98cf227227e2c67914513f0e07b81249f8306fc1194fb79d46138c74f428584820a127d9c57b1a853eb60df846c8d8747843614fa382ca3e5600b8f949f3f00ac00b85d90bae0eaa7cec2a506393e6e02b802f0726350a7cbc07f00fa3b5a75bcebb1d6e28cc75c4f9580560eaa7c8c02d00560ad41b74f899f520b547d14f879f0e419c16e90c89f0f0b6416b906e9f03012c8ab4f79865a176c6d34f738b6a011207dc0fb027d3d6e023812a9ea7037c0d34f4b86ea13cc27785831e8b0db46a048418bae2102788c54f1e21096e192825a9e73011410c4f2f87da0732584c10d16110a26068828900e13c9615082ff1285113e217844e9a87015c0f7452383ca350c164866b0a453c8e164866b0b013c76090869e86eb187c27784f306ea3502756c65d0bb2097a25fc2d51d5a12fc18845238a46196a78dc32302713c462d485809e1b0c8c782c1e502713bfe1fa84ec8dff34742d88b330dfe086a77cc0d5086246d23bdc0571ba1139e3bd84e69def01748fd4eeb8e821c3a0e0c237046607042e64ee986be19ba149c5d70b660a4a773c5db0b6615440f08580908315442e746c189f21b023e8c7d105fa0c1c42047d18f9a0bec3e84a0b94162932772c5b516651666470867f0b3123162d785948b332314470859911c2144c4874ee199b205c276ec47109613b6628391848b3312e42cc4ed585ae0b547db4ec18c42184c17a4ebf85461a2275ac0a504d52a961928aa4822702840894d778b5e35da0f5c5e103d50d6e2ee835a8f3f17643cf4dd789ee375a6cec4fd1b3907662ef81d891d703cc09f442591d6007a211c4250cd2108a756c2d503e524ce499868f242d3aae02a9181024d39ce02380789cd70ca40ee82c89ca315fc688839c9c8b043c1534e31865219ba491d1a323160a9a36ec4730216125c36e91a2913f0acc158864b1246153c6bb839d113e2dfa716c5cf04b2166a709c083011210a2504cb7f141137ce3f88881060e20ea6f7c4fd1bdd37c6310861305e52fde27e8bf698ef18c463b494b866e252a6f7c153018d20461d288109bdb0d341794dab8902121439141d98aaa07642c04c898c3a0bc2636c0550255319e6368c6719112fde4048dab005d2f065e08bf69a9312241bb4c798c9a35223c0c78118f1091e11282469baf14742a5477d8efa16fa362c6d71bae1b126f5c71b0f72195a6f4c393090612b26f3c287034d37968429033048a3baa6f0d0c721b619dc86f4ddf816a069a6e8c0891ba128fe19c8337147d36760b18d9c84db09b411b48a9890e22a26eec26d0465376e112831a9bb342b477d82452071375e8e5923104821b526eac1b3047137461b6802e9b9f09dc11d4dcda4ee003a0d8c4ad098618543118485226a06c46e5c13f05e91dc6151877098ef1e0463b4d2b9a5613ca077c31701dd2f065e0833316d51eee3dd82ee9b5713f424781631b5635042794dab89fa368427783f902c606da591cdab16452be619b8af89b930bd407fc0ff0c4937061dd8e7c941319345044dbf822e00ba6dec2ad055e00ba408c32b072620425bfc2b1056600ba408c12110212c8e5bf833b1645319e2898c669023204416782ad005d36ee09082d09b6b193424582b30c4936ce23b8517234136c60508aa89b5f188c1784aff866e0ce457f496d866625b26d6c9a3135a145c4d249b7936e26ae28789aa96e32dc419d8b149b570ce419b8b0c9b53191c6d14da78a06097a07bc0f701f218926d2c5db0cba19ba6d1c2b305e1044e28481129b4313f42764b0385460a845814d9f86762d6a6cec48f09dd31e63198c789b37176c196865d0a0619ba6ccc9790cfa272252dca8d0cfa296a6cbc4d107f5224e2a288929b2b18c431a8c809b2718c431b8b689b23167c57445c18446170263bc63918ed17061e985c09b1f2fcc18389c69b1b15142de4d8b843e012410d4d898b42331a6c3c47308e231926c2cd790591360e617867d178536062f1837c9aff2a2c0e48af09acf359c08a4d6983361d12689c20905e92a765eb867d193d1de61c185a115a9117e22f8459018d11863bc8460927f344c54e8305127d2f9e6b482ba81df03bc5f346bb8c9218942ac86ba9afb07148bb4d7b871e12b26bcc1d503c600ba6bbc64b040235d62ac85969ae716bc2cb46ad89121ab23c3c7871abd35c66518d6f8cf632fa6b6c38507062ffa6b5c2a105fa250a6b4ca790e09359e5d3870495572aac24d4a35946a32ba6b2c59d16e9358e0e282c89ac314442898c64956b327c55a8c80835314440d449a38a22144c4d14d5f8a8a16fa6aec2fb12ad356e38986c89ab3126c5d385fe9aaf0dbc1d54d55870a04546a9cba70add1f0e08687c295b711c456d4d51817614aa6a7c01f1131353622086a09a9707942c14d498912189221dc43b0d41351e32d864509ad014605380510311351628684c09a87185c32d4943821a250a6a0c44107f134fe1bf91829a7b153c2c14d3b8f6a195a053c18901b2029a69cc019005a0ea269ac1e70b0d34ce2aa81d70b0934c62d9857e8ffb14242ee809f0ff934be28485dd0036027c1d18c3a9a571104295480b8106022405a80bf101534a600f87d49a4f007c4124ad98c6218dc3198b5e95a3) (q (ReplayFast.packedGroup 6 0x4344ef4aa5941a04245624a9194ee281c0848ac094ef042c08689da94bb022422080c694ab289c0848af0949319ac1b24a4788ba4542520ca411e623f540a58e329483290470e81491ed129060a381451d0128fe2878c80947b321c6b08c9e946300ac1fb49dda2d614aa4e7c6150c460bca4e6c62913b926c62ab85510b6d268e1068364931b17842334985821e28f424e497b8c5a38c22c2c5df0b090b8619582e092c71e947a54889844a4032434c15104f91b661f6847c81bb037405146a78bc236c21eec6210c260bc20b5c5df03c23c420afc86911120ce419d8962800f10c4067840509c6057c36c91ff02d61a9c1ee800701211e76191919e8ddf0da437746998d321e74616496d883217dc22185d286df0f9c2ec818281db119c0768b8a84e7110c139836e92c315442c2494d8bb609aa4a5d27507f213ec2774037806e21ee0a4887a9263085c1058594925b06fc11d492b81a2378a48cc4ff09591ade0698ef681ff10bc1b483de81fb03f407f436f80c6038406341af86de1ada056cd1d09b9002603f81ae8003162c9438001001202b21a2c34503e1245e29a84c0920b0b248cf8053024d23fe7a18f51047e3d6247ccb1d176a0ccc5af48f796b22f941998bae91cf239c58d833b16ed239e19c83371609236e58e8339066e2c1a46bc8d71482292419d8a5c91af28fc523833314a9223606a89b0911321a44b6897a88cb1194110486990d2258243ccb23178121de0658ed090eb21d4121823f1d8d21d676182411f4d207e27289a08e1b1c347a68eb9048a3cf2386c70d103e3aec0688eb690e721cc43a89cf021a273243ac109021628c2439c9311232043c496475b870a11c46ac444f8806113c2dd875b07c20f7a227c403089d21ae76a8b5a90d3252c4a644e5925633cc4f1431988e60c64272486786722be242fcb41172e0ccc5e6485d973a2d241998bd290b70df4193812890a3263433d8984908f075c3d24843803200b41d648238242208a41fd191057d20ee100821e90470cac2838d2490271774409481b88e6042c24b4815844a02240418087010a02347788ed707ae055c43648138a0a0e7c709416f95ce05ba3ffc5df15491f4e3e987cb0fa60c3441147d386120c2c3e946a3817a1a8a38ac083010e290a386c24304823cfa1d4c5db0ffd0d262f0914082df236c42d83a9017e02f4012859d02b2080c3fa834902de21cc42f883f10d6148c43485a110ea218440d84d5099a432432d88670a560c0438689a316b505be1d487f510b605bc034881311021c5443c47f58fea1492409c85b075205bc0348353102a242c38ac0bd0692009410180bf0112021c042859d043a210c0ee901b0cb61914453870d0a5a17e47f787152206138c41d8812902b02f41d483530692216c012820302de01a42ce88f910a20ccc10e884703ba205411288f3114e196a42dc59d16ea242a421c85b10ba210a42dc81b0666216a423c08721310ea60b783a91215206e19b8339107d0ea62ce881b16660ea2413c47719d50ea60138015016a069c26584d1236e135414583a910fe1f5c430884710ee209c444888d06022b0a43fc59d1765206e05e8b330d470d4440d42478d46091a41dc865044a235a38ad0a50b16417a0b7c8db02dd0b7e2ce854f19c505be0b787150106167443f82df0bbe2a948118613107521fe05e80b50a4a0a7241dc65b017a0d2442c8881107621cc17d833321911c5605e83510e2921c631085828ce319c440fc81f1bf208fc6ff481f8482090c725471582de21fc438867d10b61c54473881e8e2b0ccc4a989050106021c11291331dda421c39982450e2a40d466e81e5107921fe43f8083010e14942ef832504cd239e041808714ed05be0b788db11ce242a3d8c6170f611c3604480850c2a1c34478c4f709e5239e05e8351016a005440d8ddf09aa01e246dc90b0b3a2cca467c0bf017a02240438a90917f395c2dd8e60915f12a41d6481b84b61492403c81b11fe089443846719bfa39241228e6282df22bc6b280851c86020c70280bd0046005445f8671069a233c0cd88db100e1fdc0b781271c31233e05e8873069a055c0cd8806917f021472180871cd23a2418b8872915f23dc753890a8ce3245c47883ff017e02240138015010a239c46786710a5213ec3fb88af075e22fc1c28e94919f021472180891d463edc28988db119e121c27a4ea78b3a196c05f80bd004a229c32385f904063a9c2c58e5a9e47184c30b8f22856b00b401582b48aff17742bf4bb18a0a0e7c5d8835aa08f00ac2468165039940f61f2851f09d9254e0438089016524de06f8048923724dc4a9810f1235332e10085b68c1b189c31584da8c1318343048cca9b233644571503b83361362819c6030575326e64d85689b5b05bc0484a0f941e04344f049b79b5a26dc4dd496781aa259a818c5051d593f668368fd905ba43420bfc62b065a05fa817c0f7005d40a631582f51b9211fc09f5027825a0732132c01904c9408e0f085df0b012826504802ea043017402f8e2ea03f10cc860501d8cd219b413350159b9a0db4007500d86760a9418d5009888a499a803c245019a45ca802c5dd0b0d400e07a80f909dd36be28384ac9a6318b416586650c492fae2eb8d3096f318546d74b1d97d62de419d8b1c80e3032c0384ffd84f208ea7fcc2010435) (ReplayFast.packedGroup 6 0x188c165402190fa008446a864700ca019c3598b3305ea0a7c06085b5113103062ce801f0972132c26885b10b5a03043f483071065030600f80c1060e1f9c3ef80b70fb503064168831105202de238863d0a860e0c64d4021818202dc2d881a705aa1f3447484d1108a213403280630042004c1d6884907063a540a48fea85ab069c43e83010fd9069e6a780c18b6a02de05b80c109aa069a060c0c1069e21f403380650b320b543e88f871fbd1f4600f806700ca0b5c7d842d590fa03041a78599003e0b5442685230fa220822ccc2d5108a228444a833921920bec291882485ab0b5442288a10672432418087d485ab007c32d864305aa213c18087e885ab007c03280630b42441416a8ff71d4a05243e644b980ca16646a284b89f9f325c2b74fb98a86108216ac33100ce01947ec82d705aa3ee256dc38315b53ef67c38fdf1f630b547d84fb7899a13542cc44498892448a7d3cb23221d3ca62e685d304f23f02224c4491d49329e5c2844b17192b4e3098582929b0984507894d04e92b3633c8ca695972b2c5668ad292cf10cc4b34ef19de23c0c06a8ef49de3033406790b09d77023475e423f847e3b7a728ce51021e3aea318c6350c61020603f807b01023bc277cd1350959282663c8a089d9f19e46254cf38cbe1894247c48f091a00ba5becb7d19e63b3c2048ffa948f17845234e79886610bc88f44538866114a548c551152233722c2c5510b0938560c98ef895bf2b7c73c81471c292b7e0a281491ec128d67948fcd029638aa492ca35195501f603e892492b70f3c7b6493d92b624f44fb4acd95be145c5664fa58a22143c60642e78c560b9a3bfc2d90efd3e760318047205d3d361f98f4c9f2f2a94493810f12893de62598c7e8c1702fc1f984f109e6182c30f85d49e9b13dc28f84f09e970b2c157833c9e7f013c67a45398d3a14e2726c32903ba0b42591ce4d19a510861c28c9716450f1e21383c708410c86560832087af11dc0ab83d68b0b07842c24f3d8b42150c7f84f318abe070a788c863093533b61c18cec95f319b43358af89ddb37ac1534ed790ce2e1a495c69d12553b5600a8fce958f110c1fb481f81060982272c4e5103e28440848ac8954f008c0924a918bda060a273c15708e6139c7ce495b927a256a4fdc68f118527be0e981df005d24f64f789fb0676279a49cca91132e043c49e491d954e247449c4aa78212042c5534a0f864a3b543a24947928e283c0858109158d251e4cf8929021e251a52aca55138d27be19b833313dd3b5626583250fc93b4626587e49d8f040c8c7816493e70e0c4c249658b62408a48ec96513e6043448e4965821e04244b24ec5841a09d41304ec39f2a2d22481c49d120637fa75dc903057d23de0b28dd68a9712ec09b854a91cf239c47b4eb98c2e183c30e8623125931166228a1c8b27188430b861d0c4606fc13a8ffd0b252d260b284f282d304040b444b188ee145c25846318c6e18c45a44ca198ce3282438c1e510e118262d786089d6f0fa48234285819a0a1207fc40301fd2c7e2f08b1e9827197460946db80c61b6a139c08904e535ee2828d7a8d8b47b43624df389ee40f25f5c55117d501c632e8f78806700cc0384d758c9235d23c0c6510f010bb627c82ec97a705f45e947598bae1d626e4c07b1f2d148e2d88522981f197430886190b2e10620d8c4ff036130161598dc88f5b005c3d648a98cbe22a23e9c7d31be51e0631887808a27301460a8513181d04d606c81348d1b014c8cd408f819a1a3404746b38c2a1aca47dc8fb21c53a9e43188e2968316cc5a04b1f872e16cc58f46ef8b661bba74cc20105dd398e8ca84b49cc30e14645886390c61d9a72bc38508e2042c4024cad8bbe0c9414b8cac9ca3043c24e4bf3821e05c2590c56b14f237fa184cc9f02ae28a2120d0951e12090485b430386122adc578830315410c265f98b2106122d9a5f9c2fb05fe2fca726ccc70bca3332725c3ed23bd39266f783f3018d1e7e1f69027091e049c02a804d0f3d33762e985cd04f217da457c4a919b921d602a88ae848b091443a8ec49c6304cc5e64e1d80aa12a48c0812a9bff0a8c15f4de38b622cca6efc21908c309ec10143d787ae11842de49618bae25826d8c2a50f4d36260e487850e2635b6819856a9acb40b481c82dd1f5130c66b68c03070230c26adc65117dd35662668bee90af047c254885693f3042408689f88ddf0e5c8024437886e1bba69ace99080a3a5a679cb7d1fd9337602a8bdb0759091604588751f4a09147de4cb1811609046f2403d806600f401f8e4c992700640148126991f02e40cf4c378b5a2cca5e2c0d901511b6e06f86da97530ccc19d8bc4886b10d4378488380a6013c0c445bf81f22ea218dc5bf11060c6a609c5db183d2f6607a816897a7036402680a4979b042417e814d1ab629325e0caff162d2ed66438c13186d2ece2ed829c972f319c65846998d322e5c2d285a319652e5e6c48cbc971716bc1104b77805a08cc11c82790bdd2d7e17b858296b3324c5ec8c8e9683394468882f7073a34d2438d1a50b6621c22c3c5830b0e188433582ce96470e142b44b1d87420692583c3231e36014c8cf48c58402231218bd0d121260c5c80c4b058652077409c472186460aac78d872106c92be6215842706da49d2560c02b00360492552caa50216)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16520b9cd5b03361f0c7018dd30f86356c70382df0ca219e41fd8b6914522a34625808d139205cc0a8832106130c245df4e078b3a1f0c70188c58a9e2312701c5a515dd37be550830b12b9374e0b78587072a46946e0c393055a186243fc87f1d2a0ed47504d579b82438a668c04504410c8627f84810d8213cc28f83208f8733dc39e87c30336355a3e1ccd10f8607942ce8af70bba34f48c0832305a201540934dd182523af26dfcf9719ad1f0e3af8dbf038a33442a786510b3a0fec33c8dd10f8627226e8c37906fe15fc6254dbf99a2167469e837905be19441fd86790caa2da41508cd7021a27226dec2a316d936d627b8b489b0b0dfc61f467d8cfa2f8a6bcc0b903fe362a668c67919a131061bf8c4099a332fc2d28c2e8aeb18a42ba8cd0979f0f7407e46338c6a18cc3408bce9aef0ddc4244391872215fa6bac65109b5359607b81269aaf194426f48c5873e15fa2c3c1e50b0d0b7e46282df1a9f1944687c4cf17dd33561e98cd48acb120c2428cf285bf343c3d782df0ac923163288565118a34a23e1c30b0f8523164628cf78ca2306a462cfc919ee19e4640830b1189351628191849a6b08940ab900a9a530fec786874499ef356c2b28cf70f5e168c693c679099230ba687c5a30ebd33de326859d120308044804cf383ce075c0174ce3868e0bba2c3c16f0b3a160c2c385558aa6155430c4b5f87222d7a66fc6290cba15446da4cd1893e1892665ccd104cd326e8c380f6919b23340094c45a30e36d22b6cba70ad9301e27b866e97ef1b042208ba0838307042e84ba9881e3e8c3604ba1890213e45cccb4901ea13ca5a0c9df05e92b2e4db830b15952ade315865f0902189252cc0470959277e155813f01e60b2a30cc1230c3118262408b988acb2bbc2cf87af0aca2bbc2d286090ebd1596577859f0f5e2bbc2d2875f02de1cf42b282010c9619446bb8b4107f515962b286791901159657785a50ebe356c2b284cf061619e463088c595862efa2b2caef118a356c32a89691b2a1594267899c8acb0a8c2388e450aca2612462c2010c96356c0b7873d14b223140cd8c4513be35dc5a04a598336284a462c73d1ab6066c622892713ea0a8c46284cf141923161858942861b0c344bc830b156d0c361868a588c33046c01746098b3a08046ba864b02de182467188c50c3218842ab855b07ba4024933843f079606dc03a821d035e0f425ccc62b0cbe343c22b4b7f8232004a5a0c2ab0f3a2d0407982f496fb30146e54b6d88e2043c41f4b5f909222ca5a0c8451e351aee24486ba965746ac0d04b118a26144428b8c0696030a5c79c8bb8952b14044194a718ebe30b252ec5eb0bda031a433c8671622219c5d48b6c90cf3b5c199886716550c861908d40941304247764765844a1d9249dc62b1db1245648a8a95060224ea4f7c105163a00ba4c9c149028e38824bdc0bb033d101e7648fa904863efa202c0950ba9030e5be80c30292100e203897b080a100c77e497ba1ae102478040c381862e8420184091c0d101e78190eb080e43624a7c7230311245617d8307129d243e7c883aa8fdb0cb43f648e9843a23a410d4907843a086c02588e981c201e2470cccb044123566ab8012859f324c16748b98536104a06dc0db0151004e0098ef8891f004c24748b380262822346c0130d19228e00989ee8c17004c30548a18026392242bc01310ad22660098b5e912b004c52e45bf802616fa35dc0130d7522460099214835f004c0d7477b80261dea445c01314e10bde00982f68827004c209488780263e6a43ec0131681216e0098bf690a7004c6f7484f802637420d8c013036121360098dbc9023004c408445f8026117a424c01316fd21160098d78873b004c1ce48398026374a3abc0130ead08b6009822c85d3004c174422b802608aa063c013018d116e009845a805f004c0174837802644d241ac38512f920ce2f0897a9063264c3b1482d83922c82057c0af09e120a667b8d3a904b178460f48218392043c8cb87670ed61e2438d82bf0582180c66f4803860a34ea3fcc5571c591fbe19385091d591fa614b81dd0fd11fb62f080a104d11fa6726923f04411f9e1d288b309591b660558803009e258209ec5d907da1b642e8855702791f7e009848f1dfe00ba3edc625012b004c04a47d5802636123c3c01303aa35e42ae8cf28eff19ac42d4425802604746df42e180521c8a07ec0fd027d030e69a8e0280cf35943bf8f891f5501961b082ee80c71764280837c8043048417086231b5d007e08584208027004c7db88368027004c470867b121d007611287868027245444c80210186019c0328063003a004c00f88370fda214c46a82ef09a204ac41a88b9021a14fc29d835f1482097c5cc8b00803f007c41b88990a46134421247c98706150c753401f85a6007c3ea87c905fa1fb23e4c01f09960194031801d00261f2441681331c5e13440a5812b1e591f563f78838803f20dc00f87d50996133444847d59f6e34a43ea8887003e222c010801d00261f6c46a88450266135c3ef819b024d1f7e00f802100ca3c9c0cd810b0ff11f6e443801d002604ac693810d1ec91f56269801f09a222423e8c5d70cdd103e27c840e8f9b188c25645998a3a228a25cc32d0142178413542d5865a177c6d3402190fa1a040108906834f04841958daf0183) (ReplayFast.packedGroup 6 0x148c1d38323033a352c1d6836d0056049c168821306ca21c40fd80a30802094c68e852f056e1d74683869d0e560c545208d7b1ac210640678e7908a135ee0a58d7a9a97015402b82d09a0f0364191839b23821d7429183a7080206741298d1d0a5e0eb4016802b06da21c409381fb08c20b4410981850832352c73c8d7d1a0e35826bec1fb0d5e341e0678450830b061468380351af705247964d639c1e0a147084d619bea051c75e46af9bea37ec3578df69aaf428c85f82851c11354e59583649a973ac475485bb1cd9341e0c2800b006a3af2668d12f215616ec8954cb198fe327428b8cd2994b012403c812305a1326e6ab90e6992f13fc04182e324ae12b25fbc4a90a9b0e3c2a647d989a21f6251fcb43182d28f651f8a3c8fb31f645d8cc6b0cf632023ecc3230fb24a141b247d9814a12f48e081fb0fb22e264e48a218cf626e22adc62106ed156631085590ab627fe30c82ca8fb31f640998fd08fb32c2c5228225211911fe23f84da8ef314ec1be46cd82161e3a23fc47f0ef2262c4ff8b291816300c3f0810b02661dac366814c8ef311fc5c487791426269c0858d1d0a4631d463885a10f1f0e0c64b88a48ef311fc5c481fb0ef21e3c4f681331a3a28a420c8a210bca3f6a3c7c47f17121de43f087610e5e1d9c3c78789064634742918bb10b3a196c3f48617059207143ec8cbf16ae2a0c4448bac976311c46838cbf196618ec2c6477988e2347429189c10ef226f25c4cc5118c226740fd8b3d0266347420c8a2d1fb529465288c2e947b31ac6578517147928fe6b08a3f14792d0e33d8c2e95ef2bb42954ae185920b2c0299152959b2bb42354aa58706354c4714a5797da1906320886e90eb015443a802b024d19063208be0920b45ac5a744bd9666191c1558f1b064608245a041e9897a07a41a0c34105a1036619182971c9a077406c89c48c83132c268847f16c2270c62e8c7b120a11c432081331cc6125a23fc3231e361e74155864710e22ccc0798d1285ef0bdc424847e93f3058c01749df8a9e16a42bf498f8cbe2b824b8c29f1ac515362a682ca923f247c4fc89709223047c08c82f6921b1d5442786a6920b270c0858a22918b326c093489f9f2e2a944ce426f84de080a010c1e5004115561ad88130aaa2ec22a6c6230a990e762d9839c8717208c1c5445381aa114a258c63b09611dfe332877e8b032b3465240218b02208c01040638cba018a2a9c2fd14ad0e462a983908d63120c6bd42698cca198413586b104d1215e2508856889f10bc227487185562412408c2831961001e0c780068fc7472c7d647938b5e227a2e0c5a911890dae3f685c102250d0602a89c483f71e4c0a082af06d502967268123052e0d043f180a504ea07ea2c0c823102105ce2ee8580802300440ee865102e616bc39e8e4d052e03641a081dd1c9a0a5c06c85af065202944e2819b09bd036602680471d8a0862052c2971c9a077437681230fc63b1406c80a485231fb425c829104750d060ee834104ea1f8e73581dd0432011403c87e301723ae22c9cba107f204b45fb417380220774316873d1c9a45dc14b81730b262f4c3f1484b8522086a401c3830702263a0fdc1dd19a21f8a008c0110b52079457b866b1e0a19842a78d4b0c5a194439e83950fea3c8c07b805503f60e4c4e287d583362fba0fdc84d03f600ba3d3c623090a120c42282cc8ec70e0c596404387060e045c440118022192c155820105ea1cf41918f1b0f5a010c482847b8336356a021c2ab0c96080417a83230faa277a008c0110086364c0b586510cf2306c43789c919022da465f854508e20c1432b87b51c421e9a021c01102d6356c264875f1b26194433c8c1b13922da43b18cbe80231f546c9858902d6194433c886f139232045df890d16d232fc4888545054a0c1432b87b50f661e146d88a370bfe11ec02180108fab19442618bee8ec7212c40146ed865636ea356c0bd06991a56155864b04020bd4316813b0d5a2112329c46b084515361568619163a213223cc5410c4235f42b542e38646188c24284830fa907d60f081ed852e08820b9c5e10ec5004638e813305c606ac0fa86ed0022153423c8688804304840108daf03da05ca0b5cd5b02d6161e3288d68873b188415682af073a352a12ac2550d2905ae0b58e070ca6161c3298e0702d605bc438873c8b0f0e642c34871872a46944388c93055e0e72329cb430ca51d8e191862d03ba0a5c735859304c5194e33c86511452306c33c82df16d2356c33c89c9021619e4329816b099232fc33c86511902169c23887691c4221bc2a287629c430a945df4e079032356c0b584cf02d6356c26482df1a9f19e45b48c6119023c944e44b439a9e05aa2cfc7af0b3e32fa31bc6350c6e2d0a701c2a1161531a68cb85a718d12f2686690cb219e403c0038efa91f300640e98eb491b7236c47c408f88ca087a01fc03f011d0e6e081812d05950e2e090832b034e0b2c1cd838b10992e465e48333172134f66e981e303aa34f268cc4871b3a34626e9c32b039e0b4408e884c9a7b0cac212884d0595332e05c81a0859f0ab416747c3899e2f723b2c1c9011a3b7a2d1c2a50ec90d66665826283b7043c66b416b8ebe168c0b587ae82e7076c41b416b8ebe05cc0b58e0285cf17841734321920e34f20b9c1730e7907ee0fd81c306b2)) (q (ReplayFast.packedGroup 6 0x2fe42598bfa8737118c0ce8466862b0e9c1d6836d0bb217bc2ae89810ba501be0ff80d90c5a000426d81dd03c60c8c1b2844d0076135c03180ab03aa224432c85350cba12f4230865103ca1fa41a9902111f606141a8827700de0e6c6b18dc91c0a3a8c73880cd062a171c6b2828514821c1c347843100fa230c7cc431591f6358c0c280c31d2a2d4c3b1406f91f60d4c15b83150e521c2c13b80391ce217c46ab4039862a1cac34e830f00de002c01c42dd8bb62ee2000c7e900760c8c1a982b705360a5c14a80011e360b3c1a0917705a21fd44b08623055e37744e28031009a07fc101821d0b6e194426b80630a7e0d4429d824f02ca13bc0c880c7085a162c53080d3131610cc2038b4121920b7459444339b9210cc0a486b710ee3bda2c5c18511f6162c6b18e4f08661d7425f87631d0d162e0c2806f0eba22fa0ffcd1d09b5000626d81ff0fea084c102899b03aa078c0f28295052e0a6c3f4803b0cba0c8c1a9862d1a3a196c6a386150c2e018c16583a7024e03d41b0853b049e14fc0c8866f09de031c2248ddd1316034c06185c5000210cc2c58e828867341c21984091c82399c72c87531d0d000621684490df60002069cb2718022e0c5fe8d9e8003162c87b90f121f241ac06980008b172d6c5fe8c0920ce162c8744c09a1e643742048f068df711240a486fb0886030c5938bfd10d51bee7fa86fb16b52ff66008bfd0a2e2fea5adcc271812145c60841ff84262ccc26d418383fe060c0638aed14912cc668e86ae93e30e9c427847c830729740ff818313070fc406348919666347412e440588ce10fc44880bf080925b64b685ce8ec71d8c598403980720b64766498184f208ca4bec5cf0ba2022404a4897a47e0b42447c65b0c2e45da430c0551ac91d6e4c48987130225fc3ad897c902b45144f8480d930e25fc4be8d5513051fee8bb82ad0d5d146644b888510c220343fd8815111d0c3e28c830f0e561a740058eef076e3bca5a0d02d1dc6090c82d464190d62d6c7eb82dd20d506160c28e5a807700ec3204b1188561a8201dcd750075293e015801b024d22fe18785190e4a389c5278e3a90ff194400885b6807700ec26d47e9864607ec1558ae08e5b1124538470986460aac3258b408a2709fc1a8447f9622144c7d28c18889b135c0ce853b01461b147744185a0f60edc83a403b864600ec32d8617059648fc68e81850a462944191835308fe00ec3f4865b0c2e0b240f182cb24ae075459987f50832351c4c581fb024e06746ea80f504ba0a54102844d02923e847e38fbb06c21d4c7f4444d8a7e1132348c8bf1cb91136191865b0c2e0b246ea86112042372429783530c5a0d8429d853503220f6406385e3085a1004219844d1a0d10ce6fd8e011bee1d4c6fe425d843e11841b2403b864600ec10a82d1008e271201dc03b01b314fc26b403b9a3a148c0c2847f064600ec06c898b097a052c0a487f503f610cc16882cf09ae2714357819d00620a54106852f001a0d4c31682b706c214ec1ec80c70bc610b4200825d1f6a3ebc25f8fe2886712f40fd85231a3a0c8c10981e306ca2cac0ce8f2d0cb2114201dcd1d0a46061420c847f0646196426b80d9033a262c01d813905a20b3c0fd87f514c211443578239009a0a54106902122ee187419182d10a5e0d4c31682b70a7614d41b080e5018e0f640c88d371b9210b42f18401086611360678691089910ce72982431cd900ee06c8323033a14bc32c85231a3a0d4c316821303c637541b280970146114429d839b097a050c7748a411ac20a142f180cf0e121c3c20085e70e8200ec22684331c450616291832309ae06740c2865b0c2e0b2416581e30092049c01583ad0d8f14fc224c87f089116ee74f8ea31c860da421a418589ae14fc0c2442f9cce3a742dd8e96830b135c0ce81851ce6135c1a9847f030a324c2178659064606742918d1d056e1144583805303f61abc10686c70e520c54188872d0eba358e0a486f11fd51d767c38e2e8d8f0c8c1a9847f1a3a135c0c28c930a46067432c8451160e014c357820d052a07ec8108015009a00c406c8239056e1d7429a80e5018e06446e4842d0d8e01bc036924080df0c54395869d00de002c0698f148d8f372468386c71a6f37e46fd84bf1c01341e8518e471cbe1d4c746475d8646347426b81851926148c0ce865908a22c1c02986af0e5b0a541a846f1876e3fca363c0cf24811abe6ef836488a30364191862d0146049c4e282af01f2461c1098625051b1b141b24185885e135c1a9847f01b20c8c0ce852f0a4618b415b82cb233e0b4430e82af03f61fd410981e3042a37544228365014614ec0b28ee90bc6100421183e3111606141468729062a29046b08285019e1c242f3803b1c3106160c2869d0e5635ec18a428d8e160c8c16582af01b20b4410981651baa0854104919f03f60d4c15b8d57050a0c54901875d0e1607ec1a986af1afa033c146901e885f135c29f84d706460d4c23f8d4b0a460eb4015812705a2084c29a887103f60e9c06c836d02ca2ddc1b3819d0146100412982b7085e1c2c22886c722ce1cb434e8315030a0a161428d60885f34dc3948185062a358452080cf050a1c241f085e70076386c21786f08077051c01d8dad1c491bc670d8e1f0de23832142cd63028e389c1428e2888a3135c1a9847f01b2) (ReplayFast.packedGroup 6 0x2d405f865289270c8c3fd42cf80020c8c1678f1b055619345f784c708c32ccc5708d12859f0b3c5f780010c8a196c19182131aa50b3e5f78001098e0c8c16889c5002a0b3c5988439852a0a6c8b580c6873707b422443878b6e0972171c6ab1e950a164de8383133907b62548eaa830743ec74483b7220103664638cdc819b2cd47c140ad88623a82052c02b075901be49b8896800300040378323014a066c26b40a590462fdc0d3406f8002066c000806f0646135c78e85070242069c05686ed00420b2c7ca82650c3a02941be819712aa253c176821315ee0d92037c0010336137202bc8230242153201cc5070a120e9a000c001064600e406f8ca48073000419181ed019a07b401c800103ca075402b87f51daa1e7403185d901b1015e02b8323000207b40ea80a500de087c6a58183007210a42ae828504ba35e43db85d306a22922142c02b0cba0c8c31682ab087206ba052cd4b01120db4214406f83ca01bc000803900ae07b4102829505360a140fd87f5064607546a58429071e029434c855d00560b8c538824d0ba617543348b49080a12a464d86850956449464d8ea51af6112a052c3230f620292142c1ed000212a43ce41ed80ae01bc01c8001064607b478d917705a2088410e87f50c460ab45388123052a0a6c2148203070e0fc41f58467089107b602b80390cba0004191862d03c60754142821f073609743ce82ab03da046c044809505c6189421cc2eb06c907b621c8083016a02fc0f684670892227221cc79d02360c8c1718429012a0dda1cdc057050a07540f1803900de0004191883b0fea0b8c214838707e20fac1cd872c870f155c1bb428580720a14191800103aa078c044842907e2015c1f5829b08ce11240378a70850b08140ea81e30072000419182850fea0b8c214855d06ed0a16191879d0e12046c09f82ab05ea1acc30988cf06ee10a20f6c5d9015d060e0ee81ec80df015c01c80010646223c32d80ad03c6075430a8613114e224421c842880af00e40008057030601ba0e8c58f043101be4d8865d0646137425484a500c60df40ce82d10f3a39341ca8ed51f3e0754109877b06ca2bb4037418380ae00041918387019b12a416840c1850a26e202bc039000211844d8805712c216dc1919177055a0b440918f1b0fea10a430b86230cba1374253837d01820ddc2e2859a81830674106818280af00e423089b103ca07442db8323000207540f187f5085200ac171858903f6084c10481dd007219741a982b709ba14fc27f837d033a325c060824f0fbe29745ec83770b92372453888fb061e061416c80571c0a3a8c06681930862033c0fb44618072000419183871e3645dc16887f50c461884156812308522cc421cc2950536260c1bb438780020c8c10984bd06ca134459541ab833a2972056c3230cb6185c052c4a9059500e60008323014a02b427f80391e3645dc16885250c3a0ab4091837d085206ac1c78dc10bc506ae01c843904320a542309269015a029401c8f1b0a4a0c8c00082d1024645dc1568429033a10e410c8295070e1184259821d24ae13441b382390c42185c0fd8493056e166c2db85630aaa35340d588fb06c210cc06990df1e12102487a44b387de031a0d5c353035612ae33c89c9060a2da20d5c1ab14e1118601c800122ee0c8c05282d10246188c78d8525055a156c2144439800202b401c84d106463c6c1c3843906ca09ec1a84439841a1cb2187cfeb0de238ba02bcd63061d00e60008039014a02b402b8438889b0804384443989fe0c8c254879d0596149430e884d17ee0df41c985e2807302b400084d100721cb41c3c53f015900e600080ad0646029427f80c124ae079427f84d1064614fc1c381fb0182128409183530c5a0adc2db887f03aa1fd41048213085215641b2853522fe1b1477483770bc60fa453888fb007232c475140cd9c0a3ac473a8d571c6610e406689fa889726a44da851713950e1e0f281d18b6e082438440ad864600040569177055a0b4409180a51e361494214861d03a23704255838f1b0107461918001015a45dc15682d10246029478d8525085208e4310861d0c4607ec1a9862d056e13742538651111e112c337844d1a3a148c92b8b31041a178c75b852708c2061401c8e4f097e0d8474441ab830a00e47278e05035600f40e886e50dd21cac3a3831105b23fac7198409070d11362298462807306146b18038815b02b40528001064618b426e844b03ca078c0ea844d0426196c59986150c22185c30987f503f60b2c21484a70cde178c75b916508c212a4229844888c31064219885108fe3acc0a4900088a710341bb444d89ba0c8c1b284bd165502960528000889700041a987d914ad10ce5288c28885321344ff42858896265206cc4ab071e202c30c40c1818212b2057c505085100ee27f916c80030c8c316803b0cba0004057917705a2185c31080471ac902be49b800080df11b444585d48003000401d832303fe01bc78d82cf0682088459889610b6d01be06c81e50076078c0ea81dd062a01bc00081ff0fd2197419183530c5a0adc26d84d70ca212f4448852f00c60d9423085350a761964055844d06a209dc13f898b015e171c6b28a41080e396c7388e7d050a1c2c38787290e820c4416c84531c71101e6bd81459eca05147e840af815e030c5fe8b2713fa))) (q (q (ReplayFast.packedGroup 6 0x28a464f86dd18c1060662f8b671ef2289a008c01d00c20e2c0f2800100220c8c1b281e306a209ec10f85b50b5e1674083819d0992193c22880630302007403081e3071600441918365024e0b140ee835104f6087c0ce81e5000216bc2da84c90c9e1144031862d01f2495c36286250a760df42e3853f051a2b847e480c31d9d0046030821303c600741c581e50022000426484d50c9e049c015862d0a7e0e741e883af00c6461c20c8b230df203da1cec00109aa193c093802b0c5a0f441d78063230e05ac35c80f6802301840f1801d0716049c00087f50716079410984d5040a0a540e2819d0a6a14fc29d80c720060f442ca83790bd600444378c5f193a359c65e438b899e0002030c01d000218b48bb861d0c2e1884267819b1aca01d41c5829700c10e2e191813900022e2c24943679252112c4da895f133e139c4b54061864604e400e86a3000218b48bb86210c46133c30b861d0336359403a806110c20e74597810701ca14d429f853b09de1a8c00e819d052a031c00083d10b5e0d9c20c844707a60c74591886f07161e643658c1b1a0a125a1c5cd8d196a16f218ecad910de306c33c91a715de361c5b4831d177d0d9e00083d10b3a018c0c08ad9183619e42558aef1052312a030c4c900010076000832300c2007416543198c42185c6b9425d919e22ca0fdc55d12fa06dc2fb406180020184048cee517dd01f61f5847c80c3024403081dd0a4a07540fd81e300fa13f4247818581ca08aa03ec09103f6048403081dd0a4a0754212818500fa041c191800109b216d4597825d0c2a184c1e2837707a60c6218ec5450b450c6651e8bf10632321c167c67b193d0a361e283c3043d08ae69584ee83f701f41918d52830b00042d58bee82a70fcc0a94181989232f46638fb918bd04be1c28c5e823b33242f48cbe80fb02443fa806100fa08ac000838b05360a5410984d90cb6185408e84fd018e03941f784f2823b0184109800100fa0e2c04884d90cb607ec102916519f628f432080ff96d219ec5aa40e98966214a03ec09113ba0184109832303aa078c3fa807d0852024426c865b0c2600042d5884501ea03e40ee81e50f5a08141088107049a45ac8a380e907a203fc45b40e9a28e093410280e901ff1af44a584f506c22f845f88a3d1b0e016c24b886b0ed627b45a88b0b0dc2468a048cd59000101f603081e30056049c000806d89a62fba035cc67172e32842878c8280c345dc000801d8c2e2cbc5f7400b809201e402382d08007098413585db12590006000893700020c8c44b4001859e066c00e82cf1e3a1e7478d800109be2ccc109832302fa0a32000c01d160a0074786801d0f3a000432682cf1e3a0aac5838f1b05a60d4c31682b70dea002c04280870106022405a80bf08d6108c26f865116661c8410481811dd2178c2dc8003113a23ec0c283110e4e1c941f091ef0e9a428c07f909e80af17644b6400b803a2c1c15580010c9a0b3c78e862d0dea1e740838f1b05a605b41a982b71a7a1a541b38c79118215746ea841909be194459987210b3a084c104834705ea00140cb818102ee3ba40978a7d0976214c2f1842d0802002c2198c2921d20c44392872b23de1a7408e80331e31002e20c8353056e01ac18890af21d2419c02b8091029a01b4874800b1cf6399421b8e7e8017016c030800b01a21a5c03e901281231b243c2831f08f22d648cb8bf080af015c036c74f0f7e4232035c7270e521cac1f085e70d3a015c035806d0017002c78b8f13086a3b6a035c06b00db16ec217406b81020174035806d01223c5c76d818f24810476348874d1cdd015e1ef8002803b0b3c0cd8001059e007430e83230596048426f88df059205f4109828c8073022404187d70186221200ec7f5003a0b3c1918d3d03ba0a5c01686ed0b15007600e8523059e007401084de803b0b3c191801d05960484000848b059e0c8c00e82cb023a048408b82c900ae1494000862d007219141b286f5032e06040be8acd04be08ac24488c10c4a108c2ae85e2807318b42db86bb1a7900760008559091616742ac82ad055e188430b862300ae14941678001064618b469e801b0b16071416284df1a3a0d9417183310fc613041bc8039074e27c412f841f0312054400e831d0ade35c218ec29f0f061cbc33d831d177d13061b28aed0036188430b86231a921304275852909fa0fa4053458b9662137a2acc001070f131c5f740578a4a0e1c02b80010426122e46f84de834f361462b4057859e000419185070242069c1658d4b00ae0eac1b6829505360abc12a8853129d11061c0838314c90e1e16781cf0c2e0c8c00085250dda374c16884df0cb60a6c14a8d1d0b3a0ab46ee86210c46041c35580c70982110422285d506ee0de41c38b4300390e1e00e8d6f17c21e3c5f8401d994624945d58a81003a32aa167c3870002193416785590646130c438848b122d156619180010556130c57043878ab20774167800106460b8c1c382cb0c46185c48b4387859e162c292855900a60c8c1718001099607940ea85bf070e192448b458b8b16000416783230596185c311832305c6245a2c5c55904260b3c0f280530002132c261812700560eb43638a708ab30c8c1689177059e185c31180010aab1aac48b454d8cc6197c330865d001e405458844bf9a3a2fba25ec0830112) (ReplayFast.packedGroup 6 0x18543098007082e114a003c02b0e4605041a58d99083205b41fa817d0a6a104c07c8433086a0db400383bb220103e616490d281e3000c051802100c600441a584cb00de0ebc03085231cd6041c09081cf038a09bc35f8da70bc6084c01682390832082414080270a6a14fc17483e3088d018e05180030042132c037812100560504291802d075e0184008834b053e185c162865b0b3a018c1488b770e46066407c80c50a5a02dc6cc816d082605f429f831503060db42128437000f3a2c7158e3f1d1a38040788006886f05247ef40b78682239c46d83c5016e219a031c0a30042000c310829f0c46132c0378121020e00ac0a0852300c200441d783a7086e018c6cc83a700220d2c168442583223f3480780f117910b4620c8183219210cc164cfe902923a4a010c3af00c2106400180110e7a0d2c051887906fa00840f282d10592188c30b855509b501860518319099613541d7800300c2073c00881c503ca0b2c08381210cba369c13785d9074e0d2c037853f0306122c87d43f59fce43440a4923f1d210dde29f818284df0d04473886707061092030c003075e18844678d3d0036028c281826f03ba0794244806107ea0c6426a84d1074e0dda137c26f00060ebc31088cf1a7a006c14f865d0146004416886ed020e0c6403885231b4e135403083a706ee172421b806f09aa0e9c038834b0a7e060c530817d08fa122e6188c1c88fb425c82182431e1509be00183af0c42233c69e801b0c2e028c281847d0912000c05184cb075e18844678d3d00360ab432e85030c5a132413787d10b6d122616281dd055e0184146c723014d09be13788e9051a002a1d7c011075d11f628e8d1888f3028c008845b89961d12228c0c5069d113655a8cae889731845168c5c85230774148443b8c46156a21bc8e70682236c1e2854308e218f44184435a20a43ec1da9100885f07944b044298aba01f65bb807c884b239c1a088db078a11c42a1856d0931104e7f28e8f0292433a1f7ccdd018a00720fdc419012a172c2e180bd03f50dde311862106ee233c69e43eb9936057c47388791af616944c98e3687a308540c143c590ba2f0419d8aff16e50ebe68e8744873b44841dd8ea2872b0fd41bb41d183a208821bec5b70d323e9a1b3c4d50e890d0642f8b71066e0ce457e4315883210cc5309049213a090c787426f844209bc10e42e38bb211f44c085cc8007000c14cc0a309aa0c620f4c4f719b1049e2cf8cd281a711742ec91508087187c4678836800701bc18e80110696028c31681271cd6077472681e90c46187430b82ad138a0d04083801b009a25ec647853f0a6a14ec17180e5000619bc41984ef05322ecc93a873d062a132c68e865b0406167402180d301861d6a18ac39d138d049e18e80110696028c4bd8c8f0a7e14d429d812705a20b2c0ea81e503c6188c30b82af02ca13bc67a82e30e8a347432d82030bee16741be8315072a0d2c1b3838b864636621b3c15f127a239c1b388fc86fb347405184cb0c5a0b440f2801106960df41a8838b072b219c219898b15be3fa21c5c34b03060c3c47d815f02920e260a38e1886fb0d2c1be886701a6262c56f8a411d9610247ee437d8696060c18788fb0086051c0af4127863a0c6429188751926004464780a31a3a080c291853f12f60d2c92b854d0a7618b409383510846452464a8219011e078c32c8d64824f00440518d1d12f6132c316853b0a7e0d2c92b854d0cde14d400881070d56148c4bd80431926323c101834b24ae153431691490bc6262c10c808f03c619640938d652006171c06180d280870d2c021818286cf1b3445d43518cba1aa2199c65f180d010e47388db03020d442a185691e7a0e0c0218b2d06662f1a1a8c78b0ed2338447e432395be28d218ec0a309a20c660088744851b02e410140e18c5a002c02280e10172000a030c84d16ee01820c0c8db0b42239a0adc02b09f204761fa8b4881f30a7468040a380221f92031c43b06ed0186310807d10990076119896c80230c8c00e819d000218b400883951c9a1e7416882cb0fea078c30e861709920e2c426819b165e028c03180f9023a0e2475b845d08460f4c1f1806106620c740c08366823b178c29d866e81f3188430b85af0b220c64289820506c9018e0088323003a0b440f1879d0596066c0008617165e1fd41c5884d055e188c03183f51b69018e146815a80c306742098364802300740cd832300220ebc4388023003a067403082c515c20d441a380c701f2018c6f980011dca07940e281070992113408e815b98be271c5138c9d0dba2ef208ec2df0cf2306c6348ba70239018e00e80610022018c0f281dd0bc60c8c16283af15c20d4400084c9089a10640ad80970ef1056e03081e5075e0c8c00e8011058a2b841a8800110e2056c011834708b60df21d7c38b0039018e03081e503ba0074031800100223b941628323033a133c264887115c2008c07a8351068e031c7a6828d1516271c6248c5f144e32f472b8c7e873b030c5c78a0518661b7461c428d851a3f221bec21304220f421a8c365040a0bba008c01d03360c8c00e8061002208441b2838b0002135419881e3024e03e407a8351099214d429d837d09de0d9a1bec4c90a6a14ec2778181996206021a8cfc900c200741c581e3024e03e407a85350a7613bc146c679177e)) (q (ReplayFast.packedGroup 6 0x19b41a6854b0781056e00183190c8e148c003865f055618b40ad81d5055a06bc0f188c4835f18b4003865f00060c6432382ab02b607541568523002206bc0fc81fd149e1584312834d01fa273a0eac0030c8e0aac008919f06f619b40ea81e31666082414882f51a6204dc1ba415b80060c6400381e502b6077416381fa83bb056c001864705562c140088139035e19ac0fe8063069a0bcc07981dc82b7000c24087f702b6046c422822883cb001c00182ab0632191c008919f06f619b40ea81e31666082414882f505e204dc14382510c161f0427741238c7618e4637411d8c5a000c15588a9090e197c8cf837b0cda07540f2811d188a32545a4411d8006467c336880906f6078c32682ab002218b412e878703fa04ec1a683c080c3000c32680070cbe0aac31687f700c2046c091811d05590186001806100f90a4624786ad16f104763fb84f900060474114400b80163e546da427f80060aac0d782f5058e2b82003c479000d01f6155919f06f6199433681d503ca078c03e4007863a001c0018319008603763238523055618b46498a4f09221584312866503f604e2021c003055600441bd83190c8e2ccc10482f1191e0d32003c003000e3b9418c40078086001c00180dd058e0c640fdc647055611820acc2090cb503760018043000e0aac00884db0c8e06bc0fe88eb1bd9010e00180110556467c1bd81e30e8a19ac599864704120bc4128834d018a09fc4be8a310ba1001e003800300223b943e1400780c2048c0088003023607ec04a8b05000e1974155862d01ba075402186250c8e137400186470b6e048c0ac82911859037632e800305562c1431681390cd6018c5be864701b9018e0fc81fd003901860018b05000e467c1bd866b0cda07540f1806300c104be0978c4885872f8c3418ca284df09bc01742af8c3e15741d584ac855b164c1b98ba0852314fc8b4839a839f28745d68c5719221b744de40c1899e1a6202ac0c11315001e15581e506f63c1421782930aa201544a9866b039e004475582290726186406c80bb00f2001a057c62d0246046c0574281a30e2df212ec1e303aa197415580110c5a193412e82f505e2157409d86ad108909be2478394835f0aac0e781ae84530dec08d8123012a0aac0e780110902056c30c81f9038608c41a687ba83bb0d340ee41fb8d5a233c0eec13f1be106be15582f100220dec54f81ae823b0754247811d108906be17a86e3043102be33686650cd602bc2b0802f0c4a128c709407d8f4e004c698918700f903762db88e8815f19ac1c78373015e03741144183855618b43cf83ed059a0754171861f0c263cbc19a81371be21f8c09e4181899e1d7a0acc0110e7905066208c20824322d41f68cdc820b320c4e5813316d503e60058ec280fb18b40d782cc80df25fc41a89868097012c03c40038532000a030c0f9095a07540f18042800700446c183af014600440018329065619b43358181058e07940f1810500fa018403783a7075a00ac1b684cb02b20d2c0a0838b24460d5c213406f80220ebc0c081e500fa01840518105099605641a5806e80fb0044001834b03020ca41d7862d0cca07940f182c3020a01f4051874509960564037c53f00dd01f637a807d074d04160c081e5075e028c008810509a2018620c873d06960182082c0a30006060416384c3075e0044336832903aa078c09082c303ca0cac3358063008613440c1802103ba488c0a18357020a392c8ae41dd8d3216dc1a58143020a477c19a853307d64412090c01309a204820c0c0a300060ca4195866b0632148c0c081dd059a185c15682af09a2196c1d381fb2446012c1e6884f22b907ee00883af0632148c05184cb03ba0b34268815906960abc0a0838a83bb028c18c81810a46000c19581b989a221d20c0c0a30632132c29183af0022000c1a58329065619b4335818101f205640dc92230a7e10ac87d81a7070623f20dcc181059a0abc05183190996000c0a08011075e148c33680f902b20d2c1c54183991e00720c0c0a30632148c1d7801109a248fc1a584cb06ee056647388db03020d043e483c482431cf448540f98f9a0b32078c8e707060d02070c0e106760ce45b740e195f60cdc589407d875a184c03e406f87a210d2031c3ab1f2a213c2ae83ee80c321e41be4021812a07ec043897c80170ff47a28ba8800f031405d896d053a06e410c4003875e028c00180110696018439e8419000e34f400584d510f22c8c42c88810fe20c04869400b8006028c28180071a7a34940838025002a23740ac8823017e02d403080110e7a0d2c1d7800b0042148c2658da7075a018c0378291131a060c01c406f8bc614fc145402182b210641a58879164603e43f840078022028c1b380610146000c31680210a46001c246833300de39342f183e90a6a368205bc5a1138101be00883af00c2008429180a30996001c08380030242018c246802b0282197c016834b00de39ac0ee82910c2e0e9c07080b71b31018e47388db10ce168403140b78a7e0b42037c0610042148c051862d000e0ccc001848d0bc60fa40bb88f080c709bc4b880b6800f028c0108523005601840018503000e3934165894f0c3a369c2f18415083e10ea003c0a30042132c291806100220d2c1d78003020e048403780631cd6073c0e2826f0d7e369c2f180f10cb6) (q (ReplayFast.packedGroup 6 0x2bc221dca8518ea309457481c9154910de27c8426885f17642828481066a0fb46a8914f078d109e240822a884b19e40fb4413840233921fec1fd04310fd65528b871b7a28021f9c00306f9099e043808304cd0fbe31581df038a15ac17f85411f85011e483821d11d2011c48c40e9914203a442d43a983fa212a18ac09d050d0bfe0e281d303be0c542b741f78fe60c2c41e40d59b9e035209cc217042a12e206ac2010c9604e201dc5e104022c0410a8589052e0b4c31584dd05fe00ec12d91e1012e495438086c30de61b5c369900901aa4a2c0fb818f0ded03761d48a5d01b90fae0be832a87c7021c40f43d180520ac40fc8dca879b06bc39e42d189fa367416843c9916a22e2090c5d90241026604c80788787108c0be81a4877b3d8c7ab8f4f1ed23d9c7b7828f067d0dee284841f1a29064e1bd8f930326405a1bdc18b031e3f5a147c0d501a23a02128cbdb18da30ea071c3c307921d5204cc0e3013107363088908835f19445f7819b03031cf40018651035e07342d2816b03021d7c5f78325047a176432e8353080214bc28082ff08ba19bc094889f1a5a0a5c68f80d5051e3bac22a41819ab607342d28181039a19e4514825115e62a3464f882118c109460b581af08ea353c57941af80063b3c0d786550ca22fbc7e28375035e0e2c0e286510cf22da467487190ed232341bd8c1a835f1cf41288679103206bc6ad42f78546380a0d7c1af05ed09961328d4285ef0e2c0e2865105ed0ebe6f58ce8865f283c197439b870a126a1cac1090c6a3bb21c5c73d003f007c6ad41e5852e253410c401f83ca3c6c00f837d90320c2c7e44377932226641bf898680df200c037401f803e0dda09cce991b4604fa00fc01f03ca0564328813903c7133c182413983ca3c6c5e288190cf23b3c8d387651451007e0f181e505be3c6c00f8297099204e4174c5af1ff104e63c08138803f0ba400f41e383ca0b7c78d81590ca2078c182c29704b6067418288e104310c1614b80d700f20b7413080191b9d078e00f8159074e04a433c84e51e823d8c0f181c90882297a00fc67915922afc4f1801f1291079600181e5060a0ddc1bdc5a503010c161828d4f10310c16182837782b22bba182c1e50b4a349a0f2c15903ca130c0018377127e18dc6f5830486ef07940d7c003035e0bfc1ba82511b26195c3da87850e260dec2ff837d099e0dda1bec995166e154c501437b9386288c2a98b60835f09446c988191a7609443898d89035d0dde1c0875e86eb000c40c42e98cf231846258a29151a0e1417441e5800609440f24305937a2874571855316ad07960ac8003060a0792155c65d055503a601380e8866f175c19b43738cda1dfa1b6d1e11d8d0da635889ee86cf1974794405f80be38521abc11910ad0d360018456867f0da422742d185a21f7a19bc0c515210cae1048ec4865302ec305432182da24720f2c67903ca316218ec5ff11a2331218cc4ad00b22332127c19d049d0bde60d82b7070a15bc3c6871b05ed0c561bc80128017120426781dd00160a32182cd9302710bfe315865d0bb600ea17bc4e505810ba60878ba285c70e142b741e5943e079457242b5856a0dca168c085011213c2166c6330cad0b2e28f83f305d90aae4a9896119be0aaa164c4771d7d0b1e24e811514ee24e4490415982b21cf20c2c481030a103a162c61f122236ba0acc47b02b10ab6184844c82b3356c0fd84cf02b10aae1d2839305ed0a461fe84468207120427c8103156d0a1e2838017023e253a0fdc6510faa07ec14882868533192c2d48900852316a41008320850f19445f7828702b307ec00181591f9219446948c1b113e0c2c0f1428d83ba103a143c00302b2130c3c08679139228a45798bbf06162822140c64d11ee04ec2cc427f84ea373c178425d864e0a3212ac327131d09466f782ff060a25120fdc65103f62fba114c297012d07ee2c381ce83cb043c0f1c5fd173e195a0eecac10b250756094889f1d79073e0ac81cd8006364c328867907f628a45b482ff0cae1ed438985531f91040e081822a837310fc1e341af9472274452288ab1269060e5c68bab077a2e1200fc01f0bf620a209cc679027105662ce87a502d504e663088291d9d0476420833f04660314463411b8cba1f6a08bc0ab002e059206ec5570b3502be27d8536814f0234624407d9106029a027c04f04a9013627f8de8808729cc0468c3480230fb429e40078b3a1d640b54003875e0c6400180111da1000e18c80070656000c15586470d3e04e408b811c800f010c001807d000e013418c80a39dca135a003c3190c8e0aac5828523000e046c6e581f9015e06bc09c407d809a0c6400186470086001c8cf866b0cda3b94405807d09ad013602183190006191c29180070c5a135432d84d1014603740dc827f0cbe08244628139009a19ac29f915081470c64323865b0556148c316919f06f61994104828102b1010e051800700062c1400883190c8e176429184d50cb616742688183008609fc03185411b06041c0e78ced11f905ee24783e9039a36840bd843d1551001e003832b0022000c155869f0272045c18c8ed102b106be1048b3282b702d403c41598c8e047632d82091b95001e14c800680c32e646a0812d09dd001e00380030556004418c864702b6018408e827f03fa06bc0ac8138835f) (ReplayFast.packedGroup 6 0x640188233003a150444f8ebd0e1a024c352872906260c442b48cef17e100d600280a309b1001622680030ac618ac5f78d1d1dca2ccc32384c70b3a0f4401a80370662373c002803f09f2120421b815106da09542f18297030a03940bc837904c2123c17f403f889a2fbc68e8ee5000a118c01b84c70a4e00d420c8347012a065c06382910a0e0c9c0b6864707a2373c599862b06a60fcc2b182d306c2025c028893b0bc608f418a807900262f4c1f58a3d016203e474d8e77007e382a07cc1491da61e8c7e540b188c6061a04ac44d006e2fbc263803523be149c2b180051a3a106432383d11b9e0d1c599859d1dca18ac1a9800307e60b4c1b0916b034208b404b80df00a2025480e826106560fbc0e282f50f1a0a7c39d871b15ba0afc51e80b10296051c71a409588320d8404b852708c618ac1a985e31dd21294253811b012a08240588d7b1d4502c6231831300aa1cac8618f8b21063abc34e8686812b118c08d8dc90a4e025405880f8800b2fbc26380350c8e0f4468e862b0ac61414002848102f6030e1b68436800b14142268bef0c8e131c1e88035006e0d1c7728d1d01860c9c0cb838f018e065c17c8079085a149c20c83d11b9e18ac1a983f30ac60b4c1b08097101e01441a6806505ca18948c3872307fa001451e80f9a0423fd4812818b01f2052472a8e770f56382a07cc31324061cfa061c035089a2fbc68e8037098e191c1e88ee50ac6477c040c003091210641a3862b06c245ac5a7822d012e49d421180510742127c457884906d100de2268bef098e122c01a8ee50006158c020803709f212040ee80f9051900de5f7844d0ac600d402084c70c56191c1e8825b0472122c8b586a1178a020477284630a9a3474293841916660d4c1f9856305a608ac8ef88b90412083c0288191012a07b40c180370352124c2194095a042149c2318419147a00dc0d48a411af6259c73b4051827e461c07e4041898e122c32383d11a3a000c24485610206122c7728ccb22d62d3c45c822d15f20d9201ac0510cba2fbc323844d098e0f445998ee51a3a01042828ead0bb220941ae825d06be10bc29385d90006100432e85b907a218ac1a983f305a6332c8b58fc1003a2d3c1ee8df10412083c45688eb045a032451e8265006a030c04a8adc81873d1c0a58e54812b0ae40e481c71eba22347aa403586261c9c39585e70d3a2b7404a8f47006a395204ac2b90392072c0498ebc808301445f78647089a131c1e88b330b3a3b9468e80030ac60254198834706c205941af916b034208b406480df0082304c52182dd094e088c0e28a3d018618042a18add071232a2061c003147a149c231856b15ba1e0c397837112d2030c6538baa81873e2c0a58eae80830d1c2fb85270662118c2ce835300060fcc169846d08fa19a402088eb158207b41fb86fd1d8208240c181a90186124c5ff4265a186415c51990a88353118c18980550e56430c82b892b1d5d060e23f89b71ac6030c3388a6b0352299a020c183008212b20c1c61f09061bf2020c52708c616e42b1837904ca231c2ea85410ad21e0c3c5872f0e96123451e8041176a060c18481570cf6286a020d0c320ae0104854416589f2040c21b812d02ca005c15741878626015439290a9030e420a07dc4f901f6040a04ac4c71666347412d809503fa0834524916b08aa11f204ac4c70455014632e8bef0c8e11342638b330b3a3b9468e80030ac60c9c28387ef032e304c231848b068e031c194852700a20dec04a846f08ae1284107811b08c62b741c48c171372124e6b18ea2871319ec6648bbf1902150c3b8411b88fe26dc1878d6307110256263848b0a0e191c3158daf023e046404a82e502350dee7ca87cf1c3a253a194c3d108da0cc432e862b0006158c24081850c120dec19483790e0601940a882e50c4a1504248c569091f1e0c3c5872f0e96123656e81f10305122e1938b33134608aa244cac10d6111f62fb81c107ee00b42ae801c887310e41ea44798872292223acaf11afe2c8222ac37b05de37c403140518a0e46fc09f88eb090a01446d744538536111e52e859a82a7054c45c8446845736a456840fb8c3e3b0407d822a87fb1ac458e81b6871f121424f84a107f900de7599059200240ac86280d1006d09163388149048905ee24082f902f608ac1c789f887fb004c04f894e87e301e41fe43c78bb202ec1f38459078d0d5e09f819d06ae031a1aec29506ba08341ee801c86af0d1c673425d8cba187c0318456812b065c7728079098e191c1e888370006304c0f787ef0432097445c8daf0232025401783f106ad09764578f9504b901960328218837f197415881f9036a06fc798444f8a8620b2223c327032e0d941a388a0882736642238413060e11d4575441388aa114c2278bc308262fb223ac45508a6113c2098ab888c3262c4d3899d1386104c4e044578c8e189c1f4c61f0c462df21bdc0fb086d05ee207848109f20be408c802f07d205ec17684f306f610f42114455959e0c1c5e8426f881e047c08c809504dd11363a28ed10899114e5e58307158911363a28647000611343f284d50cb630dc2ce8d9908a6150c4178307021a2f0c5e8838308e23c42229cd99089f2fa41838ae8889b1d143f284d111f9111e579830717e9104e31e85a1114a159c2c642b3856603cc20944419b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x9c1d6816f004a02140f7803d00be01cc219878f089501ce71180cb1e763ccc43d8e2280bf05bc479881710da113c5754057816a005403c80bd0046021c39a8405007f00fc01c403b800a244c002867b11c900d629d8c12800b1134002819b006a113400283f30076015a02cc15703e100ee0018a55144e096c5de800307f60cc414b832500be21bc01d8c1b00b237fc678871906f20e0c36f8a7102ea022c523812e80b30c9414b825b0662000c1fd8bbd144e017c01d8c1b025221bc2a28563038a072c03985e104c6016413a84c9160101ce437800307f60a8c14b823d060a0ecc1748b2308320c6c7af82230512098406b8e22807721bc2a28bbd00060fec2b184ff007607140e981df1bfe2c8441b87170f121c141bc84ad099e049415986988077130c12d829700e63fe4174803b060901ce1928b2310aa0b9c0f1405f8bb6017c6ff81c504d6098c045822302ea0b6c1b8405f8e221c6439786df06e205d4111808b1485016613582630116088c1b887330e6e1b2c36f81750b4e285202bc03500060fcc02b8a5507f62a2c0e4886f177a37fc11287170e221e443978d5f06e219cc6694057806a000c1f98a5500061134002803507f60fcc545805f1836015c32582010aae35cc0e48a710706240c5de405780060fcc02c8c1b07f62a2c0e4856300ae049c5de8cc71bfe0a8c2a186390e36181c23884c918fd016600183f300b1017e00183fb1516072432e805f0c9608042ab9029053e0afc38b878900e616742cb40738cba192c10085572052188c3158c0509860f44001856f06f22464560868d1f3a114c10c405f899e000c02cc5630d32015e5de8cc70a8611d201ac005089a066c323800509960f4422684d11dca347431383530006158c01a823d064a0a5c12d819d0a7614d429f8da50832373c01b822906b201441248129113e158c1d3841900ae112c21983831eb23df47bd805f1e55015e2b183a718623dfa01ac005089a1344001889f09a22ccc2ce84cb1dca34740018057006a01cc01a8059012602541fa8c0d0f1e31f204ac4610876150c59089f5176e1b345c24093839201ce575878f1571016602c8a631512342453a405988c2274453086cd150d008632384cb07a22ccc68e86270126008202bc4d1000604a432384cb07a22ccc2ce8ee51a3a189c2b1803500ae084c6ee8093074e016406d8ebd012a01cc7a18385157502560e4824315760e147a840938a0217641ae835080af000c68e8ee509962ccc2ce84d1006a04a42b18021074e015c0398abb070a3f3a039c0730c02180c41f4073964210845c640579a3a2ccc2ce80590c8e0f4400181c503922aec1c2842111fe15042368a4900ad016653484210a862a1202bc64707a23474031801d068e08aa010c6270a0200841a8403594da2b140e48b931642150c62d4021899619b432383d11dca000c1e38357033a005c06381ef07e100165f78035089a0254010800506a60fcc1698d1d1dca2ccc051825b0832065c2ce8347006e015c00180590126074c0ef80e880af2fc4618849d0ece1e242ff88d1198500d65f780950042113400285630c4e34747728b33006a178c12a8056806b0014010844d012a0c9c68e8ee51666142401a81070146191c313835300060fcc2b182d315ba2fc415c810d02220c4c395869d00e60f241068213042e1b443378c45129e027c20a841f06c20f741788b791aed01ce0018add0a122ccc2ce81971a3a106477286270ac60c9c1b283472382025c49a80c7188a22d44a78f7301360e0c2198b85131201cc1128e6e81372d343c58769022a26ca01ac59d000600d204ac44d000a0084058809b17de000c7728b330146096c2ce834722d6031c11680df03ca071444f8094813712fc5f780031dca2ccc2ce809a81630084002844d17de000c68e8ee51666167420c80370137227c01acadd17e200d424e87670f120c742ff8b4d0cf629fa01bc325052e096c11485e1183e47a404d87a0806b00dc1c185450a86308a010c035089a008405884fd02a502c62268021000a2fbc32e835307e60b4c3138d1d1dca2ccc3f7859d00ae176c4f282dd038a024c04acbf118623f3a02bc59d06a6000c1f982d300ae024e2ce84630ac60e9c0018add17e2016415c8c31021a106c109831300aa20343a4872b077e14e485d405988c6158c1d38add17e20ae4618810d00aa413202bcadd17e230c424e87670f122d344688a8480432fbc2b1844d006a008468e84870c9a189c0df8057000a3b941d38003025230c444f8f7680af121c27d83350242304c2a58df108da04f201fc0cd1c3100860108bee806f2b745f88383170a2c840e48a60806302ec1f381b9038100862268ee51a3a0014001812906a6158c665916b0bee2d3c010850b074e304c23e824908f20d8429481a123be037c618889f1ef63d6479b8f7f1efa385c0c7805d12cd00862268d1d199645ac2fb8b330b3a189c01a865d000a17642f7803106c23ba429481a1045a0f2c06f802111460b72010c5d9199645ac2fb80030252070420880370a82157c0108059038a15ac56e8bf10f161e343b4871b113e2dea01bc5d900ae018c3db8218806311347728d1d22d62ccc2ce800506a6000c1f982d304b610e445c8ccb22d617dc2f785d908022d3c09485b90ac6068411680c901be10ac1bc83ad19fa) (ReplayFast.packedGroup 6 0x3bc402d847f11f60de4042405b80b6003a042cd7100e60c743c1877305590086115848b09ae191c1e88d1d22d6007c64a804102061a8200fc1fd1a3a122c599820d22d617dc4ee8a490412096c12c84d706a600142dc84550b9e37c453e80c9147a003e8599091146640fa002c021017a0014044800f0cba02fc04285f902ce025a002c003003e00840028de30fa5007e00f8085804200146908953017e02f42fa401f800600840428005010e32b46f1801f019a375c0cd8953084a021c042817880af378c5f7401f804202fc0028de312a602f401180150bf204ac010800512a6021c65680bf017a17e40c186231bc6015c0028de309b6008405f81830c46021404480051bc61374478852d0336005405a807912a602f44568087195a18a440984ff12321464233801f05ca063a00fc005004202fc4a980bd0bf202d44568de302de007c1774183804202fc0028de312a602f401180150bf2060c095c12b024a1fdc0cd8527030e13720c1c0051bc600840438cad12a602fc05e85f9030618540c580578b66015c267819b15ce044202bc0bd016a02fc456816f0112021c042852b09ea015c7ff8f8d19a2051c3f5418b800a378c26d8021017e060c30a8085011200146f184dd11e214b40cd8015016a01e44a980bd115a021c6568629102613fc48c84670a32062c175818f9dd215f4032418b800a008405f8953017a17e405a88ad1bc605bc01187bb003f007c89480d7220a2c8c33b81f6803f021c656857b041a007a0c1c005004202fc4a980bd0bf2378c0b781830b66062c267819b0fba3e3c2128b22831702fc29584d9030f16cc1d9816f017e02d40448083010e204c3fb839908d2015c790912f225644b48559119019e0cfa0c1c021017a02d405f88ad05e6008c6e580051bc6137426d819b002a02d403c80bd017e22b40438cad12a6204c3fb851906c2007c10485750d8d007e0418087003e1fc4122881c800b008400288ee8043000c0104179964610645458a27177a21bc69a8c9c81fb18a404a40a38cf628a202bcacb00d500860518057099635a401080a308b6015a010c0a300ae132c010800501fa01c6038817a829707840ac407183c21bbc2ef8b01195a07e40fe823b0c5219742a8858503d62d7a02bc0210146015c0a5807117b9052e0bc81e101f216cc0ec83a9029505e62ef81e1160207f40fc8297195a1bfc26f81e10556052a090c8a304c1028e010812102f2135405181e11dce16cc0ec83a902961d120bcc1210042028c6f181790a0604543a241798042028c0bc81211bc61d140bdc5df064a0a5c65687ff04b6067447c81ad0b0a373a0bcc1210146008428081151bc6048e1868440822b177c0f08629195a2c045b1916c8147028c0908021000a03f400284d11a3a14ec6098cbf02460454571414b847632b207ec0fd197904860a581211bc62f720a9c5270521052e0908005058504860488021052e015c0f08cad0dfe1372010c37d004103f6571830b1379032e2f687f8812715440498960804300840658de30e89032e01080a3800a19f40514021819a008407e80a78336132c14c84c3128e04a40908a270502029c75e86d9022e2c8c20c8c9d01963cea053c0a7151504860cd8299098604a426589470502018c591841923be3cec64e8a270197055c5de40638a0217740cd855119be0f1c0318429019633cc15881c31172086436d87ba81fb033401084cb01f903a609288eb005203a2010c0cd00420484076c4cf01da066c08840ed8b6618a407641119dca251c09485b3027a04445478a2b189a023475e80dba446036c66d8220822316cc09e8ee518ee052c63f89c715e2331c62f8bbd022233320a5cee5128e04a436c8ebd1516029c513413d88ba17741cb8d1b22a104860108ee501f9046e32e85d71a8903f60028cbc804300846f184db019a066c066802101622f146f182991516289c52a8c49011a3af45608e1d01fa2c8c20c8f1881fb15442eb89611a6633cc07980e88163378c14c85dd073e34cc07e8b23083208e45458bbd0162333207ec5dd073e34cc2a8896101d2079c47581b08043001457180fd004203340028a83033622c460e8c7118ae28740d38c3f08e22012010c0cd0336001407e80cd197a001468e8021023631cc62c8a1f175e26fc65b8cbb08e223d43f0411b8246045663889bd18ae32cc5d68cb90223234c238854911d903f6066800509a232f207ccbeb0526337c1c68cf281db192c3c982010a9e34846078b7c81d3018c671801c81bf15444b640d7873a4492066c07117dd032e214802f19e60e8c4b040b1844a4292051cae5137e0c1c5f2409f8c8e131c1e8845703de350c685409b8c8e131c30483d103de102c14340958a1214da049cd39003901ce20c867b190e249453d8c6a80e3001402fcde31ae1015e0028d70807f32642b7403d8706218a01dc67b139100e6283825502f6178a002c3f3000a242c002803d09aa00ec0018c3709a200e426584128073158c00a8027075a008c09580b5017a02fc26588ad00f2021c0128735080a015c01c830f0fba051c03887c70f9601bc0f781c9209500f63f2803b8c4e001405f80bd016a009c01180150006158c1698d1d1dca01e401d819b0996134409288ad075a1f7436780570be600f401b80ed007d00f605e80bf0be6158c0418ebd002a)) (q (ReplayFast.packedGroup 6 0x46fc10081fd04b2031c0598521001e29241ea81c1006213240238bc5007216dc34c8ef10092014a007c2010996000c002820d09921a647b683170642003a061c1bd054d02f6538898b01862e1461782a3147e02f42658b2918160bf419d87a90e3e2c24064409f8e260c7c04f40bd817a03262688c02817b02f4061c003157102f64c580050546132c4a18c0a816316c432d40a58212248a04fc2bd0c0a33fa04dc2250efa0a9a048c01502b5021631281b502021dea040ce7f1d06138c71e407781660cdc3db4073821e055c6ff877704ad01ae0e4815c809f18a4027406187763a2202bc017014901464648b4e809f177489b4047887e17da01bc7e5006700140048037008e0ecc2d98057099e014407682df0066066c094806a80670014836862905a6087c10e8e85049a424c3a691ef0d2e00cc783899b009e0c9c04a405183362c7c0bd40478012378c26d8005008e0b7c004805105320564873878105be378c00281c503ce15ec0d881070cae1ed438982c11a5101460398008808f0024314803700a201cc6f184db00c201dc49b804680ef0024314803700a201cc03084ff00eb067402d4061801218a401b80511bc6001403984ff022a018410f821d052a0a640cd807500ee021203ac4ff0c52014448c857d07b10186004803700e6378c27f81150c5201442d4819b016201d40eb81e70ae615e42bd8013025a03a4560823900c101d62d4819b1bc613fc314805104320a5403a807704da032203bc5510bae00743f38fd280eb13fc3148051123215dc1ec4037801207e41008081041e081c048807500ee1bbc0ac8037017a066c0bd8110806f1bbc0ac87a51bc600142678399106e1e6c0098899006e03d44b14091841e081c3d2820b040201143ff82350f4a1ffc6f1800502b210645918241151502060048de30102024404d903b025102460048de309b600140048091001201cc0cd800900e613fc08a82591bc60204100809f018608143d280b1019307745ec817881870024040809f03f208840f3883700e613fc08a812d158209646f1820103fa02c403085d701bd027e560807309fe045412c8de304020824058812d013e0e9425185770ae203a4030c06102f1027e4b0828d02f102060048de3000a02042d981f5013e030c16f8f6d09b2066c0028de30b660b7c26c81fd10e604f40ac82050f6e336c3e240c381da02f66f184d8813f0024040809b9bc6343a04bc29703c212e2040c009000a0204048c2df02b208248734081801201cc0cd8080810b106459190e8810300246f18a5500ff00147b240739bc61372035c89f12b501067a0900703e5007e00282d31e923d8479a83db1e9d00260048041003e01960cd8128803f00140cd801e80130104267800880a742d48208a332125014630a83e8806f1064293806b006d01060488008806f2c8c87c400f800a0b4c86890931eda03bc80c400b9f8a289a004c0410402014401b800f033a0d846c58009247e01e41298072801301441b080410c960f441008037033a003c2c4821900a6037406a81df047a0d1c063842d06be066c1a9800509b614ec29a853f0c1a0b9c3458ef10016477c6e48065032640848468009236a418a032c8eb027e3e540d8405386c206746c581ef1f66005c029806480e7005c032c13f0d66246426d405da0320f6c8494051801e136c31580410c9608045e78e988083003c00285b70d32439a01cc5b70d32434485a8d8b044243dc8798e8501a2096479f81950862017484987c500fe46d201bc00f09b900863de83bc801f003c0cd84d10252001400fc89f1ec9003e3238d1d1666189c00284d7003e0cc41a3800f08ae008449d8507032e031c02d80390832014417a829f00820a5c01b8219038a0194213818502a20de403981c51ae200145f38adc80e72bac67c8bb680cb118c20c815311f6149c20c843308fe43e2020cb3309ae141c0cb805b064e026c0324039864e135c2ed809b06c20862010c00f003e135c599859d0c8e347400280fb0a4e008420c8039006e118c8ad80408073007c1b0801f001e00848ad803880b701e41298a588073191c3138d1d09ae03ec2938b330b3a001410c809f0cd219b428288150081008626b864701f6149c0028021182645ac5a7915b094a23ec23f90e48043135c323834707a23474236802106c2456c10c40218c8e0f4404f81ef0cd2005c4b686211b95003e00f84d71666191c1e88d1d0c4e0b941078209041a008449d8507001e106413f8039006e09841f5809d11a900e613f841912760c9c2838353000a00e42f18527071e189464a8a3d1d0642cc068805a801f0c9c0cb84d70c8e0f441a980050b721fbc2ed846308da003c55b826f0a820de46b884d70a0e109c0a887ef06622ccc2ce8490801f135c283852706f623ec23f90b3051e003a010d16b0c8e189c68e801f1666083410484d7004201cc24080c280e72d3c00f8b33041e082410686471a3a00841e8852b09ae167400291df01020102010c347004208b416e40218b720d1c06380c90a56191c1e88353000a11b400784d706be40c40b28a3c803f2ccc00f820f0455007e010801f045501066b88073010a0de43a188fb0a8610cc6068c1518022e1c50083d71855007e245825b09ae2ccc2ce8d1d06a6001412c8209041a007c20c804122d627745a78bc505da) (ReplayFast.packedGroup 6 0x23ec442407b923601ec4f4810d13a5035e20b846281ab1ed438982c107f503460018032819f2bac0b58a36806f000c2638036819b1a843ca402b8cba00aa030c65100c1032e2f5836e8193191459740c7818a0fda05dc2a303920aa438b87110f221cbc41586731bb502de29f80508087010c50a40b5923e275a036c4cf00d902b61cc8006810f260408e406180c2021a053c63b08e22aaa04bc00307f50256049809505fa007c4dc4095803e000c56e4093803e0126024800516a9023e0018aa080c300140d7893e8093001433d8b68803f0014030895d00c2007c493808f009201844ca4049812a196c308864309a21354030801f000a14040538825152a024c02481290696057c04b82fb123e25bc4b985a11ee9029e04a865b0c26134426580610006025c1508935133a269c5b681c5039205cc4de409780c22512024c049128102561f98061138d023e030808f07e6271a047c08f0126196c32184d109aa018420080bd074e26f414280b72229024e32d861312c9023e030893507e601844e3801f0802036c046801f000613440ea4061800a12ac0018061011e132c1fd408f80c2132c17e808e80e3251c6e8406180060fcc030807105fa2bc2047c00516cd01c600283f316ce018600f800500e227b40388005168a00145ba807116ba001426a806100021344038807b0cb6185459e8b690b4e1d843b5876d0dc2232c6d9850d16a213dc770407b8216042454b407189aa02f417e806109aa000456784d100c2135400082fd158a11c4099801f09a2018426a80010cb618bc17e86130c2a12d43b78731063e1f8469f89e313b201ec29a807080f734fc4ec89db058e465c47183790afe22c2038c50109de054492c89d480c3007c04384d10cb61854317800300e2001403d830713a62a5c54c810b0fc21d843b5876d0dc23b740b8850d03d2018203dc00515262c5c58a89e7164a234c3b0876b0eda1b8476e84b10a1a2c6427b84ef02a22fca038c2fd0602275c5578ab108e21f840998e6280c32a645518517153501260028092803f007c0cd80870a7e018200fc53f0092025432d86430c2601ec00284cb0286135405d80c5017a01c47c0801e80e300140474049812a196c3088627018a140c02483550cdd012604a865b0c2201ec0cd86430c260014265814309a2135405d80bd012e007e0cd8005089201c40248e730b06007a04bc0bb018a0a7416a83b0812b066c043c003024501ee002819b08a1018603084d503360014373834f04e209ec6c540618336021c26a84cb000a050c03d815f00c225bc001891480f7021c03d8d7b16ca386203dc4cb09aa134432d808703321f040cd816d0c5e041c0be80e5017a064406b807b00c34414030910080f711241bc9021000a0f141a0847109321d843b684b5029204c470280ad1d42390c03d80cf1266063473888391cd1021e26a923f000a066c1a58703010d024e4ac82fb12e9007e002801f086a051c46d88e70b423e12043c4d50336132c00281430cb6134430989370b0602f400f843500e203c40a38f7680e30d2c0af84348047008c4ae40638ca200140d783028053142419680a100521fb202ecd9115e1014e3d78cc6808f0cb46d240398d92053a018c247055100ae68e825b083208a2014c189044621a2013c509065a18a41a88027005200b4015801b0a7e2432014c003004e028419685df0c5200a422c91450ea23732014c1e1006200a40508629065a09a404a40318142177c55480270ffa142401883e50eaa0e7c19681b704a20b840c44031865a177c314898f0345009e04b88c9004e028431483491bce49dc2a6839101c60142013c6a701ce1a9c089839708d50096314811a8047251417d8978804312a4636401f9fee3fcc1da8fea803b1384293400f8006197400e8033001e0d1c0cd84c3003e15442eb80f9053201c44b680630f6e024a00fc0030cba0074019864d033a007c2ab8201088d007e00e80030cba00cc0cd84c3099604a4002889f0992011a00ec00f23c600741928714803b003c0cd8953002a000c8f18025068e00140f7801d0cd217641c5801f0042135448540218112021c2ea8015004604944a980bf016a009c04883ab08ce0abc3ee8020803f02fc2fb82e90122074200ec0bf0112021c4a881c0801f003c001865d0066008c09f8df11d32233a007c64d001e273c48b400f807200c4001819b098604a41a98137003a175c2e48a49001e227c00f401d8276096c01c80310006066c26181290c9a132c0ce8005003a0d9414a88b9112a0f9c22187f900ba0e2c4a3805311363d0443e8af5151e0724660405d840a09341ee896c80a7000c0cd84c30252132c12d8005014e251c023c5b7008d007629f819b033a096c26180390062199c1b1801d03fa04dc6eb864d0992362c06581fd07ba0314001800504b600e426585b700c6029c0fd80d9126e23ec538401d800604a432684cb0cba001453e84c908861fe425b81bf1f820074420889f1362011e34c8f6c8073000c012825b12a600540f780230996066c00284c30fba049439a8f4107163f82018c0eb0c9a132c12d819d0336000c1a9800505a6130c09480310c46183c31082b102d20d9c2eb8a491bba17542648a5d001e16dc34c906d00ba4342018c0030336130c094825b01d61934265819d0b720d4c00283c105e2))) (q (q (ReplayFast.packedGroup 6 0x238c0838679005215142ff8a3706f207141b589f71d7e2f5450840298cf2041c0918375079a03d43da87310e26044c5128029176d041e33c80f90226041c32f86810cfe2eac0268b80820f0f3407a87b5063e01b405e88e30c6a03e427d865f06ea1c4c3c287b305be044c2f082a3054e041c08e85450bfe1a241bc846f034a004c19288fc823b0f341ba82df072a03e427d81230226178432f868100260c944bb40f982460dd41e680f50f6a1dd439887130f660b4c2008113006e0474014812501f211dc2a285470cf21a045128157231207c42748515032a0d0c1ef83e10e7104961ba83cd01ea1ed4389811d0e62044c014812501b2284c1ba83cd01ea1ed438982a7021203644d34125879a03d43da871306ea04741538731022600a418f806d017a00dc24a8a0d021219e44d041238ca21d1432e8113009a356a036c11300da0dd41e680f50f6a1cc438980290cf21a04042809d170101b61ba83cd01ea1ed4389806d054e047633c8bbe80db01b41ba82b7113d046e19385090165044e08991a6822b13b401b41138e7a06bc16f800501ea1ed46c4837482231b0401b40638006018a07cc6350591033e6b680ce819b0b4c0708b9081430dfc05e409d819a1984193829704c62d8c135809d0cba02841b2821b04ee4774114822708310336330832701420844103826706ca065c114821502aa222a050c2970dd6001432f80370cba066c19383650d8a2bb404e80a1026a14a4066404d8bc2140402640f7941e004a078d0db21ae138c80840df83920b02014c2a9054e0714014406180c2366a06ec06105690356030890e818f01846d240b980c20cca059c06106a102be030834c81330184346408780c21f8a042c061069101f603080f6809b01848b6404780c206ea013c06107b1004e030866e8023018400880ae800f0184013810b000603c432880470cba15446ad81e7000e3f0c26184a90c9e16a43ac400780c21944078810b000e011c6ad84ff0006009c026873d03c2175c03b81e70aa2254c32e84c3002615ec03e8481059602e44208087010a06ac327408789861f04360407d8bae1544043404d95820132009c013081e06cc06e40478ca22fbc261810b000612ac0b581c50c62037a003c10b0956000c078839f000e07142e08ad901bd009e07880990bae009c0858003008e02cc19380d50af634441c989530a0e221c08c807d02c6031a06ac02701e20264059802508c6042c25580bd0eb2085447d40b38ca22f7402380f10132009c08580d507260e942bd80f9098602cc42080b9849a1edc12c80b91b1502ce2eb8551130202cc06e84430f820b4207cc0f1021615ec42340d581e202644a9810b0aca03c426180990eb2001c328810b038a12ac0018daf020e16a406a82cc808f018404c8507008d026600184ab021605ac0e286510cf20fec6c983af16d1009e030810b01e219442ee839f004e19e407c873d199e375449d825523522efc1128d2f01321b5207cc813073e0b14013842901f1042e39e847b039e03c2081c4fb006d03c6078873c81df0184686834c806f327c54e803703360442063c5510bae03743db80c700ed021e06e808704621eda076c4cf017900de01b89b281d70e0c05e403781d63274340803717ad03ae07680eb09a2040c0018129007a3d92076c00315ad03ae077803781da03ac0028113006e378c77280bd174a286462989f3192100de07584c70216149c00288d9147a370c01b411380062b74085c00315ae03ac00284d109aa02f46f1810b186e003c20c80030252132c0818d231ede00cc5ac8c53100227cc432410b800625144d78969132e27cc49041038212043450340eb81d603b60818c9c81d7000c56b80eb099631944d980ed1ad62d42076c0eb09a2314a075c0eb017a000c07684c70c8a0b3c56e8a17169631544d682a1007a076c1c1810a81db31940768c9e821702c464240ed8cf6000c56e8a17169638c44d640eb89a61354266810b01d6327c089867b01da26b2085c0030215044e33d8c6281db19ec07641118cf6321a085c4d515b9040e33c8c9e820327240868c6080c336e4316803d0c52189c03089c681f732e42f28cbe81f314241ad839f03ce075c5bf8cf281d33794074823f1de9037e32b87b50e26194406f881881eb19445f782df000a03d46ca865681eb0b7c00286791392195c001881901ea130c63040f5821a17f2078c1af15dd03be64f867b1495039e33f80e681db35ac5a540eb932e2cec5038e31189d027e086809e81d337944088243206d002600180d90011039e56e8b030111037e17b80de8053041c01440e3957a27840468a3a814f05ac32b408f821a3152024c10b1289005600a8aa6807b00f417e8bdf007a0bf404b80950b622b8c01e82fd012e2b7426880490c7e02542da80bd0996150c5568ac5159e0a9456d4049812a00f417e80970b5a2ba201ec09301c616b401e800516b900f607180930b6a038c024808f017a13442658093000a16c45ab80930b3a00142a18b45167a00f43f0408f81c6023c02480a7000a2da2053c0930b6a02f42d884cb060e0014073854305ee2d142688b3d021a0e0c05340e7800a2c6c0cd89ea81c70014047830b16cd023e002808e81bf0aec1fd40dd8b9e2b1c2e940db8bb619740bf40d989860e1a044c2bb15b9020e04480830806) (ReplayFast.packedGroup 6 0xf4095801501ea293415087110e5e004c8d4803501b617044ef8ddb00c60de40ed401382562934388886f00a61524675846f0e2e1e4405685bd07a60454413847300d6004a00ac5010056003c437819b0016000c003804301da00f4095804d015a10647b78dc7002a04a426180d0809b080409591a900ba036c38882250e5e030c13e833102a2055c5bc8036801f000c01583fb00ca003c0cd800b000600ac02180ed007a04ac027806d0e221c7407a804d00261ea406d833b00ed0136095850109860134083812e806304ac0188a4c80cb00ac00183fb00ca003c261802b0336002c07a80ed179a04cc0094065800e066c015800b178a000c0148070809b00f40278c1b0e321da440d400b8056002a003c0070056066c0054007800600ac076803d00ca00ac00380430256036c38c86df234604440a88170800f000c01583fb033603b401e812b0252001c03782a7025601cc691804c80df1c6436f812b01ce013403a80f8800f00ac07680430336000c0948325007a04ac69180650e32022c36f810102e227340a88007006e11bc037406580060192045c7190dbe01d68d180da80df1c643b4839b183500ce055803300ea2224053406b8986306a027c06d0579010e0cd824e80631c6436f8175005346a404680e6804f009c5294025800600ac1fd802b00520a5c01282950506000c076803d025600c41508a4d0e221c7416980290056000c076803d008614c445c8521088a004c0a181330f5219cc7ed4043805601da018d1a901ea003c06d886f249e00c469081c9000d00a601484c30056306c027802b01ce04ac01580ed0052000c26480430ed61c6c01e806580ba0fea021c0a1093900a6027802505360a5c001802b03360d8429880650086133c014404380560d84012853100860196100864b19120342021c043000600ac076803d06c2066c095814300ca039408883fb0016248c06d406581da00f47b58f611e4e19d405c40438056136a014c0a901da01c460d80e30052010a027c295005614c422f819b004a0a5c02792230e0624c41398422809f000c01580ed007a14c41b18297004a22e406586eb009e00d6003807707f621bc8d480bb01b5009e0468072804b00d4015802509fe01940358027015901ae01580ed000600f487440658832009e32e85d7004d009601a802b000603b401e812b00ca009409b4065805602b443780530a9200fc14b8003005603b401e812b2352026c06d405d82560a9c06d403f8056025a01ac02b00a60a5c141800301da00f4003803507f60a5c001802b01da00f4095803f0e2e037c8d4403f8f12033c2f440358182001c029812b006a00fc8d4805d024e072406f806b018e1c5c1bc845d0d361e44125808b01a6108c66a886e807f04ac1fd80072352072468b80de806b001c34c803501d6306a01ac00707f62e8c8d4402b800604d401e894509a2007c2d8859d09aa04ac01589bd133a03ac01f402b80ca000c09a803d128a134400f85b109aa3474095813d006a00ac0268419074e26f4037922d1efd04f64de81c91269019600184d100c904ee0378376826b066c09a413782523d9209ac4d1000604a40958f648263000c44f412b8256000c0cd889e825f03ec08a412b89a2066c076812b02121344005412b8006365a092c105022901ae06f8a7900d502f61db80bc82470eec05e411d876a02f2089c3b90179043e2708722806f13bc01b410b89e600da083c3ed006d041627c8036820313dc01b40fb890e00da07cc65f006d008e0028022813b23ec05e4023807a008a02dc3cf00b501be2b1806e80c7318404e833b00c501b615182a100d9001e0038cbc81eb001c5b340e3800e038a076c007138d010e003804280e3001c03840e7800e312206dc0071779033e0038d7e818f001c09740b9800e0412056c007164502ae0038b46814f001c5cd409d800e2cfa044c00714dd01de0038cd280eb001c6414073800e2e3a036c0071619018e0038b948067001c5394029800e35ac5b3401398fe001e003873c802303ec6594009890200da003cd5b0012000c00384c3099e004457380328023002427f82df07e6186c6e280750dd5001e0048007099e00240038011098a0022008c3f30c6200240038013015a195c3da871302b2071400180e6801300440a580088023356c33c8029021607141ba83f31b262da445e871b0f72029c0048bbf151a00a408581e7038a33dc1ba865d0bae01dc1e9873d004a28a40878073006e004405c8c4b01560dcc75d402986ea0fcc07a87b50e262efc08082a68013002457740138ca21604004c06300da004c089856301120e2c1e6800900da004c044838b0a0e044c19680f50f6a1e14063802900da2eec6ad889301d902260e2809d022601b406d81c5005201b40c082df01ea1ed43c2856f070202f4267818105be03d43da87850ad6180c389800301110276001816b079a03d43da87850e26033a004c297013a0f8c00440f7881e00da036c3cd19ee03d43da878505be004c328873d00520b8c0e287d5071500a6767801381f213ec32f81130bc203dc0098029024631ea009c02901f213ec32f8375056e0f3407a87b50f2e1e1416f81130bc215142ff8a3706f207141b5868100260c941978bd0805303e427d806d017a0dd41e680f50f6a1e5c18f87130f0a1ecc16f81130c6a)) (q (ReplayFast.packedGroup 6 0x3c00380011a8e16c46b88001000e2fc4007800300020034003889f1a8e16740098009002a03ac24e87670f1217fc5a6802912ba24d44e182a1064a0a5c0058e5122b6071435740298002000c006889f093a1dac38d8015002600f42a989851615004e01980130cf62efa009c00f0006003400081291dca00b4002802f1ed2001c26b84af1bc6004c6918b330b3a005415387190d261da401b803b1ec612745d183a7005229b408188248077000407580bd029e267201bc0150002315c4de8985017a00d2019c00f000a00340008de31dca001c00a8c5514362eac4c280eb1ae100be000800d026100b6006853f120900a600a8001014a2672009c00f002a000c00089f5143a283450982a3019203ac6df400d801a19ec4e48bbf001e004c0cd805f000a00045f8800f002a0a8c0868ac319ae03ac0648c80801b004c0cd8bab000a066c4dc800f002a0a8c0008c55064e043401a894319ae003463580c9014203ac61e80fd1945004e00989c9002600b4000819b00522fc400a8033021a027c66b86c901d600bc0a6403385460a84587402f801e0054064802f15863202017cb0f02662e72014c00f0052066c2d88d70802700a40cd80311ae2003c01485b5005e00b4000819b002a000c33d8bf11606004c0758cd6806316c4007402f83362882016c19b000600f44e48003007a2882014c0030076003c32d864503362ec4000819b17e200540148ac303362e22014c01512d235ac5854027801e2b4c32d40259eee0ae482540158006001c56e4013811e2b72004cd1d001d0006007801309520024269800109a2005401e8f6515ba042400ec0a31435005600784d11711004e0078013001213448ad4013801e002426984d1120a003c00a80f709a6000426880d90025005600784d301b2000400484d113ba24140168013803a00ba004c00f002a00cc28384d30002134406c865b0c2a12b401280270026065c1e18009005200be04e8037005d009e00780250a0e00cc00a865b0c2a12b4269800109a2036491f8009003a013c01e803100aa445c89681131d5d0096007801501b2141c019865b0c2a12b428d8327039a134c00084d108c6103421e802702ee009401dc03d00760252012c0f10102044c8734015801e141c19384d3032e005402d80791b561ad200ac00f032e012c49d80330a0e0c9c26984d1002a010c01f804d008e014c231846b083a046c042840d018a2bb411b8365041a084c18c81770049014e00784d30066005404e404f801e134c04e4047801e00cc26984d1008d01360078015009600cc26984d101b20344023c0bf097a2d3c0414043a29e027200ac00f0066134400a800901ed00fe01980f7005b03940884015801e134c000803d009624ec0198507064e134406c801d0062005424284a1005a00bc20e810f031100be7519121017a444a016c46300aa448200ac00f0a0e00cc256811f023213442698001007a0364018801d128a00140a1804b0b5a196400a802d01ba010c0078507006612b408f84d109a6000401e80d9006200744a28005028619640588197009616b4231846b010a031457680af040600fa00ac00f000a1a8c32c80b1064e02640178015008e0a5c027803e8087003c00286a30a0e00cc256811f09a2134c000803d01b200c400e8945064e050c32c80b1009616b40b68043009a013c00a817d078602bc02a823d1d5e058478f404f800a33ea026c32711720d92021c00f0cb202c4576836504b60834109803f8c82010c01f404b801e00cc28384d30002134406c861b01f212b400e81971ce60132019c00f0a0e0c9c269800109a20364019825f01f200740cb804b009b1bac37b8037807a00c2019c00f01b20c9c01b8b33028612a426984d116ea065c02580d70066013c1b28205009a00e601c8e7c809b003c2698001007a024c4a2804d00a6048c7c182b920a1014e7fb82d72209013e13d8cfb08c901360498e2f05ae3a22019c00f09a2134c01b8b33032e012c06b80d90286362c67d80331f7a024a019c0330073439c09190e2806f003c2bb85ad01b219643308507064e12a4692849f09a600040cb80d10096050c01b89450072005414b820d06c204f401f4043925e07244ab403f80ce257201cc00f01b2198428383270952349406885770cb2127c269800101de077c17380d4806f003c06c83270cc2141c2548d2501a2050c26981970096000401e80371cf9005600a86ae806f12a42034035821a027c01c4031806226ac4dd40318a2e00c2019ce7d1cb638bc16c8092806314444d2402b8b5a003a004c009020a03640bb8197022200a4085400b852e08bc0e9800a8053467444a402780120492012d0e52026138c8704015808e0862009c1971ce5003e5f780070e89002e1928ab2800f00ac07680250086001c0cd800b001e004c01f80150662009c4378003007a06741ea80a9009a02b420c80291e11009e01f802b0026066c0058003000e03b401e803101e9005601f802b0336002c00180ed007a005401f8013001e066c0058003000e00ac021812b020200cc0138035022e04b475e403582222f14038403381f221bc00180ed007a0a9c151834501861c440a88807044a1cbc0888037011203ec4a180d10065005602e87110e5e016406d40138056000c1fd80430a0200ac007886f0336002c001800701da) (q (ReplayFast.packedGroup 5 0xc011c12900fd00760038001002a017c02e800f0b3a0024005800500c2106400e80eb003e008c6db808500da00942a185e51cc231ea012cc7508e20132011c001001a002c0028703074e00863758084803f0004006800b000a371c86f8085074d007600a800100ba018420c805f000a00448744007802a0034003401b80020014375800b001e000c01080670139005e0008003001e002c0028045042e085410780e920ce005c0148001000a0b4c7ab80411d79005e00080430d66021c1774001803a000400b80470012036400d833d00ae0144012401d802e00fc0188036803700040a180090039005e0a18001802a008c0008017219246ac03540018006003400b8001025200660118f648003139403d833900c600040248006802f000c005853f003e00c400b8019004e0ffc010800d10860e9c0428d43051600b4015801b00b2051473e402d95da1d5c6ef402b80060c8c4a290c91ee20ae4822401f802e007c29f80388047000c01140278a7e002c00b80258006008c04e401b807a016200bc7030016000c00b803d0a5e02540188945005a003400380eb042a48fc01240178e06005a00cc00d0012002c0ff40178016003401d80170422085c01390c900b6435200bc53f001648fc01d800b008a140c00b8755006645a449b80b3003208e407480552191005e017800b003624dc00b401b807600340058059218e047409d803121a1005e0058045012245a429a81990032005c00d8035024201847fe82750476362c062802b07f243a4201806c806b00bc01d800b008a00340018035218e3bec7b08dd9081228bc0868a64806b000c01d800b008a01a4006805300aa019407480a1046609e401a8de115e500e6005803880db311c62585e51885013656a804c80cb01b40328b3880b7014c075805a8003000405a406d80020332035c001033d019e00080b680470004011405180020142007cb33001d019600080e080c7000448f405f9bc6003a02ecc37001d016e00088e680b300040af40558002235a029c0010681013e0008a5a809b000445d404b80023662023c4cd001d010e323800e807f1914007403b80020d2a01bc65b001d00ce3358d02805f0004001802321c500b600080051aba25ca010c021115e003c32c857100f900a60798f5b01b223aa00ec0011ea5005600087e480270004417400d89a2003a005c4d5001d0026265800e800f23f4000c00f00120324009800d002a0004003899d18a22cf47188a0c800f002c0038b888017004c00380ff001e002c00480150192001c7188bb08017003c0068003001200f400a810d0192004c4f68a0b14250026003800d003a) (ReplayFast.packedGroup 2 0x5400080030032013c00b801a8007001c001804b021a004a000c001001e0014006800902720082004c01500020174006806108320074003805f001e1674004800b0046007c008831d0f161da46258c8b1901008e0758140801b000400a800d003a000c2728022803b00540068003003a227c00a8001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32566 : (runProg 6 (evenMask 217) (s32566,get4 s32566 0) p32566).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3076 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h35 h56 h64 h76 h79 h80 h84 h92 h93 h99 h108 h120 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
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
  have good : Claims4 f s32566 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4092,Z7291,(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5001 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1924,(R Z5662 u127 127),Z1924,Z1924⟩,⟨(R u57 Z2945 57),Z6722,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,Z7620,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R (R Z5295 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),(R Z6843 u92 92),(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4718 u127 127),(R (R Z7777 u35 35) u99 99),(R u65 Z430 65)⟩,⟨Z1400,(R Z5423 u93 93),Z1400,Z1400⟩,⟨(R u126 Z2388 126),Z6056,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3527,(R Z6995 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u80 Z691 80),(R Z4840 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1724,(R (R Z5520 u93 93) u127 127),Z1724,Z1724⟩,⟨Z2608,Z6408,Z2608,Z2608⟩,⟨Z3763,(R (R Z7152 u35 35) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4254,Z7371,(R u65 Z27 65)⟩,⟨(R (R u84 Z1022 84) u92 92),(R (R Z5048 u56 56) u120 120),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨Z1971,(R Z5697 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2962 121),Z6746,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z293,(R Z4510 u127 127),(R (R Z7667 u35 35) u99 99),Z293⟩,⟨(R u57 Z1239 57),(R (R Z5324 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),(R Z5837 u127 127),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3372,(R (R Z6864 u35 35) u99 99),Z3372,Z3372⟩⟩,⟨⟨Z485,(R Z4743 u76 76),(R (R Z7824 u35 35) u99 99),Z485⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5440 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2432,Z6128,Z2432,Z2432⟩,⟨Z3575,Z7034,Z3575,Z3575⟩⟩,⟨⟨(R u80 (R (R Z806 u76 76) u79 79) 80),(R (R Z4867 u76 76) u127 127),(R u80 (R (R Z806 u76 76) u79 79) 80),(R u80 (R (R Z806 u76 76) u79 79) 80)⟩,⟨Z1756,(R Z5561 u93 93),Z1756,Z1756⟩,⟨Z2669,Z6484,Z2669,Z2669⟩,⟨Z3823,Z7187,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R Z7529 u92 92),(R u1 Z43 1)⟩,⟨Z1079,Z5209,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5742 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z6771,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4588 u127 127),(R (R Z7717 u35 35) u99 99),(R u71 Z328 71)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5374,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R Z2241 u99 99),(R Z5862 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3424,Z6901,Z3424,Z3424⟩⟩,⟨⟨(R Z543 u76 76),(R Z4794 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R Z1577 u23 23),(R Z5472 u127 127),(R Z1577 u23 23),(R Z1577 u23 23)⟩,⟨Z2507,Z6200,Z2507,Z2507⟩,⟨Z3613,(R Z7085 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4895 u56 56) u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1857,(R (R Z5586 u93 93) u127 127),Z1857,Z1857⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6552 u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,Z7229,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4376 u93 93),Z7572,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1123,(R (R Z5255 u56 56) u120 120),Z1123,Z1123⟩,⟨Z2074,(R (R (R Z5787 u56 56) u120 120) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3197 126),Z6817,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4662 u56 56) u120 120),(R (R (R Z7748 u35 35) u92 92) u99 99),(R u71 Z366 71)⟩,⟨Z1364,Z5404,Z1364,Z1364⟩,⟨Z2295,Z5984,Z2295,Z2295⟩,⟨Z3458,Z6953,Z3458,Z3458⟩⟩,⟨⟨Z625,(R (R Z4812 u76 76) u127 127),Z625,Z625⟩,⟨(R u80 Z1640 80),(R (R Z5503 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2556,Z6272,Z2556,Z2556⟩,⟨Z3707,(R Z7128 u92 92),Z3707,Z3707⟩⟩,⟨⟨(R u84 Z903 84),Z4950,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1895,Z5639,Z1895,Z1895⟩,⟨(R u126 Z2818 126),Z6656,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4016 u76 76),Z7259,(R Z4016 u76 76),(R Z4016 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4197 u93 93),Z7337,(R u1 Z13 1)⟩,⟨(R u84 Z1000 84),Z5015,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1937,Z5675,Z1937,Z1937⟩,⟨(R u121 Z2949 121),Z6726,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4476,Z7637,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1205 u20 20) u23 23) u56 56),(R Z5309 u127 127),(R (R (R Z1205 u20 20) u23 23) u56 56),(R (R (R Z1205 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2123 121),Z5821,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,(R (R Z6849 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z452,(R (R Z4723 u56 56) u120 120),Z7784,Z452⟩,⟨Z1407,(R Z5427 u93 93),Z1407,Z1407⟩,⟨(R u126 Z2394 126),(R (R Z6076 u35 35) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3546,(R Z7000 u92 92),Z3546,Z3546⟩⟩,⟨⟨Z703,(R Z4845 u76 76),Z703,Z703⟩,⟨Z1739,(R Z5532 u93 93),Z1739,Z1739⟩,⟨Z2613,Z6428,Z2613,Z2613⟩,⟨Z3780,Z7160,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4274,Z7386,(R u65 Z31 65)⟩,⟨(R Z1046 u23 23),(R (R (R Z5055 u56 56) u120 120) u127 127),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z1975,(R (R Z5702 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6753,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z297,Z4540,Z7679,Z297⟩,⟨(R u57 Z1254 57),(R Z5332 u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2177 108),(R (R Z5844 u56 56) u120 120),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3378,Z6869,Z3378,Z3378⟩⟩,⟨⟨(R Z489 u76 76),(R Z4749 u76 76),(R (R Z7832 u35 35) u99 99),(R Z489 u76 76)⟩,⟨(R u126 Z1544 126),(R (R Z5451 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6146,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3583,Z7044,Z3583,Z3583⟩⟩,⟨⟨Z811,(R Z4874 u76 76),Z811,Z811⟩,⟨Z1760,(R (R Z5565 u93 93) u127 127),Z1760,Z1760⟩,⟨(R u84 Z2696 84),Z6500,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3837,(R Z7205 u92 92),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4330,Z7538,(R u65 Z64 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5222 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2030,(R (R Z5750 u56 56) u120 120),Z2030,Z2030⟩,⟨(R u121 Z3058 121),Z6794,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z334,Z4608,(R (R (R Z7734 u35 35) u92 92) u99 99),Z334⟩,⟨(R Z1336 u92 92),(R Z5381 u127 127),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u108 Z2273 108),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3433,(R Z6907 u92 92),Z3433,Z3433⟩⟩,⟨⟨Z554,(R (R Z4798 u76 76) u127 127),Z554,Z554⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5480 u127 127),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u57 Z2518 57),Z6216,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3653,(R Z7097 u92 92),Z3653,Z3653⟩⟩,⟨⟨Z882,(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z882,Z882⟩,⟨(R u108 Z1861 108),(R Z5607 u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2755,(R (R Z6576 u35 35) u99 99),Z2755,Z2755⟩,⟨(R Z3986 u76 76),Z7242,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩⟩,⟨⟨⟨Z141,(R Z4400 u93 93),(R Z7591 u92 92),Z141⟩,⟨Z1127,(R (R Z5265 u56 56) u120 120),Z1127,Z1127⟩,⟨(R Z2080 u120 120),(R Z5795 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3207 126),(R (R Z6822 u35 35) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4672 u127 127),(R (R (R Z7753 u35 35) u92 92) u99 99),(R u71 Z370 71)⟩,⟨Z1384,(R (R Z5409 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6004 u35 35) u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3496,Z6968,Z3496,Z3496⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6292,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3713,(R Z7132 u92 92),Z3713,Z3713⟩⟩,⟨⟨Z908,Z4956,Z908,Z908⟩,⟨Z1902,(R (R Z5644 u56 56) u120 120),Z1902,Z1902⟩,⟨Z2839,Z6670,Z2839,Z2839⟩,⟨(R Z4030 u76 76),Z7264,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4220,(R Z7354 u92 92),(R u1 Z18 1)⟩,⟨(R u84 Z1008 84),(R Z5020 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1955,Z5682,Z1955,Z1955⟩,⟨(R u121 Z2954 121),Z6737,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z269,Z4486,(R Z7649 u92 92),Z269⟩,⟨(R u84 Z1209 84),(R Z5313 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2131,(R (R Z5825 u56 56) u120 120),Z2131,Z2131⟩,⟨Z3328,Z6854,Z3328,Z3328⟩⟩,⟨⟨Z460,(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7798 u35 35) u99 99),Z460⟩,⟨(R Z1416 u20 20),Z5431,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2404,Z6092,Z2404,Z2404⟩,⟨Z3563,Z7011,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z722 7),(R Z4853 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5541 u93 93) u127 127),Z1744,Z1744⟩,⟨(R Z2660 u99 99),Z6448,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3789,Z7176,Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4290,Z7495,Z35⟩,⟨Z1062,Z5198,Z1062,Z1062⟩,⟨(R u7 Z1986 7),(R (R Z5714 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),Z6758,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4556,(R Z7692 u92 92),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),Z5343,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2210 u35 35) u44 44),(R Z5852 u127 127),(R (R Z2210 u35 35) u44 44),(R (R Z2210 u35 35) u44 44)⟩,⟨Z3386,Z6877,Z3386,Z3386⟩⟩,⟨⟨Z497,(R Z4774 u76 76),Z497,Z497⟩,⟨Z1553,Z5458,Z1553,Z1553⟩,⟨(R (R (R Z2476 u16 16) u44 44) u46 46),Z6160,(R (R (R Z2476 u16 16) u44 44) u46 46),(R (R (R Z2476 u16 16) u44 44) u46 46)⟩,⟨Z3591,Z7048,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R Z4879 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,(R Z5577 u93 93),Z1764,Z1764⟩,⟨(R u84 Z2707 84),Z6524,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3854,(R (R Z7220 u35 35) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4352,(R (R Z7547 u35 35) u99 99),(R u65 Z68 65)⟩,⟨Z1107,(R Z5231 u93 93),Z1107,Z1107⟩,⟨(R Z2054 u56 56),(R (R Z5758 u56 56) u120 120),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,Z6800,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),(R Z4618 u127 127),(R Z7739 u92 92),(R u7 Z340 7)⟩,⟨(R Z1340 u92 92),(R Z5389 u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u108 Z2280 108),(R Z5871 u127 127),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3443,Z6912,Z3443,Z3443⟩⟩,⟨⟨Z599,(R Z4802 u76 76),Z599,Z599⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5485 u56 56) u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u121 Z2538 121),Z6244,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3668,Z7110,Z3668,Z3668⟩⟩,⟨⟨(R Z888 u20 20),(R (R Z4934 u56 56) u120 120),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1867 u99 99),(R (R Z5622 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2769,Z6592,Z2769,Z2769⟩,⟨(R Z3998 u76 76),(R (R (R Z7250 u35 35) u92 92) u99 99),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4412 u56 56) u93 93) u120 120),Z7599,(R Z164 u20 20)⟩,⟨(R u71 Z1163 71),Z5277,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R (R Z5804 u56 56) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z3219 64),(R (R Z6832 u35 35) u99 99),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R Z7760 u92 92),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),(R (R Z5415 u56 56) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,Z6020,Z2345,Z2345⟩,⟨Z3503,Z6976,Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4828 u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),(R Z5511 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2589,(R Z6364 u92 92),Z2589,Z2589⟩,⟨Z3722,(R (R Z7138 u35 35) u99 99),Z3722,Z3722⟩⟩,⟨⟨Z917,(R Z4966 u93 93),Z917,Z917⟩,⟨Z1909,(R Z5649 u127 127),Z1909,Z1909⟩,⟨(R (R Z2873 u120 120) u127 127),Z6708,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,⟨(R Z4044 u76 76),(R (R Z7272 u35 35) u99 99),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4243 u56 56) u120 120),(R Z7360 u92 92),(R u65 Z22 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5033 u56 56) u120 120),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1963,(R Z5692 u127 127),Z1963,Z1963⟩,⟨(R u121 Z2958 121),(R (R Z6741 u35 35) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z288,(R (R Z4502 u56 56) u120 120),(R (R Z7653 u35 35) u99 99),Z288⟩,⟨(R u84 Z1220 84),Z5318,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z5832 u56 56) u120 120),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3352,Z6858,Z3352,Z3352⟩⟩,⟨⟨Z473,(R Z4734 u76 76),Z7815,Z473⟩,⟨Z1464,Z5435,Z1464,Z1464⟩,⟨Z2415,Z6116,Z2415,Z2415⟩,⟨Z3569,(R (R Z7021 u35 35) u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u80 Z799 80),(R Z4862 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1752,(R Z5551 u93 93),Z1752,Z1752⟩,⟨(R Z2664 u99 99),Z6464,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3805,(R (R Z7181 u35 35) u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4306,(R Z7522 u92 92),(R u1 Z39 1)⟩,⟨(R Z1074 u93 93),(R (R Z5205 u56 56) u120 120),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u7 Z1997 7),Z5730,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3029 57),Z6763,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4578 u56 56) u120 120),Z7699,(R u71 Z321 71)⟩,⟨Z1302,(R (R Z5360 u56 56) u120 120),Z1302,Z1302⟩,⟨(R u108 Z2221 108),(R (R Z5857 u56 56) u120 120),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3413,Z6889,Z3413,Z3413⟩⟩,⟨⟨Z519,(R (R Z4785 u76 76) u93 93),Z519,Z519⟩,⟨Z1560,(R Z5463 u127 127),Z1560,Z1560⟩,⟨(R u108 Z2491 108),Z6184,(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3608,Z7062,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4886 u56 56) u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1834,(R Z5582 u93 93),Z1834,Z1834⟩,⟨Z2719,(R (R (R Z6542 u35 35) u92 92) u99 99),Z2719,Z2719⟩,⟨Z3864,Z7225,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z87,Z4364,Z7565,Z87⟩,⟨Z1116,Z5243,Z1116,Z1116⟩,⟨Z2058,(R Z5778 u127 127),Z2058,Z2058⟩,⟨(R u108 Z3105 108),Z6810,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4640 u56 56) u120 120),(R Z7743 u92 92),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1349,(R Z5396 u127 127),Z1349,Z1349⟩,⟨(R u108 (R Z2291 u76 76) 108),Z5964,(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3449,(R Z6922 u92 92),Z3449,Z3449⟩⟩,⟨⟨Z611,(R Z4808 u76 76),Z611,Z611⟩,⟨(R u64 Z1615 64),(R Z5498 u127 127),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R u121 Z2547 121),Z6260,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,Z7120,Z3689,Z3689⟩⟩,⟨⟨Z897,Z4941,Z897,Z897⟩,⟨Z1885,(R Z5631 u127 127),Z1885,Z1885⟩,⟨(R u126 Z2806 126),(R (R Z6644 u35 35) u99 99),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4008 u76 76),(R Z7255 u92 92),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4452,(R (R Z7612 u35 35) u99 99),(R Z189 u76 76)⟩,⟨(R u71 Z1171 71),Z5288,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),(R Z5810 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z6839 u92 92),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R Z7767 u92 92),(R u65 Z422 65)⟩,⟨Z1393,(R Z5419 u93 93),Z1393,Z1393⟩,⟨(R u126 Z2380 126),Z6036,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3519,Z6987,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4835 u56 56) u76 76) u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,(R Z5516 u93 93),Z1712,Z1712⟩,⟨Z2599,Z6380,Z2599,Z2599⟩,⟨Z3738,Z7146,Z3738,Z3738⟩⟩,⟨⟨(R u84 Z945 84),Z4981,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1920,Z5653,Z1920,Z1920⟩,⟨(R Z2877 u127 127),Z6717,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4074,(R (R Z7277 u35 35) u99 99),Z4074,Z4074⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4100,Z7314,(R u1 Z5 1)⟩,⟨Z969,(R (R Z5009 u56 56) u120 120),Z969,Z969⟩,⟨Z1925,(R (R Z5669 u56 56) u120 120),Z1925,Z1925⟩,⟨(R u57 Z2946 57),Z6723,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4468 u127 127),Z7624,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R (R Z5300 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u121 Z2117 121),(R Z5816 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z6845 u92 92),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4719 u127 127),(R (R Z7779 u35 35) u99 99),(R u65 Z431 65)⟩,⟨Z1401,(R Z5424 u93 93),Z1401,Z1401⟩,⟨(R u126 Z2390 126),Z6060,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3531,(R Z6996 u92 92),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z692 80),(R Z4841 u76 76),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1726,(R Z5521 u93 93),Z1726,Z1726⟩,⟨Z2610,(R Z6412 u92 92),Z2610,Z2610⟩,⟨Z3775,(R (R Z7153 u35 35) u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4264,(R (R Z7377 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z5051 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1972,Z5698,Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z6747,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z294,Z4520,(R (R Z7668 u35 35) u99 99),Z294⟩,⟨(R u57 Z1242 57),(R Z5326 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,(R (R Z5840 u56 56) u120 120),Z2171,Z2171⟩,⟨Z3373,(R (R Z6866 u35 35) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z486,(R Z4745 u76 76),(R (R Z7825 u35 35) u99 99),Z486⟩,⟨(R u126 Z1539 126),Z5441,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2438,(R Z6132 u92 92),Z2438,Z2438⟩,⟨Z3579,Z7037,Z3579,Z3579⟩⟩,⟨⟨(R u80 (R (R Z807 u76 76) u79 79) 80),(R Z4868 u76 76),(R u80 (R (R Z807 u76 76) u79 79) 80),(R u80 (R (R Z807 u76 76) u79 79) 80)⟩,⟨Z1757,(R Z5562 u93 93),Z1757,Z1757⟩,⟨Z2674,Z6488,Z2674,Z2674⟩,⟨Z3830,Z7202,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4320,Z7531,(R u1 Z45 1)⟩,⟨Z1082,Z5218,Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R (R Z5744 u56 56) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),(R (R Z6772 u35 35) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4592,Z7724,(R u71 Z329 71)⟩,⟨Z1319,Z5376,Z1319,Z1319⟩,⟨(R u108 Z2269 108),(R (R Z5863 u56 56) u120 120),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3425,Z6903,Z3425,Z3425⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),(R Z4795 u76 76),(R (R Z544 u76 76) u79 79),(R (R Z544 u76 76) u79 79)⟩,⟨(R Z1578 u23 23),Z5475,(R Z1578 u23 23),(R Z1578 u23 23)⟩,⟨(R u57 Z2509 57),(R (R Z6208 u35 35) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3620,Z7087,Z3620,Z3620⟩⟩,⟨⟨Z859,(R (R (R Z4898 u56 56) u76 76) u120 120),Z859,Z859⟩,⟨(R u108 Z1858 108),(R (R Z5595 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2746,(R Z6560 u92 92),Z2746,Z2746⟩,⟨Z3915,Z7232,Z3915,Z3915⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4380 u93 93),(R Z7578 u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5257 u127 127),Z1124,Z1124⟩,⟨(R Z2077 u120 120),Z5789,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3198 126),Z6818,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4663 u56 56) u120 120),(R (R (R Z7749 u35 35) u92 92) u99 99),(R u71 Z367 71)⟩,⟨Z1365,(R (R Z5405 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2310,Z5988,Z2310,Z2310⟩,⟨Z3491,(R Z6961 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z632,(R (R Z4813 u76 76) u93 93),Z632,Z632⟩,⟨(R u80 Z1646 80),Z5504,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2560,Z6276,Z2560,Z2560⟩,⟨Z3708,(R Z7129 u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u84 Z904 84),(R Z4951 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1898,(R (R Z5640 u56 56) u120 120),Z1898,Z1898⟩,⟨(R Z2821 u120 120),Z6664,(R Z2821 u120 120),(R Z2821 u120 120)⟩,⟨(R Z4020 u76 76),Z7260,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4201,Z7342,(R u1 Z15 1)⟩,⟨(R u84 Z1002 84),Z5017,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5677 u56 56) u120 120),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2950 121),Z6728,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z247,Z4478,(R Z7643 u92 92),Z247⟩,⟨(R (R Z1206 u23 23) u56 56),(R (R Z5310 u56 56) u120 120),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R u121 Z2125 121),(R Z5822 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3320,Z6850,Z3320,Z3320⟩⟩,⟨⟨Z453,(R (R Z4724 u56 56) u120 120),Z7785,Z453⟩,⟨Z1410,(R (R (R Z5428 u56 56) u93 93) u120 120),Z1410,Z1410⟩,⟨Z2396,Z6078,Z2396,Z2396⟩,⟨Z3547,Z7001,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4846 u56 56) u76 76) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,(R Z5534 u93 93),Z1740,Z1740⟩,⟨Z2620,Z6432,Z2620,Z2620⟩,⟨Z3782,Z7164,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4276,Z7396,(R u65 Z32 65)⟩,⟨(R Z1047 u23 23),(R Z5056 u127 127),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z1976,(R Z5704 u127 127),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6755,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z298,(R (R Z4543 u56 56) u120 120),Z7685,Z298⟩,⟨(R u121 Z1265 121),(R Z5336 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2180,(R (R Z5847 u56 56) u120 120),Z2180,Z2180⟩,⟨Z3382,Z6871,Z3382,Z3382⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4750 u76 76) u127 127),Z7840,(R Z490 u76 76)⟩,⟨(R u126 Z1545 126),(R Z5453 u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6148,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3585,Z7045,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4875 u76 76) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1761,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1761,Z1761⟩,⟨Z2700,(R (R Z6508 u35 35) u99 99),Z2700,Z2700⟩,⟨Z3839,Z7206,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4340,(R (R Z7539 u35 35) u99 99),(R u65 Z65 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5224 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2041,(R (R (R Z5751 u56 56) u120 120) u127 127),Z2041,Z2041⟩,⟨(R u121 Z3059 121),Z6795,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4610 u56 56) u120 120),(R Z7735 u92 92),(R u7 Z335 7)⟩,⟨(R Z1337 u92 92),Z5382,(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u108 Z2274 108),(R Z5868 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3437,Z6908,Z3437,Z3437⟩⟩,⟨⟨Z560,(R (R Z4799 u76 76) u93 93),Z560,Z560⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5481,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2521 57),Z6224,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3658,Z7101,Z3658,Z3658⟩⟩,⟨⟨Z884,(R (R Z4903 u76 76) u127 127),Z884,Z884⟩,⟨(R u108 Z1862 108),(R (R Z5614 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2758,Z6578,Z2758,Z2758⟩,⟨(R Z3988 u76 76),Z7245,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨Z156,(R Z4404 u93 93),(R Z7594 u92 92),Z156⟩,⟨Z1128,(R Z5267 u127 127),Z1128,Z1128⟩,⟨(R Z2081 u120 120),(R (R Z5799 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3208 126),Z6823,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z387,(R (R Z4682 u56 56) u120 120),(R Z7754 u92 92),Z387⟩,⟨Z1385,(R (R Z5412 u56 56) u120 120),Z1385,Z1385⟩,⟨Z2336,Z6006,Z2336,Z2336⟩,⟨Z3498,(R Z6972 u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4824 u76 76) u93 93),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R Z1680 u35 35),(R Z5508 u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6352,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3715,(R Z7134 u92 92),Z3715,Z3715⟩⟩,⟨⟨Z909,Z4960,Z909,Z909⟩,⟨Z1903,(R Z5646 u127 127),Z1903,Z1903⟩,⟨Z2863,Z6672,Z2863,Z2863⟩,⟨(R Z4036 u76 76),(R (R Z7265 u35 35) u99 99),(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4224,(R (R (R Z7355 u35 35) u92 92) u99 99),(R u65 Z19 65)⟩,⟨(R u84 Z1009 84),(R (R Z5026 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1957,(R (R Z5684 u56 56) u120 120),Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z6738 u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4488,(R Z7650 u92 92),Z270⟩,⟨Z1210,Z5314,Z1210,Z1210⟩,⟨Z2136,(R Z5827 u127 127),Z2136,Z2136⟩,⟨Z3337,Z6855,Z3337,Z3337⟩⟩,⟨⟨Z461,(R (R (R Z4728 u56 56) u120 120) u127 127),(R (R Z7800 u35 35) u99 99),Z461⟩,⟨(R Z1419 u20 20),Z5432,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2407,Z6100,Z2407,Z2407⟩,⟨Z3564,(R (R Z7016 u35 35) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z723 7),(R Z4855 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1746,Z1746⟩,⟨Z2661,Z6452,Z2661,Z2661⟩,⟨Z3795,(R Z7178 u92 92),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4294,(R Z7502 u92 92),(R u1 Z36 1)⟩,⟨(R Z1070 u93 93),Z5200,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z5715,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z6759,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z4560,(R Z7694 u92 92),(R (R u7 Z317 7) u23 23)⟩,⟨(R u121 Z1277 121),Z5346,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2212 u44 44),(R (R Z5854 u56 56) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3388,Z6882,Z3388,Z3388⟩⟩,⟨⟨Z503,(R Z4780 u76 76),Z503,Z503⟩,⟨Z1554,Z5459,Z1554,Z1554⟩,⟨(R u108 Z2485 108),Z6168,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3593,Z7052,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4880 u56 56) u76 76) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1818,Z1818⟩,⟨(R u84 Z2708 84),Z6532,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3858,Z7221,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4358 u56 56) u120 120),Z7552,(R u65 Z69 65)⟩,⟨Z1108,(R (R (R Z5232 u56 56) u93 93) u120 120),Z1108,Z1108⟩,⟨(R Z2055 u56 56),(R (R Z5765 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u64 Z3076 64),Z6801,(R u64 Z3076 64),(R u64 Z3076 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4620 u127 127),(R Z7740 u92 92),(R u7 Z341 7)⟩,⟨Z1341,Z5390,Z1341,Z1341⟩,⟨(R u108 Z2282 108),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3445,Z6914,Z3445,Z3445⟩⟩,⟨⟨Z602,(R Z4803 u76 76),Z602,Z602⟩,⟨Z1606,(R Z5487 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2541 121),Z6248,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z7112,Z3670,Z3670⟩⟩,⟨⟨(R u84 Z891 84),Z4937,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1871,(R Z5624 u127 127),Z1871,Z1871⟩,⟨Z2770,(R (R Z6604 u35 35) u99 99),Z2770,Z2770⟩,⟨(R Z4000 u76 76),(R Z7251 u92 92),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4416 u93 93),Z7602,(R Z165 u20 20)⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5806 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3220 64),Z6833,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4696,(R Z7761 u92 92),(R u65 Z415 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5416 u56 56) u120 120) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2346,Z6024,Z2346,Z2346⟩,⟨Z3505,Z6977,Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4832 u76 76),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5512 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2590,Z6368,Z2590,Z2590⟩,⟨Z3733,Z7139,Z3733,Z3733⟩⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z4969 u93 93),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1911,(R (R Z5650 u56 56) u120 120),Z1911,Z1911⟩,⟨(R Z2874 u120 120),Z6712,(R Z2874 u120 120),(R Z2874 u120 120)⟩,⟨(R (R Z4048 u76 76) u127 127),(R (R Z7273 u35 35) u99 99),(R (R Z4048 u76 76) u127 127),(R (R Z4048 u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4244 u56 56) u120 120),(R (R Z7363 u35 35) u99 99),(R u65 Z23 65)⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z5039 u56 56) u120 120),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z1965,Z5693,Z1965,Z1965⟩,⟨(R u121 Z2959 121),Z6742,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z289,(R (R Z4503 u56 56) u120 120),Z7654,Z289⟩,⟨(R u84 Z1225 84),Z5319,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5834 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,Z6860,Z3353,Z3353⟩⟩,⟨⟨Z476,(R Z4736 u76 76),(R (R Z7818 u35 35) u99 99),Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z5437,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2417,Z6120,Z2417,Z2417⟩,⟨Z3570,Z7022,Z3570,Z3570⟩⟩,⟨⟨(R u80 Z800 80),(R Z4864 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1753,(R Z5557 u93 93),Z1753,Z1753⟩,⟨(R Z2665 u99 99),(R (R Z6468 u35 35) u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3806,Z7182,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4308,(R (R (R Z7524 u35 35) u92 92) u99 99),(R u1 Z40 1)⟩,⟨(R Z1075 u93 93),Z5206,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2007 71),(R Z5731 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3030 57),Z6767,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4579 u56 56) u120 120),Z7707,(R u71 Z322 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5370 u56 56) u120 120),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R u108 Z2222 108),(R Z5859 u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3415,Z6890,Z3415,Z3415⟩⟩,⟨⟨Z535,(R Z4787 u76 76),Z535,Z535⟩,⟨Z1566,Z5465,Z1566,Z1566⟩,⟨(R u108 (R u80 Z2493 80) 108),Z6188,(R u108 (R u80 Z2493 80) 108),(R u108 (R u80 Z2493 80) 108)⟩,⟨Z3609,Z7067,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4888 u76 76) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1837,(R (R Z5583 u93 93) u127 127),Z1837,Z1837⟩,⟨Z2735,(R (R (R Z6544 u35 35) u92 92) u99 99),Z2735,Z2735⟩,⟨Z3866,Z7226,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z88,(R Z4368 u127 127),(R Z7568 u92 92),Z88⟩,⟨Z1118,(R (R Z5244 u56 56) u120 120),Z1118,Z1118⟩,⟨Z2061,(R (R Z5780 u56 56) u120 120),Z2061,Z2061⟩,⟨(R (R Z3119 u92 92) u128 128),(R (R Z6811 u35 35) u99 99),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4644,(R Z7745 u92 92),(R u71 Z363 71)⟩,⟨Z1351,Z5399,Z1351,Z1351⟩,⟨(R u108 (R Z2292 u76 76) 108),Z5968,(R u108 (R Z2292 u76 76) 108),(R u108 (R Z2292 u76 76) 108)⟩,⟨Z3451,(R (R Z6925 u35 35) u99 99),Z3451,Z3451⟩⟩,⟨⟨Z615,(R Z4809 u76 76),Z615,Z615⟩,⟨(R u64 Z1624 64),Z5499,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u121 Z2548 121),Z6264,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,Z7122,Z3690,Z3690⟩⟩,⟨⟨Z899,Z4944,Z899,Z899⟩,⟨Z1888,(R (R Z5635 u56 56) u120 120),Z1888,Z1888⟩,⟨(R u126 Z2807 126),(R (R Z6648 u35 35) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4010 u76 76),(R Z7256 u92 92),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4456,(R (R Z7613 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z5290,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),(R (R Z5811 u56 56) u120 120),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R Z6840 u92 92),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4706 u127 127),(R (R Z7769 u35 35) u99 99),(R u65 Z424 65)⟩,⟨Z1395,(R Z5420 u93 93),Z1395,Z1395⟩,⟨(R u126 Z2382 126),Z6040,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3521,(R Z6992 u92 92),Z3521,Z3521⟩⟩,⟨⟨Z683,(R (R Z4837 u76 76) u127 127),Z683,Z683⟩,⟨Z1715,(R Z5517 u93 93),Z1715,Z1715⟩,⟨Z2602,Z6392,Z2602,Z2602⟩,⟨Z3739,Z7147,Z3739,Z3739⟩⟩,⟨⟨(R u84 Z947 84),(R Z4990 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1921,Z5654,Z1921,Z1921⟩,⟨(R u57 Z2939 57),Z6718,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4076,Z7278,Z4076,Z4076⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4108,Z7326,(R u1 Z6 1)⟩,⟨(R u84 Z997 84),Z5010,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1928,Z5672,Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R (R Z6724 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R Z7633 u92 92),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1203 u20 20) u23 23),(R (R Z5304 u56 56) u120 120),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R u121 Z2119 121),Z5817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,(R Z6846 u92 92),Z3317,Z3317⟩⟩,⟨⟨Z436,(R Z4720 u127 127),(R (R Z7780 u35 35) u99 99),Z436⟩,⟨Z1404,(R Z5425 u93 93),Z1404,Z1404⟩,⟨(R u126 Z2391 126),(R Z6064 u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3534,(R Z6998 u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u80 Z693 80),(R Z4842 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1729,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1729,Z1729⟩,⟨Z2611,Z6416,Z2611,Z2611⟩,⟨Z3776,(R (R Z7156 u35 35) u99 99),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4266,(R (R Z7380 u35 35) u99 99),(R u65 Z29 65)⟩,⟨Z1032,(R Z5053 u127 127),Z1032,Z1032⟩,⟨Z1973,(R (R Z5699 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u121 Z2964 121),Z6748,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z295,Z4524,(R (R Z7672 u35 35) u99 99),Z295⟩,⟨(R u57 Z1248 57),(R Z5327 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2173 108),Z5841,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3375,(R (R Z6867 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨(R Z487 u76 76),(R Z4747 u76 76),(R (R Z7830 u35 35) u99 99),(R Z487 u76 76)⟩,⟨(R u126 Z1541 126),(R Z5442 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2449 u79 79),Z6136,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3581,Z7041,Z3581,Z3581⟩⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z4869 u76 76),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1758,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1758,Z1758⟩,⟨Z2680,Z6492,Z2680,Z2680⟩,⟨Z3833,Z7203,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4322,(R (R Z7532 u35 35) u99 99),(R u65 Z62 65)⟩,⟨Z1088,(R (R Z5219 u56 56) u120 120),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5746 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3047 121),Z6773,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4594,Z7731,(R u71 Z332 71)⟩,⟨Z1322,(R (R Z5379 u56 56) u120 120),Z1322,Z1322⟩,⟨(R u108 Z2270 108),(R Z5865 u127 127),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3427,Z6905,Z3427,Z3427⟩⟩,⟨⟨Z548,(R (R (R Z4796 u56 56) u76 76) u120 120),Z548,Z548⟩,⟨(R Z1579 u23 23),(R (R Z5478 u56 56) u120 120),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R u57 Z2512 57),Z6210,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3627,Z7089,Z3627,Z3627⟩⟩,⟨⟨Z864,(R Z4899 u76 76),Z864,Z864⟩,⟨(R u108 Z1859 108),(R Z5597 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2748,(R Z6564 u92 92),Z2748,Z2748⟩,⟨(R Z3976 u76 76),Z7235,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4392 u93 93),Z7582,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z5258,Z1125,Z1125⟩,⟨Z2078,(R (R Z5793 u56 56) u120 120),Z2078,Z2078⟩,⟨(R u126 Z3199 126),(R Z6819 u92 92),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4664 u56 56) u120 120),(R (R (R Z7751 u35 35) u92 92) u99 99),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1378,(R Z5407 u127 127),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5992 u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3493,Z6963,Z3493,Z3493⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R Z4816 u76 76) u93 93),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z5505 u127 127),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨Z2563,Z6284,Z2563,Z2563⟩,⟨Z3710,(R (R (R Z7130 u35 35) u92 92) u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z905 84),(R Z4952 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1899,(R Z5642 u127 127),Z1899,Z1899⟩,⟨Z2836,Z6666,Z2836,Z2836⟩,⟨(R Z4022 u76 76),Z7262,(R Z4022 u76 76),(R Z4022 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4208,Z7347,(R u1 Z16 1)⟩,⟨(R u84 Z1003 84),(R (R Z5018 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1953,(R Z5679 u127 127),Z1953,Z1953⟩,⟨(R u121 Z2951 121),Z6732,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z267,Z4480,(R (R (R Z7645 u35 35) u92 92) u99 99),Z267⟩,⟨(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z5311 u56 56) u120 120) u127 127),(R (R (R Z1207 u20 20) u23 23) u56 56),(R (R (R Z1207 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2126 121),Z5823,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,Z6851,Z3322,Z3322⟩⟩,⟨⟨Z456,(R (R (R Z4725 u56 56) u120 120) u127 127),Z7786,Z456⟩,⟨Z1413,(R Z5429 u93 93),Z1413,Z1413⟩,⟨Z2401,Z6080,Z2401,Z2401⟩,⟨Z3550,Z7003,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4848 u76 76) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,(R (R (R Z5539 u56 56) u93 93) u120 120),Z1741,Z1741⟩,⟨(R Z2634 u35 35),Z6440,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3783,Z7170,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4278,(R Z7491 u92 92),(R u65 Z33 65)⟩,⟨(R Z1049 u23 23),Z5193,(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z1977,(R (R Z5705 u56 56) u120 120),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6756,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4544 u56 56) u120 120),(R Z7688 u92 92),(R u7 Z302 7)⟩,⟨(R u121 Z1270 121),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2187,(R (R Z5850 u56 56) u120 120),Z2187,Z2187⟩,⟨Z3384,Z6873,Z3384,Z3384⟩⟩,⟨⟨(R Z492 u76 76),(R Z4768 u76 76),Z7846,(R Z492 u76 76)⟩,⟨(R u126 Z1546 126),Z5454,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6150,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3586,(R (R Z7046 u35 35) u99 99),Z3586,Z3586⟩⟩,⟨⟨(R u1 Z817 1),(R Z4876 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1762,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1762,Z1762⟩,⟨(R u84 Z2701 84),Z6512,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3840,Z7209,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4346,Z7541,(R u65 Z66 65)⟩,⟨Z1103,(R Z5227 u93 93),Z1103,Z1103⟩,⟨Z2052,(R Z5752 u127 127),Z2052,Z2052⟩,⟨(R u121 Z3060 121),Z6798,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4612 u56 56) u120 120),(R Z7736 u92 92),(R u7 Z337 7)⟩,⟨(R Z1338 u92 92),Z5383,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u108 Z2276 108),(R (R Z5869 u56 56) u120 120),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3439,Z6909,Z3439,Z3439⟩⟩,⟨⟨(R (R Z569 u16 16) u44 44),(R Z4800 u76 76),(R (R Z569 u16 16) u44 44),(R (R Z569 u16 16) u44 44)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5483,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u57 Z2524 57),Z6232,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3663,Z7107,Z3663,Z3663⟩⟩,⟨⟨(R Z885 u20 20),Z4921,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1863,(R Z5616 u127 127),Z1863,Z1863⟩,⟨Z2766,Z6580,Z2766,Z2766⟩,⟨(R Z3990 u76 76),(R Z7248 u92 92),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨Z159,(R Z4408 u93 93),(R Z7595 u92 92),Z159⟩,⟨(R u71 Z1158 71),(R (R Z5274 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u120 120),Z5800,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3209 126),Z6824,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4683 u56 56) u120 120),(R Z7756 u92 92),(R u1 Z389 1)⟩,⟨Z1386,Z5413,Z1386,Z1386⟩,⟨Z2342,Z6008,Z2342,Z2342⟩,⟨Z3500,Z6973,Z3500,Z3500⟩⟩,⟨⟨Z652,(R (R (R Z4825 u76 76) u93 93) u127 127),Z652,Z652⟩,⟨(R u65 Z1692 65),(R Z5509 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6356,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,(R Z7135 u92 92),Z3716,Z3716⟩⟩,⟨⟨Z910,(R (R Z4963 u56 56) u120 120),Z910,Z910⟩,⟨Z1905,(R (R Z5647 u56 56) u120 120),Z1905,Z1905⟩,⟨Z2864,Z6680,Z2864,Z2864⟩,⟨(R (R (R Z4038 u56 56) u76 76) u120 120),Z7266,(R (R (R Z4038 u56 56) u76 76) u120 120),(R (R (R Z4038 u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4236,(R Z7356 u92 92),(R u65 Z20 65)⟩,⟨(R u84 Z1012 84),Z5027,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1960,(R Z5686 u127 127),Z1960,Z1960⟩,⟨(R u121 Z2956 121),Z6739,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,Z4490,(R Z7651 u92 92),Z271⟩,⟨(R u84 Z1213 84),Z5315,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5828,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3339,(R (R Z6856 u35 35) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z462,(R Z4730 u127 127),(R (R Z7801 u35 35) u99 99),Z462⟩,⟨(R Z1420 u20 20),Z5433,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2412,Z6104,Z2412,Z2412⟩,⟨Z3566,(R (R Z7017 u35 35) u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4856 u56 56) u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R Z5549 u93 93),Z1749,Z1749⟩,⟨(R Z2662 u99 99),(R Z6456 u92 92),(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3801,Z7179,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4302 u56 56) u120 120),Z7503,(R u1 Z37 1)⟩,⟨Z1072,Z5203,Z1072,Z1072⟩,⟨(R u7 Z1992 7),Z5723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z6761,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4564,(R Z7695 u92 92),(R u71 Z318 71)⟩,⟨(R Z1282 u93 93),Z5348,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2213 u35 35) u44 44),Z5855,(R (R Z2213 u35 35) u44 44),(R (R Z2213 u35 35) u44 44)⟩,⟨Z3390,Z6884,Z3390,Z3390⟩⟩,⟨⟨Z514,(R (R (R Z4781 u56 56) u76 76) u120 120),Z514,Z514⟩,⟨Z1556,Z5460,Z1556,Z1556⟩,⟨(R u108 (R u80 Z2487 80) 108),Z6172,(R u108 (R u80 Z2487 80) 108),(R u108 (R u80 Z2487 80) 108)⟩,⟨Z3594,(R Z7058 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R Z4881 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,(R (R Z5580 u93 93) u127 127),Z1830,Z1830⟩,⟨(R u84 Z2712 84),(R Z6536 u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3859,Z7222,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4360 u56 56) u120 120),Z7554,(R u65 Z70 65)⟩,⟨Z1114,(R (R Z5234 u93 93) u127 127),Z1114,Z1114⟩,⟨(R Z2056 u56 56),(R (R Z5771 u56 56) u120 120),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u64 Z3089 64),Z6803,(R u64 Z3089 64),(R u64 Z3089 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4624,(R (R (R Z7741 u35 35) u92 92) u99 99),(R u7 Z344 7)⟩,⟨Z1346,Z5393,Z1346,Z1346⟩,⟨(R u108 Z2285 108),Z5956,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3446,Z6919,Z3446,Z3446⟩⟩,⟨⟨Z606,(R Z4805 u76 76),Z606,Z606⟩,⟨Z1611,(R (R Z5491 u56 56) u120 120),Z1611,Z1611⟩,⟨(R u121 Z2542 121),Z6252,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,Z7115,Z3675,Z3675⟩⟩,⟨⟨(R u84 Z892 84),(R Z4938 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1876,Z5625,Z1876,Z1876⟩,⟨Z2771,(R (R Z6632 u35 35) u99 99),Z2771,Z2771⟩,⟨(R Z4002 u76 76),(R Z7252 u92 92),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4420 u93 93) u127 127),(R (R Z7605 u35 35) u99 99),(R u84 Z183 84)⟩,⟨(R u71 Z1167 71),(R Z5284 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),(R (R Z5808 u56 56) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u64 Z3221 64),Z6834,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4699 u56 56) u120 120),(R Z7762 u92 92),(R u65 Z418 65)⟩,⟨(R Z1391 u92 92),(R Z5417 u127 127),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2347,Z6028,Z2347,Z2347⟩,⟨Z3506,(R Z6982 u92 92),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4833 u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),(R Z5513 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,(R (R Z6376 u35 35) u99 99),Z2596,Z2596⟩,⟨Z3735,Z7143,Z3735,Z3735⟩⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R (R (R Z4976 u56 56) u93 93) u120 120),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1914,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1914,Z1914⟩,⟨(R (R Z2875 u120 120) u127 127),Z6714,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,⟨Z4056,(R (R Z7275 u35 35) u99 99),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4248,Z7364,(R u65 Z25 65)⟩,⟨(R (R u84 Z1020 84) u92 92),(R (R Z5044 u56 56) u120 120),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1966,(R (R Z5695 u56 56) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2960 121),Z6743,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z290,(R (R Z4504 u56 56) u120 120),Z7659,Z290⟩,⟨(R Z1232 u120 120),Z5321,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z5835 u56 56) u120 120),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,Z6862,Z3355,Z3355⟩⟩,⟨⟨Z483,(R (R Z4737 u76 76) u93 93),(R (R Z7821 u35 35) u99 99),Z483⟩,⟨(R (R Z1470 u30 30) u61 61),Z5438,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2428,Z6124,Z2428,Z2428⟩,⟨Z3572,Z7024,Z3572,Z3572⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4865 u56 56) u76 76) u120 120),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1754,(R (R Z5558 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2666,Z6472,Z2666,Z2666⟩,⟨Z3808,Z7183,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4312 u127 127),(R Z7525 u92 92),(R u1 Z41 1)⟩,⟨Z1076,(R Z5207 u127 127),Z1076,Z1076⟩,⟨(R u71 Z2012 71),(R (R Z5735 u56 56) u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),(R Z6769 u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4580 u56 56) u120 120),(R (R Z7712 u35 35) u99 99),(R u71 Z325 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5371,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u108 Z2225 108),(R (R Z5860 u56 56) u120 120),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3418,(R (R Z6894 u35 35) u99 99),Z3418,Z3418⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4791 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1569,(R (R Z5470 u56 56) u120 120),Z1569,Z1569⟩,⟨(R u80 Z2495 80),Z6192,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3610,Z7083,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4891 u56 56) u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u35 35) u44 44),(R (R (R Z5584 u56 56) u93 93) u120 120),(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6546 u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3868,Z7227,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4369 u93 93),Z7569,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,(R Z5246 u127 127),Z1119,Z1119⟩,⟨Z2067,(R (R Z5783 u56 56) u120 120),Z2067,Z2067⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6812,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4648 u127 127),(R Z7746 u92 92),(R u71 Z364 71)⟩,⟨Z1358,(R (R Z5400 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u108 (R Z2293 u76 76) 108),Z5976,(R u108 (R Z2293 u76 76) 108),(R u108 (R Z2293 u76 76) 108)⟩,⟨Z3454,Z6926,Z3454,Z3454⟩⟩,⟨⟨Z620,(R (R (R Z4810 u56 56) u76 76) u120 120),Z620,Z620⟩,⟨Z1634,(R (R Z5500 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u121 Z2550 121),(R (R Z6268 u35 35) u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3691,Z7125,Z3691,Z3691⟩⟩,⟨⟨(R u84 Z901 84),Z4946,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1893,Z5636,Z1893,Z1893⟩,⟨(R u126 Z2815 126),(R (R Z6652 u35 35) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4012 u76 76),Z7257,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4458 u56 56) u120 120),(R (R Z7615 u35 35) u99 99),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5291 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z5813 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 (R u62 Z3268 62) 64),(R (R (R Z6841 u35 35) u92 92) u99 99),(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4711 u56 56) u120 120),Z7770,(R u65 Z427 65)⟩,⟨Z1397,(R Z5421 u93 93),Z1397,Z1397⟩,⟨(R u126 Z2384 126),Z6048,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3522,(R Z6993 u92 92),Z3522,Z3522⟩⟩,⟨⟨(R u80 Z689 80),(R Z4838 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1717,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1717,Z1717⟩,⟨Z2605,Z6400,Z2605,Z2605⟩,⟨Z3756,Z7149,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z948 84),Z4991,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1922,Z5655,Z1922,Z1922⟩,⟨(R u57 Z2940 57),Z6719,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4084,Z7284,Z4084,Z4084⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,Z7329,(R u1 Z7 1)⟩,⟨(R u84 Z999 84),Z5013,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z5673,Z1931,Z1931⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6725,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4474,Z7634,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R Z5307 u56 56) u120 120),(R (R (R Z1204 u20 20) u23 23) u56 56),(R (R (R Z1204 u20 20) u23 23) u56 56)⟩,⟨(R u121 Z2121 121),(R (R Z5820 u56 56) u120 120),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3318,Z6848,Z3318,Z3318⟩⟩,⟨⟨Z440,(R (R Z4722 u56 56) u120 120),Z7782,Z440⟩,⟨Z1406,(R Z5426 u93 93),Z1406,Z1406⟩,⟨(R u126 Z2393 126),Z6068,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3545,(R Z6999 u92 92),Z3545,Z3545⟩⟩,⟨⟨Z695,(R Z4843 u76 76),Z695,Z695⟩,⟨Z1737,(R (R Z5531 u93 93) u127 127),Z1737,Z1737⟩,⟨Z2612,(R (R Z6424 u35 35) u99 99),Z2612,Z2612⟩,⟨Z3778,Z7158,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4268,Z7383,(R u65 Z30 65)⟩,⟨(R Z1044 u23 23),(R (R Z5054 u56 56) u120 120),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1974,(R Z5701 u127 127),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6752,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z296,Z4528,Z7673,Z296⟩,⟨(R u57 Z1253 57),(R Z5330 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2175 108),(R Z5842 u127 127),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3376,(R (R Z6868 u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4748 u56 56) u76 76) u120 120),(R (R Z7831 u35 35) u99 99),(R Z488 u76 76)⟩,⟨(R u126 Z1542 126),Z5443,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z6144 u35 35) u99 99),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3582,(R Z7043 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R u80 (R (R Z809 u76 76) u79 79) 80),(R (R (R Z4873 u56 56) u76 76) u120 120),(R u80 (R (R Z809 u76 76) u79 79) 80),(R u80 (R (R Z809 u76 76) u79 79) 80)⟩,⟨Z1759,(R Z5564 u93 93),Z1759,Z1759⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z6496 u92 92),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3835,Z7204,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4324,Z7533,(R u65 Z63 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5221 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z2024 u99 99),(R (R Z5747 u56 56) u120 120),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z3048 121),Z6774,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4596,(R Z7733 u92 92),(R (R u71 Z333 71) u79 79)⟩,⟨Z1331,Z5380,Z1331,Z1331⟩,⟨(R u108 Z2271 108),(R (R Z5866 u56 56) u120 120),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3428,Z6906,Z3428,Z3428⟩⟩,⟨⟨Z549,(R Z4797 u76 76),Z549,Z549⟩,⟨Z1584,Z5479,Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z6212,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3641,Z7092,Z3641,Z3641⟩⟩,⟨⟨Z873,(R (R (R Z4901 u56 56) u76 76) u120 120),Z873,Z873⟩,⟨Z1860,Z5598,Z1860,Z1860⟩,⟨Z2751,(R Z6568 u92 92),Z2751,Z2751⟩,⟨(R Z3984 u76 76),Z7237,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4396 u93 93),(R (R (R Z7590 u35 35) u92 92) u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,Z5261,Z1126,Z1126⟩,⟨(R Z2079 u120 120),Z5794,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3206 126),Z6821,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4668,(R (R (R Z7752 u35 35) u92 92) u99 99),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,Z5408,Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),Z5996,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3495,Z6965,Z3495,Z3495⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4818 u76 76) u93 93),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1659,(R (R Z5506 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2576,Z6288,Z2576,Z2576⟩,⟨Z3712,(R Z7131 u92 92),Z3712,Z3712⟩⟩,⟨⟨(R u84 Z906 84),Z4953,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1900,Z5643,Z1900,Z1900⟩,⟨Z2837,Z6668,Z2837,Z2837⟩,⟨(R Z4026 u76 76),Z7263,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4216,(R Z7353 u92 92),(R u1 Z17 1)⟩,⟨(R u84 Z1006 84),Z5019,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1954,Z5680,Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z6736,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z268,Z4484,(R Z7646 u92 92),Z268⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5312 u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2128 121),Z5824,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,Z6853,Z3326,Z3326⟩⟩,⟨⟨Z459,(R (R (R Z4726 u56 56) u120 120) u127 127),Z7796,Z459⟩,⟨(R Z1415 u20 20),(R (R Z5430 u93 93) u127 127),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2402,Z6084,Z2402,Z2402⟩,⟨Z3551,Z7008,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z720 7),(R Z4849 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z5540 u93 93),Z1743,Z1743⟩,⟨Z2646,Z6444,Z2646,Z2646⟩,⟨Z3784,Z7172,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4280,Z7492,(R u65 Z34 65)⟩,⟨Z1056,Z5197,Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R (R Z6757 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z304 7),Z4548,(R (R (R Z7690 u35 35) u92 92) u99 99),(R u7 Z304 7)⟩,⟨(R u121 Z1271 121),Z5342,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2189,Z2189⟩,⟨Z3385,Z6875,Z3385,Z3385⟩⟩,⟨⟨Z493,(R Z4769 u76 76),Z7852,Z493⟩,⟨(R Z1547 u93 93),Z5456,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2454,Z6152,Z2454,Z2454⟩,⟨Z3589,Z7047,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R Z4877 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R (R Z5576 u93 93) u127 127),Z1763,Z1763⟩,⟨(R u84 Z2702 84),Z6516,(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3841,Z7210,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4350,(R (R Z7546 u35 35) u99 99),(R u65 Z67 65)⟩,⟨Z1105,(R Z5230 u93 93),Z1105,Z1105⟩,⟨(R Z2053 u56 56),Z5753,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R Z3069 u127 127),(R (R Z6799 u35 35) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4616,(R Z7738 u92 92),(R u7 Z338 7)⟩,⟨Z1339,(R (R Z5387 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u108 Z2279 108),(R (R (R Z5870 u56 56) u120 120) u127 127),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3441,Z6911,Z3441,Z3441⟩⟩,⟨⟨(R (R Z572 u16 16) u44 44),(R Z4801 u76 76),(R (R Z572 u16 16) u44 44),(R (R Z572 u16 16) u44 44)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5484,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u121 Z2535 121),Z6240,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3665,(R Z7108 u92 92),Z3665,Z3665⟩⟩,⟨⟨(R Z887 u20 20),Z4927,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u108 Z1864 108),Z5620,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2767,Z6584,Z2767,Z2767⟩,⟨(R (R Z3996 u76 76) u93 93),(R Z7249 u92 92),(R (R Z3996 u76 76) u93 93),(R (R Z3996 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R Z4411 u56 56) u93 93) u120 120),(R (R Z7598 u35 35) u99 99),(R Z162 u20 20)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R (R u126 Z3210 126) u128 128),Z6828,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4684 u56 56) u120 120),(R Z7757 u92 92),(R u1 Z392 1)⟩,⟨(R Z1388 u92 92),(R Z5414 u127 127),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z6012,Z2344,Z2344⟩,⟨Z3501,Z6974,Z3501,Z3501⟩⟩,⟨⟨Z657,(R Z4826 u76 76),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5510 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6360,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3718,(R Z7136 u92 92),Z3718,Z3718⟩⟩,⟨⟨Z915,(R Z4965 u127 127),Z915,Z915⟩,⟨Z1908,Z5648,Z1908,Z1908⟩,⟨(R (R Z2872 u120 120) u127 127),Z6688,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,⟨(R Z4042 u76 76),Z7267,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4240,(R Z7359 u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z1015 84),Z5029,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1962,(R (R Z5690 u56 56) u120 120),Z1962,Z1962⟩,⟨(R u121 Z2957 121),Z6740,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,Z4500,Z7652,Z287⟩,⟨(R u84 Z1219 84),Z5317,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z5829 u56 56) u120 120),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩,⟨⟨Z472,(R Z4732 u127 127),Z7809,Z472⟩,⟨Z1461,Z5434,Z1461,Z1461⟩,⟨Z2413,Z6108,Z2413,Z2413⟩,⟨Z3568,(R (R Z7019 u35 35) u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z798 80),(R Z4860 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1750,(R (R Z5550 u93 93) u127 127),Z1750,Z1750⟩,⟨(R Z2663 u99 99),Z6460,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3803,Z7180,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4303 u56 56) u120 120),(R Z7512 u92 92),(R u1 Z38 1)⟩,⟨(R Z1073 u93 93),Z5204,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u7 Z1993 7),(R (R Z5729 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6762,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4576,(R Z7696 u92 92),(R u71 Z319 71)⟩,⟨Z1288,(R (R Z5349 u56 56) u120 120),Z1288,Z1288⟩,⟨(R u108 Z2219 108),(R Z5856 u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3412,Z6887,Z3412,Z3412⟩⟩,⟨⟨Z515,(R Z4784 u76 76),Z515,Z515⟩,⟨Z1557,(R (R Z5461 u56 56) u120 120),Z1557,Z1557⟩,⟨(R u80 Z2489 80),Z6180,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3595,Z7060,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4882 u76 76) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,(R (R (R Z5581 u56 56) u93 93) u120 120),Z1831,Z1831⟩,⟨(R Z2713 u120 120),(R Z6540 u92 92),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3861,Z7224,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4362,Z7558,(R u65 Z71 65)⟩,⟨Z1115,Z5239,Z1115,Z1115⟩,⟨Z2057,(R (R Z5776 u56 56) u120 120),Z2057,Z2057⟩,⟨(R (R Z3095 u44 44) u58 58),Z6806,(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u71 Z361 71),Z4636,(R Z7742 u92 92),(R u71 Z361 71)⟩,⟨Z1347,(R (R Z5394 u56 56) u120 120),Z1347,Z1347⟩,⟨(R u108 (R Z2290 u76 76) 108),Z5960,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨Z3447,Z6920,Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z4807 u76 76),Z609,Z609⟩,⟨(R u64 Z1613 64),(R (R Z5496 u56 56) u120 120),(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R u121 Z2544 121),(R Z6256 u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3677,(R Z7118 u92 92),Z3677,Z3677⟩⟩,⟨⟨(R u84 Z894 84),Z4939,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1879,(R (R Z5629 u56 56) u120 120),Z1879,Z1879⟩,⟨(R u126 Z2803 126),(R (R Z6636 u35 35) u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4004 u76 76),(R Z7254 u92 92),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4424,Z7607,(R u84 Z186 84)⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z5809,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,Z6836,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4700 u56 56) u120 120),(R Z7766 u92 92),(R u65 Z421 65)⟩,⟨(R Z1392 u92 92),(R Z5418 u93 93),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2377 126),Z6032,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3517,Z6986,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z679 80),(R Z4834 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1706 u99 99),(R Z5515 u93 93),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2598,Z6378,Z2598,Z2598⟩,⟨Z3737,(R (R Z7145 u35 35) u99 99),Z3737,Z3737⟩⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R (R Z4978 u93 93) u127 127),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨Z1919,(R Z5652 u127 127),Z1919,Z1919⟩,⟨(R (R Z2876 u120 120) u127 127),Z6715,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z4060,(R (R Z7276 u35 35) u99 99),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4252 u127 127),Z7367,(R u65 Z26 65)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5046 u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1969,Z5696,Z1969,Z1969⟩,⟨(R u121 Z2961 121),Z6745,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,Z4506,(R (R Z7660 u35 35) u99 99),Z291⟩,⟨Z1235,Z5323,Z1235,Z1235⟩,⟨(R u108 Z2164 108),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3357,(R (R Z6863 u35 35) u99 99),Z3357,Z3357⟩⟩,⟨⟨Z484,(R Z4738 u76 76),(R (R Z7822 u35 35) u99 99),Z484⟩,⟨(R (R Z1471 u30 30) u61 61),Z5439,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2429,Z6126,Z2429,Z2429⟩,⟨Z3574,Z7028,Z3574,Z3574⟩⟩,⟨⟨(R u80 (R (R Z805 u76 76) u79 79) 80),(R Z4866 u76 76),(R u80 (R (R Z805 u76 76) u79 79) 80),(R u80 (R (R Z805 u76 76) u79 79) 80)⟩,⟨Z1755,(R Z5560 u93 93),Z1755,Z1755⟩,⟨Z2668,Z6476,Z2668,Z2668⟩,⟨Z3809,Z7185,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4316 u93 93),(R Z7528 u92 92),(R u1 Z42 1)⟩,⟨Z1077,(R Z5208 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2013 71),(R (R Z5740 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3033 57),Z6770,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4584,(R (R Z7713 u35 35) u99 99),(R u71 Z326 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5372 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2228,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2228,Z2228⟩,⟨Z3422,Z6895,Z3422,Z3422⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4793 u76 76),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨(R Z1574 u23 23),Z5471,(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨(R u108 (R u80 Z2498 80) 108),(R Z6196 u92 92),(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,⟨Z3611,Z7084,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4893 u76 76) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1844 u44 44),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6548 u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3875,(R Z7228 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4372 u93 93),(R (R Z7571 u35 35) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,⟨Z2071,(R (R Z5786 u56 56) u120 120),Z2071,Z2071⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6813,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4654,(R Z7747 u92 92),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1363,(R Z5402 u127 127),Z1363,Z1363⟩,⟨(R u108 (R Z2294 u76 76) 108),Z5980,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3456,(R Z6949 u92 92),Z3456,Z3456⟩⟩,⟨⟨Z621,(R Z4811 u76 76),Z621,Z621⟩,⟨(R u80 Z1635 80),(R Z5502 u127 127),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2551 121),Z6270,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3696,Z7127,Z3696,Z3696⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z4949 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1894,(R Z5637 u127 127),Z1894,Z1894⟩,⟨(R u126 Z2816 126),Z6654,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4014 u76 76),(R (R Z7258 u35 35) u99 99),(R Z4014 u76 76),(R Z4014 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4460 u56 56) u120 120),Z7618,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z5294,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R (R Z5814 u56 56) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6842 u92 92),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4712 u56 56) u120 120),(R (R Z7776 u35 35) u99 99),(R u65 Z428 65)⟩,⟨Z1398,(R Z5422 u93 93),Z1398,Z1398⟩,⟨(R u126 Z2386 126),Z6052,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3524,(R (R (R Z6994 u35 35) u92 92) u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u80 Z690 80),(R Z4839 u76 76),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1723,(R Z5519 u93 93),Z1723,Z1723⟩,⟨Z2607,Z6404,Z2607,Z2607⟩,⟨Z3759,Z7151,Z3759,Z3759⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4999 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1923,(R (R Z5660 u56 56) u120 120),Z1923,Z1923⟩,⟨(R u57 Z2941 57),Z6720,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4088,Z7290,Z4088,Z4088⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32566 ok32566)
