import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s25314 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131950455947318) (lf 90117) (lf 90117)) (node (lf 88859811120685952419553286) (lf 126456723505254) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1794259) (lf 828752500516749320) (lf 1794259) (lf 1794259)) (lf 8523800631)) (node (node (lf 221195) (lf 1080983766396960858) (lf 221195) (lf 221195)) (node (lf 131954281660560) (lf 119859653853274) (lf 131954281660560) (lf 131954281660560)) (node (lf 14832853205) (lf 6125057704176870785044) (lf 14832853205) (lf 14832853205)) (lf 3293463)) (node (node (lf 10134659219) (lf 116560716070996) (lf 10134659219) (lf 10134659219)) (node (lf 14295801989) (lf 1117024661869101168) (lf 14295801989) (lf 14295801989)) (node (lf 1603338648727339044) (lf 936849888703545382) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3342687)) (node (node (lf 990879889489084556) (lf 131948911968296) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 121509793849485) (lf 1103509461182251016) (lf 121509793849485) (lf 121509793849485)) (lf 16175177901) (lf 10469801995))) (node (node (node (lf 1204359) (lf 136351925198968) (lf 1204359) (lf 1204359)) (node (lf 1342097980609806346) (lf 1117009267364134996) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002017000365523092) (lf 7969885227341442498568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1121531563521802424)) (node (node (lf 95118293049477) (lf 126453166162020) (lf 95118293049477) (lf 95118293049477)) (node (lf 16644571321) (lf 1117009268303659092) (lf 16644571321) (lf 16644571321)) (node (lf 15101321435) (lf 1044936278552674324) (lf 15101321435) (lf 15101321435)) (lf 3244331)) (node (node (lf 117108525670533) (lf 139650862907518) (lf 117108525670533) (lf 117108525670533)) (node (lf 15638077639) (lf 9150621000632472748108) (lf 15638077639) (lf 15638077639)) (node (lf 131407277777095) (lf 972891881070067792) (lf 131407277777095) (lf 131407277777095)) (lf 3457383)) (node (node (lf 12819112095) (lf 981896874993221672) (lf 12819112095) (lf 12819112095)) (node (lf 5302214727) (lf 134702523777060) (lf 5302214727) (lf 5302214727)) (lf 140203907735759) (lf 116557561364520))) (node (node (node (lf 2483200005) (lf 131954281341040) (lf 2483200005) (lf 2483200005)) (node (lf 15906218149) (lf 1117024660526923888) (lf 15906218149) (lf 15906218149)) (node (lf 1108007568218308758) (lf 7969660049559096819724) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 140204243140798)) (node (node (lf 1695889) (lf 112160655638568) (lf 1695889) (lf 1695889)) (node (lf 140200686117039) (lf 1117024661466447984) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 828753601236353050) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195205)) (node (node (lf 5972959255) (lf 1117012564825276506) (lf 5972959255) (lf 5972959255)) (node (lf 972891882010476680) (lf 9150621005030519259220) (lf 972891882010476680) (lf 972891882010476680)) (lf 62129454243941) (lf 3391859)) (node (node (lf 123708011454609) (lf 1035951066443415592) (lf 123708011454609) (lf 123708011454609)) (node (lf 8781650092566125297862) (lf 134705074077790) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192074449) (lf 12483657867))) (node (node (node (lf 188423) (lf 116554944118795) (lf 188423) (lf 188423)) (node (lf 12819226795) (lf 1035944469373550646) (lf 12819226795) (lf 12819226795)) (node (lf 52232909840411) (lf 7969759128750899150860) (lf 52232909840411) (lf 52232909840411)) (lf 3227913)) (node (node (lf 5435957257) (lf 11544002660) (lf 5435957257) (lf 5435957257)) (node (lf 13624729795) (lf 1008926176184107098) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 1044936279357980704) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178833)) (node (node (lf 120409073868947) (lf 12483657768) (lf 120409073868947) (lf 120409073868947)) (node (lf 14698520779) (lf 9150621011627589025888) (lf 14698520779) (lf 14698520779)) (lf 16040960227) (lf 3441023)) (node (node (lf 15235113123) (lf 131952938975286) (lf 15235113123) (lf 15235113123)) (node (lf 14027432081) (lf 5534689829625983565832) (lf 14027432081) (lf 14027432081)) (lf 2007251) (lf 136350985674872)))) (node (node (node (node (lf 286731) (lf 12886425611) (lf 286731) (lf 286731)) (node (lf 126455045701766) (lf 981896880496263244) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 7969732104954111623176) (lf 14698569875) (lf 14698569875)) (lf 2040055)) (node (node (lf 1269899) (lf 1117012563684425818) (lf 1269899) (lf 1269899)) (node (lf 12550824083) (lf 136352328269944) (lf 12550824083) (lf 12550824083)) (node (lf 15101305037) (lf 7674584206371291693076) (lf 15101305037) (lf 15101305037)) (lf 3326235)) (node (node (lf 10403111059) (lf 126456320720998) (lf 10403111059) (lf 10403111059)) (node (lf 12027736546106338197510) (lf 954875277900152908) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61029942616135) (lf 1071957877524906022) (lf 61029942616135) (lf 61029942616135)) (lf 3473761)) (node (node (lf 2214846491) (lf 12483067944) (lf 2214846491) (lf 2214846491)) (node (lf 130305886822541) (lf 134702523580428) (lf 130305886822541) (lf 130305886822541)) (lf 62129856897103) (lf 136349911933048))) (node (node (node (lf 1335435) (lf 112163071557643) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 1117012565899018330) (lf 102815948431523) (lf 102815948431523)) (node (lf 14967054487) (lf 5534689831825006821388) (lf 14967054487) (lf 14967054487)) (lf 1941725)) (node (node (lf 6346382602072256233604) (lf 139646433263627) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 104466155454618) (lf 1117012566838542426) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321423) (lf 7969930269934786052116) (lf 15101321423) (lf 15101321423)) (lf 3391797)) (node (node (lf 954848892909928580) (lf 1080976071224852556) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15637995657) (lf 981901273710936148) (lf 15637995657) (lf 15637995657)) (node (lf 128108608413863) (lf 1071984267011932264) (lf 128108608413863) (lf 128108608413863)) (lf 3244399)) (node (node (lf 14966579355) (lf 1080976068271767592) (lf 14966579355) (lf 14966579355)) (node (lf 7449731143) (lf 1103509463061299236) (lf 7449731143) (lf 7449731143)) (lf 16040911023) (lf 6711214091))) (node (node (node (lf 10000343173) (lf 136352327729163) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 123157785346102) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 7969669056758351577100) (lf 8120901717) (lf 8120901717)) (lf 3187075)) (node (node (lf 1302663) (lf 10469802024) (lf 1302663) (lf 1302663)) (node (lf 864796144299262110) (lf 981896881838440524) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332287299617) (lf 7969876230037792391194) (lf 53332287299617) (lf 53332287299617)) (lf 3211591)) (node (node (lf 5972860937) (lf 1080987066341130336) (lf 5972860937) (lf 5972860937)) (node (lf 1044953874766004360) (lf 9372062998708729348180) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 62129454243881) (lf 3375481)) (node (node (lf 1335331) (lf 131948912345128) (lf 1335331) (lf 1335331)) (node (lf 53331750395921) (lf 1103509465343000646) (lf 53331750395921) (lf 53331750395921)) (lf 16175177937) (lf 116559775956999))) (node (node (node (lf 1237127) (lf 1080980467862077524) (lf 1237127) (lf 1237127)) (node (lf 16040583343) (lf 123152013983798) (lf 16040583343) (lf 16040583343)) (node (lf 1558295504352788506) (lf 7969876222341210996748) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244301)) (node (node (lf 1187981) (lf 139649520730238) (lf 1187981) (lf 1187981)) (node (lf 1613893) (lf 1117012567241195610) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 891813892295540772) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3375445)) (node (node (lf 8043618171440365453450) (lf 119858310889512) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8043708269824413548682) (lf 1080990361923141732) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040878251) (lf 10470088744)) (node (node (lf 6778331173) (lf 112162669690956) (lf 6778331173) (lf 6778331173)) (node (lf 16175079633) (lf 828743704423596040) (lf 16175079633) (lf 16175079633)) (lf 2023603) (lf 12482691083)))) (node (node (node (node (lf 548899) (lf 119859250782298) (lf 548899) (lf 548899)) (node (lf 57727112241189) (lf 1080976072298594380) (lf 57727112241189) (lf 57727112241189)) (node (lf 1531272257522515988) (lf 855785093397463048) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 2039929)) (node (node (lf 9887797105876965343236) (lf 1035951068658057312) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638307581975) (lf 112162669101132) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832738461) (lf 7010510426915794632724) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 14161240211) (lf 112163072213068) (lf 14161240211) (lf 14161240211)) (node (lf 1630403) (lf 8486511192379956658252) (lf 1630403) (lf 1630403)) (node (lf 61029808136231) (lf 7969903258232626429990) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 2080595991) (lf 139650460008488) (lf 2080595991) (lf 2080595991)) (node (lf 8707854109071898132620) (lf 134702523662358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 110621361578709332299202606) (lf 11543830568))) (node (node (node (lf 1597603) (lf 119859653435482) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 1117015864433901664) (lf 12550791339) (lf 12550791339)) (node (lf 14966907031) (lf 6124985642184786214924) (lf 14966907031) (lf 14966907031)) (lf 1720444884563640414)) (node (node (lf 253969) (lf 1117019160754192486) (lf 253969) (lf 253969)) (node (lf 1564735) (lf 1117015865373425760) (lf 1564735) (lf 1564735)) (node (lf 140202833862815) (lf 7969732112650693017622) (lf 140202833862815) (lf 140202833862815)) (lf 3359031)) (node (node (lf 3691241495) (lf 116558702346324) (lf 3691241495) (lf 3691241495)) (node (lf 15638143173) (lf 8486511196778003169364) (lf 15638143173) (lf 15638143173)) (lf 131407143297191) (lf 3342703)) (node (node (lf 1318945) (lf 1035944469373550632) (lf 1318945) (lf 1318945)) (node (lf 14966989007) (lf 134702523826218) (lf 14966989007) (lf 14966989007)) (lf 140203773452463) (lf 126453166161960))) (node (node (node (lf 11074117765) (lf 954875280248963148) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 119859653066806) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 7231844329804901122060) (lf 16711885013) (lf 16711885013)) (lf 3318163)) (node (node (lf 1695903) (lf 139648446742568) (lf 1695903) (lf 1695903)) (node (lf 106115691389089) (lf 1144026468424073292) (lf 106115691389089) (lf 106115691389089)) (node (lf 1585320401054597152) (lf 7969732118148251156512) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342663)) (node (node (lf 10404368998033136959498) (lf 131951865233508) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 99739700883462732043010058) (lf 1144034160576069722) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66527500738601) (lf 3473785)) (node (node (lf 11208532131) (lf 1117019159478976552) (lf 11208532131) (lf 11208532131)) (node (lf 14027448525) (lf 1103512766159634536) (lf 14027448525) (lf 14027448525)) (lf 974931) (lf 119858310889483))) (node (node (node (lf 22541129293829) (lf 1117009265149542484) (lf 22541129293829) (lf 22541129293829)) (node (lf 12953428113) (lf 136347495727158) (lf 12953428113) (lf 12953428113)) (node (lf 122610245001371) (lf 6124994653782087483412) (lf 122610245001371) (lf 122610245001371)) (lf 3162383)) (node (node (lf 14026940553) (lf 116558702215222) (lf 14026940553) (lf 14026940553)) (node (lf 11953868503918561476612) (lf 1117015865776078944) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6778806307) (lf 1071957877390688292) (lf 6778806307) (lf 6778806307)) (lf 3539285)) (node (node (lf 121506840682651) (lf 131952938975272) (lf 121506840682651) (lf 121506840682651)) (node (lf 42336231399437) (lf 1144046255204073572) (lf 42336231399437) (lf 42336231399437)) (lf 130857723248810) (lf 11544002699)) (node (node (lf 94569074278532) (lf 12483657828) (lf 94569074278532) (lf 94569074278532)) (node (lf 8855446076609906966672) (lf 6124994647185017716744) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1108019663920054450) (lf 119855827861558)))) (node (node (node (node (lf 1204357) (lf 126456320548966) (lf 1204357) (lf 1204357)) (node (lf 10920940888539839889416) (lf 1008922876307046484) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 119311307415701) (lf 7969849198544423469064) (lf 119311307415701) (lf 119311307415701)) (lf 206716307046488)) (node (node (lf 112709673787525) (lf 1117015860944044043) (lf 112709673787525) (lf 112709673787525)) (node (lf 16644571321) (lf 1008922877246570580) (lf 16644571321) (lf 16644571321)) (node (lf 69825498701855) (lf 7969741118750436147220) (lf 69825498701855) (lf 69825498701855)) (lf 3408169)) (node (node (lf 5704425491) (lf 12886179940) (lf 5704425491) (lf 5704425491)) (node (lf 14564253893) (lf 1080976068271964236) (lf 14564253893) (lf 14564253893)) (node (lf 131407277777123) (lf 1044942878038360132) (lf 131407277777123) (lf 131407277777123)) (lf 3539301)) (node (node (lf 6375596055) (lf 12885721128) (lf 6375596055) (lf 6375596055)) (node (lf 5436465227) (lf 1103492969715548186) (lf 5436465227) (lf 5436465227)) (lf 16175194319) (lf 12886040616))) (node (node (node (lf 4630585349) (lf 12885721099) (lf 4630585349) (lf 4630585349)) (node (lf 11611234445) (lf 136350985551972) (lf 11611234445) (lf 11611234445)) (node (lf 999917878626533526) (lf 7231790286609372577804) (lf 999917878626533526) (lf 999917878626533526)) (lf 140204310388927)) (node (node (lf 1187979) (lf 1144050653854679160) (lf 1187979) (lf 1187979)) (node (lf 11732696719070564040734) (lf 136351925076068) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612367) (lf 972878684648833046) (lf 140202699612367) (lf 140202699612367)) (lf 3277119)) (node (node (lf 2214780949) (lf 1144030864054665300) (lf 2214780949) (lf 2214780949)) (node (lf 14564335753) (lf 1035944469373681748) (lf 14564335753) (lf 14564335753)) (lf 9076843046387410583718) (lf 3457393)) (node (node (lf 123708011454623) (lf 1008926169741606952) (lf 123708011454623) (lf 123708011454623)) (node (lf 16040714443) (lf 134703463465030) (lf 16040714443) (lf 16040714443)) (lf 1657386792662138960) (lf 136348770959400))) (node (node (node (lf 13221798021) (lf 1117004866834595916) (lf 13221798021) (lf 13221798021)) (node (lf 1433767) (lf 1035940071326974006) (lf 1433767) (lf 1433767)) (node (lf 15101272277) (lf 828752500785184780) (lf 15101272277) (lf 15101272277)) (lf 3514795)) (node (node (lf 1140957193) (lf 112161730035788) (lf 1140957193) (lf 1140957193)) (node (lf 4765294659) (lf 1035944475413495892) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 7969741125347505913888) (lf 123710025113761) (lf 123710025113761)) (lf 3375437)) (node (node (lf 120407060603027) (lf 1117019161895043174) (lf 120407060603027) (lf 120407060603027)) (node (lf 120410416455883) (lf 1035951066443448416) (lf 120410416455883) (lf 120410416455883)) (lf 16175145191) (lf 3416479)) (node (node (lf 11476983971) (lf 112161729380406) (lf 11476983971) (lf 11476983971)) (node (lf 16174948559) (lf 7231754255613330292744) (lf 16174948559) (lf 16174948559)) (lf 679987) (lf 11543543819))) (node (node (node (lf 9731907717) (lf 119853479051275) (lf 9731907717) (lf 9731907717)) (node (lf 105564794618000) (lf 1144040757645852726) (lf 105564794618000) (lf 105564794618000)) (node (lf 999920078253801626) (lf 6051252713483388846100) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293455)) (node (node (lf 1204243) (lf 136349911810102) (lf 1204243) (lf 1204243)) (node (lf 13758931139) (lf 136352327729252) (lf 13758931139) (lf 13758931139)) (node (lf 1859779) (lf 855785095410728998) (lf 1859779) (lf 1859779)) (lf 3473755)) (node (node (lf 121506840682645) (lf 116553870131240) (lf 121506840682645) (lf 121506840682645)) (node (lf 1495237412451287052) (lf 9372063008604333998182) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1974509) (lf 12886179979)) (node (node (lf 56628540153895) (lf 116561118855252) (lf 56628540153895) (lf 56628540153895)) (node (lf 1745107) (lf 828750301493461000) (lf 1745107) (lf 1745107)) (lf 8523817079) (lf 9328951350))))) (node (node (node (node (node (lf 286725) (lf 136348502523958) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 131954281644144) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 7305649318299359805448) (lf 1728707) (lf 1728707)) (lf 7986798647)) (node (node (lf 352267) (lf 1080983766665396314) (lf 352267) (lf 352267)) (node (lf 131954281644176) (lf 123158188736608) (lf 131954281644176) (lf 131954281644176)) (node (lf 14832853197) (lf 7010501419716539875348) (lf 14832853197) (lf 14832853197)) (lf 3162395)) (node (node (lf 10403094675) (lf 119859250954330) (lf 10403094675) (lf 10403094675)) (node (lf 954875284410613892) (lf 1144046259633373296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 972878685722574886) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375457)) (node (node (lf 990878240020267148) (lf 112162668904488) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 114912724033677) (lf 1103463281961631756) (lf 114912724033677) (lf 114912724033677)) (lf 15906480301) (lf 10470121572))) (node (node (node (lf 1335431) (lf 136351925075979) (lf 1335431) (lf 1335431)) (node (lf 1342097980609806346) (lf 1144030865128407124) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 9003002018649834291348) (lf 7674755336560062316552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1121530463204868280)) (node (node (lf 112710479093893) (lf 131948912345099) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911276699) (lf 1144030866067931220) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 7969885233938512265236) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 85771907383428) (lf 1008918477186793548) (lf 85771907383428) (lf 85771907383428)) (node (lf 14027382921) (lf 9371981929517390020684) (lf 14027382921) (lf 14027382921)) (node (lf 131407277777063) (lf 1044949475108126800) (lf 131407277777063) (lf 131407277777063)) (lf 3309929)) (node (node (lf 14966595743) (lf 1008918473160097832) (lf 14966595743) (lf 14966595743)) (node (lf 6375989323) (lf 1103489671851704356) (lf 6375989323) (lf 6375989323)) (lf 140203907735727) (lf 123154362794024))) (node (node (node (lf 4630683653) (lf 131954281152523) (lf 4630683653) (lf 4630683653)) (node (lf 15906218125) (lf 1144050656337707128) (lf 15906218125) (lf 15906218125)) (node (lf 1777753) (lf 8191020978444014092300) (lf 1777753) (lf 1777753)) (lf 140203706269886)) (node (node (lf 1302667) (lf 116558702215208) (lf 1302667) (lf 1302667)) (node (lf 140200686117023) (lf 1144046259230720112) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 7674611231267590848538) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 5972877321) (lf 1144034162589548634) (lf 5972877321) (lf 5972877321)) (node (lf 1044949476048404616) (lf 9371981933915436531796) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 66527500755045) (lf 3424627)) (node (node (lf 864779649745649808) (lf 1080987063388209192) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1712209) (lf 134705745166440) (lf 1712209) (lf 1712209)) (lf 16175194345) (lf 12886310923))) (node (node (node (lf 319495) (lf 116557561495636) (lf 319495) (lf 319495)) (node (lf 16040452267) (lf 1080980466318344246) (lf 16040452267) (lf 16040452267)) (node (lf 1558297154224275530) (lf 972878683977744396) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326217)) (node (node (lf 5436088337) (lf 126455381196902) (lf 5436088337) (lf 5436088337)) (node (lf 14161633475) (lf 119859653148762) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714764448) (lf 7969930276531855818784) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211601)) (node (node (lf 6862900449933387776138) (lf 12886310952) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13893198019) (lf 9371981940512506298464) (lf 13893198019) (lf 13893198019)) (lf 16040960203) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 136350985551926) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 132506252353741) (lf 5903624711100845686792) (lf 132506252353741) (lf 132506252353741)) (lf 2007219) (lf 136350985551883)))) (node (node (node (node (lf 548875) (lf 112162669387852) (lf 548875) (lf 548875)) (node (lf 126455515504774) (lf 1008918478260535372) (lf 126455515504774) (lf 126455515504774)) (node (lf 46734814781461) (lf 828753600028393480) (lf 46734814781461) (lf 46734814781461)) (lf 17114783975)) (node (node (lf 1400971) (lf 1144034161180262490) (lf 1400971) (lf 1400971)) (node (lf 102266595197074) (lf 139650863153278) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101304989) (lf 7969732111551181389844) (lf 15101304989) (lf 15101304989)) (lf 3326241)) (node (node (lf 12013723795) (lf 131953878859888) (lf 12013723795) (lf 12013723795)) (node (lf 1468229558381068294) (lf 8486457149184428113996) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 61029942616103) (lf 8560145025396877279270) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 2214846487) (lf 126456320278568) (lf 2214846487) (lf 2214846487)) (node (lf 8707854109071898132676) (lf 1103509461450686476) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574767) (lf 136349911810059))) (node (node (node (lf 1597579) (lf 116561118552148) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 1144034163663290458) (lf 11611234467) (lf 11611234467)) (node (lf 14564253847) (lf 5682263784414951669772) (lf 14564253847) (lf 14564253847)) (lf 16376496348)) (node (node (lf 7526974222789667537028) (lf 1080990361923141643) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 104466155389082) (lf 123157785378912) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114603743) (lf 8781623037976501747732) (lf 17114603743) (lf 17114603743)) (lf 3473717)) (node (node (lf 116558702747780) (lf 1117004868243882060) (lf 116558702747780) (lf 116558702747780)) (node (lf 14564335813) (lf 8855419056655101018196) (lf 14564335813) (lf 14564335813)) (node (lf 131407143526599) (lf 7969903274725300846660) (lf 131407143526599) (lf 131407143526599)) (lf 3260783)) (node (node (lf 12819095703) (lf 1144026463994478632) (lf 12819095703) (lf 12819095703)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (lf 17114718415) (lf 9328951336))) (node (node (node (lf 11074084997) (lf 139650862735486) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 12483067958) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 6272586616372495335436) (lf 8120967257) (lf 8120967257)) (lf 3195139)) (node (node (lf 1433735) (lf 126454307012648) (lf 1433735) (lf 1433735)) (node (lf 1144019871287591070) (lf 1008918479602712652) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457315920) (lf 828752502127362080) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3227975)) (node (node (lf 5972959241) (lf 1117015863360159840) (lf 5972959241) (lf 5972959241)) (node (lf 1663051) (lf 1035947767908565082) (lf 1663051) (lf 1663051)) (lf 66527500754985) (lf 3408249)) (node (node (lf 2617548835) (lf 136347495727144) (lf 2617548835) (lf 2617548835)) (node (lf 12396644407632502292496) (lf 1103509465611436106) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16175145169) (lf 116559776374868))) (node (node (node (lf 1368199) (lf 1080980468130512980) (lf 1368199) (lf 1368199)) (node (lf 12953444525) (lf 1035951066443415606) (lf 12953444525) (lf 12953444525)) (node (lf 122610379350219) (lf 7969903243938975268876) (lf 122610379350219) (lf 122610379350219)) (lf 3260685)) (node (node (lf 14026940557) (lf 12483526710) (lf 14026940557) (lf 14026940557)) (node (lf 46734412128323) (lf 1144034165005467738) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 936849888569327652) (lf 1859683) (lf 1859683)) (lf 3391829)) (node (node (lf 8043618172539877081226) (lf 123156845821992) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1679437) (lf 1117019159478976612) (lf 1679437) (lf 1679437)) (lf 16040681643) (lf 10470121512)) (node (node (lf 94569074278532) (lf 116560716202068) (lf 94569074278532) (lf 94569074278532)) (node (lf 15101206673) (lf 7010429355525432049672) (lf 15101206673) (lf 15101206673)) (lf 1859795) (lf 12886007862)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157785665632) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1117004869317623884) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531270608053633044) (lf 891813890416492552) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1693419988264484952)) (node (node (lf 9887797105876965343236) (lf 1035951066443415563) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11437512784544503578662) (lf 1080976073238118476) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 7231871355800711905300) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 7748434236364146507923) (lf 116561118724180) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1695943) (lf 8855446073854818779212) (lf 1695943) (lf 1695943)) (node (lf 108203214782563847118798886) (lf 7969930279830390702118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 4228112411) (lf 112163071557672) (lf 4228112411) (lf 4228112411)) (node (lf 8707854107422429315212) (lf 1103475377529241626) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503584176538181550126) (lf 9060139048))) (node (node (node (lf 7158066364012550996100) (lf 119859653066763) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 1144037462198173792) (lf 12550758563) (lf 12550758563)) (node (lf 16577716375) (lf 6272559594774731063308) (lf 16577716375) (lf 16577716375)) (lf 1720444884563640382)) (node (node (lf 647199) (lf 1144040757645852683) (lf 647199) (lf 647199)) (node (lf 69823216672815) (lf 1144037463137697888) (lf 69823216672815) (lf 69823216672815)) (node (lf 14967070927) (lf 828753600967917590) (lf 14967070927) (lf 14967070927)) (lf 3408183)) (node (node (lf 10256632915856606773254) (lf 1035944472997576788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14564237449) (lf 8855446078252865290324) (lf 14564237449) (lf 14564237449)) (lf 9076870068535266394310) (lf 3375473)) (node (node (lf 1297089471455674384) (lf 1080980466318344232) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 16040730831) (lf 1103496269324222506) (lf 16040730831) (lf 16040730831)) (lf 9372026984762097385646) (lf 131950455947304))) (node (node (node (lf 13221601413) (lf 954875276826345483) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 136352327729206) (lf 7449468967) (lf 7449468967)) (node (lf 1843417) (lf 7453205258689818394636) (lf 1843417) (lf 1843417)) (lf 3326211)) (node (node (lf 1695919) (lf 11544002614) (lf 1695919) (lf 1695919)) (node (lf 12953575585) (lf 981901279884951636) (lf 12953575585) (lf 12953575585)) (node (lf 123710025212121) (lf 828753601639006240) (lf 123710025212121) (lf 123710025212121)) (lf 3162443)) (node (node (lf 102815008792731) (lf 136349911810148) (lf 102815008792731) (lf 102815008792731)) (node (lf 12175202411205714526218) (lf 9150621008329054142554) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 66528037642281) (lf 3506553)) (node (node (lf 11476967587) (lf 1144040757645852712) (lf 11476967587) (lf 11476967587)) (node (lf 123709085573325) (lf 5460866824533992112136) (lf 123709085573325) (lf 123709085573325)) (lf 974899) (lf 123156845821963))) (node (node (node (lf 2751537157) (lf 1144030862645379156) (lf 2751537157) (lf 2751537157)) (node (lf 16174817453) (lf 139646433263670) (lf 16174817453) (lf 16174817453)) (node (lf 120410684874907) (lf 828744804740546580) (lf 120410684874907) (lf 120410684874907)) (lf 3211535)) (node (node (lf 1319057) (lf 119857237147702) (lf 1319057) (lf 1319057)) (node (lf 11953940561512599404548) (lf 1144037463540351072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892579) (lf 7969876235535350530084) (lf 1892579) (lf 1892579)) (lf 3359067)) (node (node (lf 86322065875085) (lf 136350985551912) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388872717) (lf 1144050653250650212) (lf 44535388872717) (lf 44535388872717)) (lf 130857723052202) (lf 12483526791)) (node (node (lf 11544076420) (lf 136351925502072) (lf 11544076420) (lf 11544076420)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (lf 2040053) (lf 123154362794038)))) (node (node (node (node (lf 1335429) (lf 126456320278539) (lf 1335429) (lf 1335429)) (node (lf 1333122667058085896) (lf 116559776088148) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 9003002018649834406084) (lf 7453367386077380771848) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775456441)) (node (node (lf 95118293082253) (lf 1144037459715145824) (lf 95118293082253) (lf 95118293082253)) (node (lf 16644571321) (lf 116560715612244) (lf 16644571321) (lf 16644571321)) (node (lf 12913153249393756454942) (lf 8191102047635353419796) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3457321)) (node (node (lf 696341) (lf 126456723374182) (lf 696341) (lf 696341)) (node (lf 15637995717) (lf 1117004865827799116) (lf 15637995717) (lf 15637995717)) (node (lf 128108608643271) (lf 1044943977549987910) (lf 128108608643271) (lf 128108608643271)) (lf 3359079)) (node (node (lf 6375858207) (lf 131954281152552) (lf 6375858207) (lf 6375858207)) (node (lf 5436465223) (lf 1103472079396962336) (lf 5436465223) (lf 5436465223)) (lf 16175194287) (lf 112159246352424))) (node (node (node (lf 1409392645) (lf 12886040676) (lf 1409392645) (lf 1409392645)) (node (lf 15906218155) (lf 139649520484452) (lf 15906218155) (lf 15906218155)) (node (lf 1108007568621060246) (lf 7305577262904345001996) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 140203773386943)) (node (node (lf 1187975) (lf 11544002600) (lf 1187975) (lf 1187975)) (node (lf 106115691405487) (lf 139650460008548) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612319) (lf 1044936278686892054) (lf 140202699612319) (lf 140202699612319)) (lf 3350935)) (node (node (lf 1543675913) (lf 119857237229658) (lf 1543675913) (lf 1543675913)) (node (lf 15638077577) (lf 1080980466318475348) (lf 15638077577) (lf 15638077577)) (lf 9076870068535266164902) (lf 3482023)) (node (node (lf 106113677893777) (lf 119853479051304) (lf 106113677893777) (lf 106113677893777)) (node (lf 14966972615) (lf 134703731900490) (lf 14966972615) (lf 14966972615)) (lf 202317723713640) (lf 139647037456424))) (node (node (node (lf 7231862348606289805445) (lf 981901276059746388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1564847) (lf 1080976068271767606) (lf 1564847) (lf 1564847)) (node (lf 16711885013) (lf 828753600296828940) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 2214731789) (lf 116559776546900) (lf 2214731789) (lf 2214731789)) (node (lf 5033730115) (lf 1080980471687282772) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961569) (lf 7969759139746015428640) (lf 123709890961569) (lf 123709890961569)) (lf 3391821)) (node (node (lf 120409073885339) (lf 1117024659453182064) (lf 120409073885339) (lf 120409073885339)) (node (lf 13893214411) (lf 1117015860944076896) (lf 13893214411) (lf 13893214411)) (lf 16712016103) (lf 3359103)) (node (node (lf 12013854883) (lf 116559775957046) (lf 12013854883) (lf 12013854883)) (node (lf 132506252353743) (lf 7453115184498247565320) (lf 132506252353743) (lf 132506252353743)) (lf 1666396739890462770) (lf 126455381024870))) (node (node (node (lf 79174032212100) (lf 119856096378970) (lf 79174032212100) (lf 79174032212100)) (node (lf 131954281660588) (lf 1144050653250650166) (lf 131954281660588) (lf 131954281660588)) (node (lf 990912328639266970) (lf 6125039689778361270292) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326223)) (node (node (lf 1543675923) (lf 139648446742582) (lf 1543675923) (lf 1543675923)) (node (lf 14295802051) (lf 1080990367291932774) (lf 14295802051) (lf 14295802051)) (node (lf 1859747) (lf 882806693175001126) (lf 1859747) (lf 1859747)) (lf 3490139)) (node (node (lf 121506840682637) (lf 123151745204264) (lf 121506840682637) (lf 121506840682637)) (node (lf 114912724082829) (lf 9372063014101892137072) (lf 114912724082829) (lf 114912724082829)) (lf 1941709) (lf 116558702633044)) (node (node (lf 88858040197222780681601030) (lf 119859653738586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698586323) (lf 7305631303900850290696) (lf 14698586323) (lf 14698586323)) (lf 8121147495) (lf 126452897726518))))) (node (node (node (node (node (lf 548869) (lf 139647037456438) (lf 548869) (lf 548869)) (node (lf 95668720124038) (lf 136352328155256) (lf 95668720124038) (lf 95668720124038)) (node (lf 1728659) (lf 7453223270889304653832) (lf 1728659) (lf 1728659)) (lf 17114800375)) (node (node (lf 614411) (lf 1117012563415990362) (lf 614411) (lf 614411)) (node (lf 450611) (lf 12886425700) (lf 450611) (lf 450611)) (node (lf 14832853149) (lf 7231862348601457147924) (lf 14832853149) (lf 14832853149)) (lf 3195163)) (node (node (lf 12013707411) (lf 123157785837664) (lf 12013707411) (lf 12013707411)) (node (lf 1630279) (lf 1144050657679884408) (lf 1630279) (lf 1630279)) (node (lf 1603338648727093284) (lf 999900283486847014) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3408225)) (node (node (lf 990879889489035404) (lf 116560715481128) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130306155323533) (lf 1103466580496564236) (lf 130306155323533) (lf 130306155323533)) (lf 1957999) (lf 126454307283046))) (node (node (node (lf 1597575) (lf 136351925231736) (lf 1597575) (lf 1597575)) (node (lf 163830319898634) (lf 119858310971482) (lf 163830319898634) (lf 163830319898634)) (node (lf 14564352151) (lf 7969903241739952013320) (lf 14564352151) (lf 14564352151)) (lf 2007277)) (node (node (lf 112711552835717) (lf 131950724382820) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015911211163) (lf 119859250495578) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202833862875) (lf 8191246162823429537812) (lf 140202833862875) (lf 140202833862875)) (lf 3326251)) (node (node (lf 116558702747794) (lf 112160655835212) (lf 116558702747794) (lf 116558702747794)) (node (lf 15638143175) (lf 9150666036628746534988) (lf 15638143175) (lf 15638143175)) (node (lf 135805324288199) (lf 1044953873154637912) (lf 135805324288199) (lf 135805324288199)) (lf 3342697)) (node (node (lf 10671579287) (lf 112156897542184) (lf 10671579287) (lf 10671579287)) (node (lf 7449731147) (lf 1103490771363348516) (lf 7449731147) (lf 7449731147)) (lf 17114718439) (lf 6711214087))) (node (node (node (lf 4630814725) (lf 131954281373808) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 112162668904502) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769429) (lf 8559955859918876213260) (lf 66526963769429) (lf 66526963769429)) (lf 1148553160883421374)) (node (node (lf 1433739) (lf 119857237147688) (lf 1433739) (lf 1433739)) (node (lf 140200551866543) (lf 1144050657277231224) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332690018385) (lf 8191120065332397817882) (lf 53332690018385) (lf 53332690018385)) (lf 3342661)) (node (node (lf 2214764553) (lf 123155772112992) (lf 2214764553) (lf 2214764553)) (node (lf 1044953874094915720) (lf 9150666041026793046100) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 57731273498665) (lf 3506547)) (node (node (lf 1008894837821505680) (lf 1117015860944044072) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 53331750412365) (lf 1103509464806129726) (lf 53331750412365) (lf 53331750412365)) (lf 16175194321) (lf 112161729380359))) (node (node (node (lf 581639) (lf 1035944471588290644) (lf 581639) (lf 581639)) (node (lf 12819226791) (lf 1144030862041055286) (lf 12819226791) (lf 12819226791)) (node (lf 1558297154224275482) (lf 1044936278015803404) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178765)) (node (node (lf 9731940489) (lf 131952939335792) (lf 9731940489) (lf 9731940489)) (node (lf 15235375299) (lf 1035947773948379226) (lf 15235375299) (lf 15235375299)) (node (lf 1013431976714698912) (lf 828753601907441700) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244369)) (node (node (lf 8043492070650799079562) (lf 112161729380392) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14698537163) (lf 9150666047623862812768) (lf 14698537163) (lf 14698537163)) (lf 15906463915) (lf 3506559)) (node (node (lf 1351717) (lf 139649520484406) (lf 1351717) (lf 1351717)) (node (lf 123709085556881) (lf 6051198663690790535176) (lf 123709085556881) (lf 123709085556881)) (lf 2023651) (lf 136350985707640)))) (node (node (node (node (lf 286739) (lf 112162669420620) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 112161729577036) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933972254741) (lf 7674593206973476683784) (lf 48933972254741) (lf 48933972254741)) (lf 2089207)) (node (node (lf 1663115) (lf 123154362826848) (lf 1663115) (lf 1663115)) (node (lf 303125) (lf 954875283671515212) (lf 303125) (lf 303125)) (node (lf 14832804045) (lf 8781388850795878055956) (lf 14832804045) (lf 14832804045)) (lf 3162407)) (node (node (lf 14161207443) (lf 136351925371000) (lf 14161207443) (lf 14161207443)) (node (lf 1468229558850871302) (lf 9150539935839179931724) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 57731273252903) (lf 7969876236634862157862) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 4228128799) (lf 131953878499368) (lf 4228128799) (lf 4228128799)) (node (lf 8117504253868195217548) (lf 134702523645972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826438291535) (lf 136349911965816))) (node (node (node (lf 1335443) (lf 116561118134283) (lf 1335443) (lf 1335443)) (node (lf 12550774955) (lf 123156845854816) (lf 12550774955) (lf 12550774955)) (node (lf 16577667223) (lf 5903624713299868942348) (lf 16577667223) (lf 16577667223)) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 1117019160485757030) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 102816283967642) (lf 1035951072080609376) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321375) (lf 828750302432985110) (lf 15101321375) (lf 15101321375)) (lf 3506485)) (node (node (lf 1237015) (lf 1144026466008154188) (lf 1237015) (lf 1237015)) (node (lf 15638077637) (lf 9150566961834990714964) (lf 15638077637) (lf 15638077637)) (node (lf 135805726941383) (lf 7969930297422576746566) (lf 135805726941383) (lf 135805726941383)) (lf 3285391)) (node (node (lf 14966579351) (lf 1008922871206674472) (lf 14966579351) (lf 14966579351)) (node (lf 14027448523) (lf 1103496269055787046) (lf 14027448523) (lf 14027448523)) (lf 17114718383) (lf 126452897726504))) (node (node (node (lf 13221568645) (lf 139650862661643) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 112163071557686) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 7453178237092054122508) (lf 15101272277) (lf 15101272277)) (lf 3260675)) (node (node (lf 1695879) (lf 131951865233448) (lf 1695879) (lf 1695879)) (node (lf 1144019321196232862) (lf 1035940077366984780) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315872) (lf 7231862355198526914592) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3260743)) (node (node (lf 1269787) (lf 1144037461124431968) (lf 1269787) (lf 1269787)) (node (lf 50033081294923) (lf 1080983764853358682) (lf 50033081294923) (lf 50033081294923)) (lf 66528037642341) (lf 3424633)) (node (node (lf 2885984291) (lf 139646433263656) (lf 2885984291) (lf 2885984291)) (node (lf 12396716465226540220432) (lf 1103509466014089296) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1085498367919587536) (lf 116559775957003))) (node (node (node (lf 1630343) (lf 1117009264881107028) (lf 1630343) (lf 1630343)) (node (lf 16174669997) (lf 1144037459110920246) (lf 16174669997) (lf 16174669997)) (node (lf 122610245066955) (lf 5903633724897170210836) (lf 122610245066955) (lf 122610245066955)) (lf 3293453)) (node (node (lf 10805715081) (lf 12886179894) (lf 10805715081) (lf 10805715081)) (node (lf 55531042086981) (lf 1035951072483262560) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 972878685588357156) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 88521223397525) (lf 11543543848) (lf 88521223397525) (lf 88521223397525)) (node (lf 44535388921925) (lf 1144040757645852772) (lf 44535388921925) (lf 44535388921925)) (lf 15235375275) (lf 11544002695)) (node (node (lf 11544076450) (lf 119859251085402) (lf 11544076450) (lf 11544076450)) (node (lf 16174948497) (lf 7969660047360073564168) (lf 16174948497) (lf 16174948497)) (lf 1859763) (lf 12885344267)))) (node (node (node (node (lf 1106053) (lf 12483354724) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 1144026467081896012) (lf 57727112224777) (lf 57727112224777)) (node (lf 1531272257522401300) (lf 972878683709308936) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 206716307161192)) (node (node (lf 1207006482650996746) (lf 1080987064931844192) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 11437512780695877238806) (lf 1117004870257147980) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 7305658332095684329492) (lf 69825498701915) (lf 69825498701915)) (lf 3309863)) (node (node (lf 1220629) (lf 119859653607514) (lf 1220629) (lf 1220629)) (node (lf 15503843527) (lf 9150593979034708475980) (lf 15503843527) (lf 15503843527)) (node (lf 108203214755541699262988326) (lf 1044936280029069354) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457381)) (node (node (lf 6375596059) (lf 116561118134312) (lf 6375596059) (lf 6375596059)) (node (lf 8707854109071898083468) (lf 134702523695130) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194343) (lf 12483387432))) (node (node (node (lf 872488965) (lf 123158187999243) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 126455380754532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16577519767) (lf 828743704692031500) (lf 16577519767) (lf 16577519767)) (lf 1720444884563509310)) (node (node (lf 647215) (lf 1117024658043895920) (lf 647215) (lf 647215)) (node (lf 69823216672799) (lf 126456320278628) (lf 69823216672799) (lf 69823216672799)) (node (lf 17114587355) (lf 7969741119849947774998) (lf 17114587355) (lf 17114587355)) (lf 3424567)) (node (node (lf 10671546515) (lf 1080980469271363668) (lf 10671546515) (lf 10671546515)) (node (lf 15637979273) (lf 9150593983432754987092) (lf 15637979273) (lf 15637979273)) (lf 9076870068535266394278) (lf 3408241)) (node (node (lf 106113677910173) (lf 1117009263874179112) (lf 106113677910173) (lf 106113677910173)) (node (lf 13893198023) (lf 134702926594110) (lf 13893198023) (lf 13893198023)) (lf 1974385) (lf 131950724382760))) (node (node (node (lf 11074183301) (lf 981896878013235276) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1008918473160097846) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 7674566187574735667212) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 7600842271574581133446) (lf 12483657884) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953526433) (lf 1008922877649223764) (lf 12953526433) (lf 12953526433)) (node (lf 123710025179345) (lf 7231871362397781671968) (lf 123710025179345) (lf 123710025179345)) (lf 3195211)) (node (node (lf 120407194837147) (lf 139648446742628) (lf 120407194837147) (lf 120407194837147)) (node (lf 12175256455500821782538) (lf 9150666044325327929434) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 13282196226605860044900) (lf 3187075)) (node (node (lf 12013838499) (lf 1117024657037197352) (lf 12013838499) (lf 12013838499)) (node (lf 132505178595533) (lf 6051162634893771505672) (lf 132505178595533) (lf 132505178595533)) (lf 811091) (lf 11543543815))) (node (node (node (lf 2751602697) (lf 1008926169741606923) (lf 2751602697) (lf 2751602697)) (node (lf 16174653585) (lf 1080990361923141686) (lf 16174653585) (lf 16174653585)) (node (lf 999920078253867210) (lf 7969669061156398088212) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244303)) (node (node (lf 14027071633) (lf 123155772080182) (lf 14027071633) (lf 14027071633)) (node (lf 11953940565910645915652) (lf 126456722931812) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007363) (lf 7969930278730879074340) (lf 15504007363) (lf 15504007363)) (lf 3391835)) (node (node (lf 121506572230797) (lf 139649520484392) (lf 121506572230797) (lf 121506572230797)) (node (lf 1495239061920104516) (lf 9150666050922397696102) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 129757540335786) (lf 12483526795)) (node (node (lf 30239321546787) (lf 139650460385406) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107603027) (lf 7969669054559328321544) (lf 6107603027) (lf 6107603027)) (lf 2007253) (lf 9060515894)))) (node (node (node (node (lf 1597573) (lf 131953878687856) (lf 1597573) (lf 1597573)) (node (lf 1333122667058069512) (lf 1035944474071318612) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 9003002018649834406036) (lf 7674728314962298044424) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933528)) (node (node (lf 112710479126669) (lf 126452897726564) (lf 112710479126669) (lf 112710479126669)) (node (lf 2031801) (lf 1035944475010842708) (lf 2031801) (lf 2031801)) (node (lf 12913288357932668928030) (lf 909828289731313684) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3522857)) (node (node (lf 5704425477) (lf 131954281513072) (lf 5704425477) (lf 5704425477)) (node (lf 13356277897) (lf 1144026463994675276) (lf 13356277897) (lf 13356277897)) (node (lf 128108608643239) (lf 1071965575314260038) (lf 128108608643239) (lf 128108608643239)) (lf 3408231)) (node (node (lf 10805829787) (lf 136352327729192) (lf 10805829787) (lf 10805829787)) (node (lf 6376005711) (lf 134702523744288) (lf 6376005711) (lf 6376005711)) (lf 140203907735783) (lf 112159514787880))) (node (node (node (lf 2483134469) (lf 126456723202150) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1117019162968784998) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108004269683425430) (lf 7453151215494289850380) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 140204243271902)) (node (node (lf 1302673) (lf 10469425192) (lf 1302673) (lf 1302673)) (node (lf 106115691405471) (lf 1117019163908309094) (lf 106115691405471) (lf 106115691405471)) (node (lf 17114587343) (lf 7969930271034297679894) (lf 17114587343) (lf 17114587343)) (lf 3547567)) (node (node (lf 5972877333) (lf 1035947771532460122) (lf 5972877333) (lf 5972877333)) (node (lf 15638143113) (lf 1117009263874310228) (lf 15638143113) (lf 15638143113)) (lf 9076870067985174806694) (lf 3506545)) (node (node (lf 123705863938193) (lf 1035947767908483112) (lf 123705863938193) (lf 123705863938193)) (node (lf 16040714439) (lf 134704134553680) (lf 16040714439) (lf 16040714439)) (lf 202317723664464) (lf 11543166987))) (node (node (node (lf 1105927) (lf 1008922874092453972) (lf 1105927) (lf 1105927)) (node (lf 1958063) (lf 1008922871206674486) (lf 1958063) (lf 1958063)) (node (lf 16711950553) (lf 7969741114352389636108) (lf 16711950553) (lf 16711950553)) (lf 3178761)) (node (node (lf 5435957261) (lf 119858311430234) (lf 5435957261) (lf 5435957261)) (node (lf 5033746499) (lf 1117009268706312276) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 891813892027105312) (lf 123709890896033) (lf 123709890896033)) (lf 3440973)) (node (node (lf 120407194820755) (lf 1144046257217454192) (lf 120407194820755) (lf 120407194820755)) (node (lf 120410282221763) (lf 1144037459110953056) (lf 120410282221763) (lf 120410282221763)) (lf 16712081641) (lf 3383707)) (node (node (lf 15235080355) (lf 123156845822006) (lf 15235080355) (lf 15235080355)) (node (lf 15101206733) (lf 7674476113383164837896) (lf 15101206733) (lf 15101206733)) (lf 2023669) (lf 126455380754443))) (node (node (node (lf 1138699) (lf 1035947770123173978) (lf 1138699) (lf 1138699)) (node (lf 131953073684624) (lf 112163072458828) (lf 131953073684624) (lf 131953073684624)) (node (lf 999919527894007962) (lf 828750302298767380) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227927)) (node (node (lf 1812111379) (lf 12886425756) (lf 1812111379) (lf 1812111379)) (node (lf 14295867589) (lf 1117019164310962278) (lf 14295867589) (lf 14295867589)) (node (lf 57731139018789) (lf 891813892429758502) (lf 57731139018789) (lf 57731139018789)) (lf 3277151)) (node (node (lf 720662262378037388) (lf 6711328808) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 121509793849541) (lf 1103469878763061256) (lf 121509793849541) (lf 121509793849541)) (lf 1941677) (lf 116558702665812)) (node (node (lf 88859811084653856798556166) (lf 123158188621920) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14295916739) (lf 7453205256490795139080) (lf 14295916739) (lf 14295916739)) (lf 8121147447) (lf 126450682740747))))) (node (node (node (node (node (lf 155659) (lf 139646432886795) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 954875282731991116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569923) (lf 7674584199774221926408) (lf 14698569923) (lf 14698569923)) (lf 16712130791)) (node (node (lf 1155211) (lf 1117012562409111563) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 126456723619942) (lf 12550824099) (lf 12550824099)) (node (lf 15101305045) (lf 7305649324896429572116) (lf 15101305045) (lf 15101305045)) (lf 3277083)) (node (node (lf 14161191059) (lf 12483526756) (lf 14161191059) (lf 14161191059)) (node (lf 1468216364241534982) (lf 8265096220299510841420) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1892455) (lf 1044936279760633894) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 1302559) (lf 123157785346088) (lf 1302559) (lf 1302559)) (node (lf 121509793800333) (lf 1103472078054785036) (lf 121509793800333) (lf 121509793800333)) (lf 69826572574823) (lf 126454307012619))) (node (node (node (lf 1204363) (lf 139650460082302) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 1080983768879988826) (lf 11745468587) (lf 11745468587)) (node (lf 16577716441) (lf 7969930263337716285448) (lf 16577716441) (lf 16577716441)) (lf 2007261)) (node (node (lf 112711552966797) (lf 136348770959460) (lf 112711552966797) (lf 112711552966797)) (node (lf 104466155454634) (lf 1080983769819512922) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025195679) (lf 7674755343157132083220) (lf 123710025195679) (lf 123710025195679)) (lf 3375413)) (node (node (lf 116558232961156) (lf 1035940074951065676) (lf 116558232961156) (lf 116558232961156)) (node (lf 14564253833) (lf 9372062994310682837068) (lf 14564253833) (lf 14564253833)) (node (lf 135805324288167) (lf 1044957171689521246) (lf 135805324288167) (lf 135805324288167)) (lf 3211631)) (node (node (lf 12819095707) (lf 1035940071326973992) (lf 12819095707) (lf 12819095707)) (node (lf 6375989319) (lf 1103496268921569316) (lf 6375989319) (lf 6375989319)) (lf 16040911055) (lf 9060515880))) (node (node (node (lf 9463472261) (lf 136352327852152) (lf 9463472261) (lf 9463472261)) (node (lf 1062944631225090188) (lf 116560715481142) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510288981) (lf 8781316788803793485836) (lf 6510288981) (lf 6510288981)) (lf 3162371)) (node (node (lf 1695883) (lf 123155772080168) (lf 1695883) (lf 1695883)) (node (lf 140200551866527) (lf 954875284074168396) (lf 140200551866527) (lf 140200551866527)) (node (lf 53332689952801) (lf 1044936278955327514) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 5972959253) (lf 1035951070067343456) (lf 5972959253) (lf 5972959253)) (node (lf 1044953874766020744) (lf 9372026969911710318676) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 66528037642343) (lf 3252619)) (node (node (lf 1008911880453079184) (lf 126450683117608) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 62128917192781) (lf 1103509465208782916) (lf 62128917192781) (lf 62128917192781)) (lf 16175177961) (lf 112161729380363))) (node (node (node (lf 1122439) (lf 1035944469373550603) (lf 1122439) (lf 1122439)) (node (lf 16040452263) (lf 119853479051318) (lf 16040452263) (lf 16040452263)) (node (lf 1558297154224209946) (lf 7969849200743446724620) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195149)) (node (node (lf 10805715085) (lf 136350985846904) (lf 10805715085) (lf 10805715085)) (node (lf 8338874188302428700867) (lf 1080983770222166106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013431976446263456) (lf 855785095276511268) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342673)) (node (node (lf 8043618172539944263818) (lf 116559775957032) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14698504387) (lf 9372063005305799114848) (lf 14698504387) (lf 14698504387)) (lf 16040878283) (lf 126452897726475)) (node (node (lf 2751766563) (lf 12886425772) (lf 2751766563) (lf 2751766563)) (node (lf 132505178579089) (lf 6124985639985762959368) (lf 132505178579089) (lf 132505178579089)) (lf 2023635) (lf 139649520484363)))) (node (node (node (node (lf 548883) (lf 116560715898964) (lf 548883) (lf 548883)) (node (lf 22542605918217) (lf 1035940076024807500) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531272257522516036) (lf 7969741112153366380552) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2023655)) (node (node (lf 1206973497100812292) (lf 123154631262304) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 169328146415636) (lf 1008918479200059468) (lf 169328146415636) (lf 169328146415636)) (node (lf 14832803997) (lf 828753600833699860) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 12013756563) (lf 139650460254334) (lf 12013756563) (lf 12013756563)) (node (lf 12027736546106338197510) (lf 9371900864724097204300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 56631493189671) (lf 7969885243834116915238) (lf 56631493189671) (lf 56631493189671)) (lf 3375461)) (node (node (lf 6375612447) (lf 136351925076008) (lf 6375612447) (lf 6375612447)) (node (lf 8707800064226900869260) (lf 1103509461987557396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13503521126143398363182) (lf 139648446816382))) (node (node (node (lf 1597587) (lf 116561118584916) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 1035951071141085280) (lf 11745452195) (lf 11745452195)) (node (lf 14967005383) (lf 6051198665889813790732) (lf 14967005383) (lf 14967005383)) (lf 69826438225983)) (node (node (lf 7527046286980976582794) (lf 1117019159478976523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 855786745484361882) (lf 1080987068354396256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 140202833862863) (lf 7969714098252183502870) (lf 140202833862863) (lf 140202833862863)) (lf 3522869)) (node (node (lf 3691175955) (lf 1008922875233304660) (lf 3691175955) (lf 3691175955)) (node (lf 14027366537) (lf 1008922871475208276) (lf 14027366537) (lf 14027366537)) (lf 135805726941351) (lf 3309935)) (node (node (lf 14966841503) (lf 116554944118824) (lf 14966841503) (lf 14966841503)) (node (lf 14027448519) (lf 1103509463195516966) (lf 14027448519) (lf 14027448519)) (lf 140203773452495) (lf 126450682626059))) (node (node (node (lf 10000375941) (lf 954875276826345479) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 116561118134326) (lf 7449468971) (lf 7449468971)) (node (lf 1777877) (lf 6125039685380314759180) (lf 1777877) (lf 1777877)) (lf 3293443)) (node (node (lf 1433759) (lf 136349911810088) (lf 1433759) (lf 1433759)) (node (lf 12953575609) (lf 1117004870659801164) (lf 12953575609) (lf 12953575609)) (node (lf 1585320401457250336) (lf 7674584212968361459744) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3293511)) (node (node (lf 1270031589404983306) (lf 126454307012708) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 50032947060803) (lf 1117012562409193562) (lf 50032947060803) (lf 50032947060803)) (lf 62129454227497) (lf 3449251)) (node (node (lf 2886000675) (lf 1080990361923141672) (lf 2886000675) (lf 2886000675)) (node (lf 12396716473473078771728) (lf 1103509466953613406) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974947) (lf 119858311258202))) (node (node (node (lf 1122313) (lf 1117009263874179083) (lf 1122313) (lf 1122313)) (node (lf 16174817455) (lf 131948912345142) (lf 16174817455) (lf 16174817455)) (node (lf 122610245066907) (lf 6051207677487115059220) (lf 122610245066907) (lf 122610245066907)) (lf 3326221)) (node (node (lf 1187977) (lf 112160655638582) (lf 1187977) (lf 1187977)) (node (lf 46734412128261) (lf 1080987068757049440) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778806339) (lf 1044936279626416164) (lf 6778806339) (lf 6778806339)) (lf 3490133)) (node (node (lf 88521223397517) (lf 126455380754472) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535388921869) (lf 1117024657037197412) (lf 44535388921869) (lf 44535388921869)) (lf 130857723248842) (lf 11544002571)) (node (node (lf 11074289796) (lf 123157785968736) (lf 11074289796) (lf 11074289796)) (node (lf 132506252353681) (lf 5903633718300100444168) (lf 132506252353681) (lf 132506252353681)) (lf 1728691) (lf 116557292929078)))) (node (node (node (node (lf 1138821) (lf 12483067915) (lf 1138821) (lf 1138821)) (node (lf 1333122667058085924) (lf 981901278542774356) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 121510599237781) (lf 1044936277747367944) (lf 121510599237781) (lf 121510599237781)) (lf 206716307161176)) (node (node (lf 95117487743109) (lf 1117015861950873696) (lf 95117487743109) (lf 95117487743109)) (node (lf 1573049) (lf 1144026468021420108) (lf 1573049) (lf 1573049)) (node (lf 69825498701903) (lf 7674593213570546450452) (lf 69825498701903) (lf 69825498701903)) (lf 3326247)) (node (node (lf 172051) (lf 123158188490848) (lf 172051) (lf 172051)) (node (lf 1892551) (lf 1035940071327170636) (lf 1892551) (lf 1892551)) (node (lf 108203214782563847118569510) (lf 7969876238833885413418) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3506533)) (node (node (lf 4228112407) (lf 123158187999272) (lf 4228112407) (lf 4228112407)) (node (lf 1695823) (lf 1103486372645683226) (lf 1695823) (lf 1695823)) (lf 17114734831) (lf 12886007848))) (node (node (node (lf 2483101701) (lf 12886007908) (lf 2483101701) (lf 2483101701)) (node (lf 11611234469) (lf 131952938975332) (lf 11611234469) (lf 11611234469)) (node (lf 1108007568621060294) (lf 7010429357724455305228) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140204310388959)) (node (node (lf 81605370723245044590002182) (lf 1117024658312331376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1432179319744348190) (lf 131953878499428) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 14967070879) (lf 891813891356016662) (lf 14967070879) (lf 14967070879)) (lf 3473719)) (node (node (lf 86871553228934) (lf 1117009266290393172) (lf 86871553228934) (lf 86871553228934)) (node (lf 15638143185) (lf 9371954912317672259668) (lf 15638143185) (lf 15638143185)) (lf 8781695141208057757862) (lf 3441009)) (node (node (lf 123705863954589) (lf 1144030862041055272) (lf 123705863954589) (lf 123705863954589)) (node (lf 14966972619) (lf 134703329247300) (lf 14966972619) (lf 14966972619)) (lf 62129856913489) (lf 136348502523944))) (node (node (node (lf 13221666949) (lf 1035940071326973963) (lf 13221666949) (lf 13221666949)) (node (lf 1433771) (lf 112156897542198) (lf 1433771) (lf 1433771)) (node (lf 2040025) (lf 7969714092754625363980) (lf 2040025) (lf 2040025)) (lf 3482023)) (node (node (lf 1187857) (lf 12886311068) (lf 1187857) (lf 1187857)) (node (lf 106115624272032) (lf 116561118265428) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025179297) (lf 7453232291282698944544) (lf 123710025179297) (lf 123710025179297)) (lf 3342667)) (node (node (lf 102814874558611) (lf 1080990364876013670) (lf 102814874558611) (lf 102814874558611)) (node (lf 12175256455500754599946) (lf 9372063002007264231514) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 13282160193960349040680) (lf 3219847)) (node (node (lf 15235063971) (lf 12886310966) (lf 15235063971) (lf 15235063971)) (node (lf 15101206735) (lf 6124949611188743929864) (lf 15101206735) (lf 15101206735)) (lf 811059) (lf 11543830628))) (node (node (node (lf 9740061023700435124228) (lf 119855827943514) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16174817425) (lf 1117019159478976566) (lf 16174817425) (lf 16174817425)) (node (lf 999920078253867162) (lf 828747003763834900) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260687)) (node (node (lf 1712273) (lf 126454307012662) (lf 1712273) (lf 1712273)) (node (lf 11953940565911115702276) (lf 131954281152612) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15504007331) (lf 828755801064947750) (lf 15504007331) (lf 15504007331)) (lf 3440987)) (node (node (lf 88521223348365) (lf 112155286749224) (lf 88521223348365) (lf 88521223348365)) (node (lf 1495239061920104460) (lf 9372026979807314968678) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 130857051963562) (lf 12886179851)) (node (node (lf 30239724216359) (lf 112163072344140) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704933395) (lf 6051252706886319079432) (lf 5704933395) (lf 5704933395)) (lf 2023543) (lf 6711328779)))) (node (node (node (node (lf 1138823) (lf 131953878720624) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 1080980470345105492) (lf 1400875) (lf 1400875)) (node (lf 9002984002601856041108) (lf 7674737322161552801800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1121531563521933496)) (node (node (lf 112711552868493) (lf 126450683117579) (lf 112711552868493) (lf 112711552868493)) (node (lf 16644571321) (lf 1080980471284629588) (lf 16644571321) (lf 16644571321)) (node (lf 12913288357382577569822) (lf 972878684514615316) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3195179)) (node (node (lf 117108525670547) (lf 136352328024184) (lf 117108525670547) (lf 117108525670547)) (node (lf 14564335815) (lf 8855473095452583051340) (lf 14564335815) (lf 14564335815)) (node (lf 135805726957799) (lf 1044946176573243466) (lf 135805726957799) (lf 135805726957799)) (lf 3424615)) (node (node (lf 10805829783) (lf 954875276826345512) (lf 10805829783) (lf 10805829783)) (node (lf 7449747535) (lf 1103509462792863776) (lf 7449747535) (lf 7449747535)) (lf 132507192058031) (lf 116557292929064))) (node (node (node (lf 4630618117) (lf 126456722931723) (lf 4630618117) (lf 4630618117)) (node (lf 11611185293) (lf 1144040760733057126) (lf 11611185293) (lf 11611185293)) (node (lf 1108007568620961942) (lf 7674512144379207122956) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 140204243271870)) (node (node (lf 1433745) (lf 12483526696) (lf 1433745) (lf 1433745)) (node (lf 140200686117051) (lf 1144040761672581222) (lf 140200686117051) (lf 140200686117051)) (node (lf 17114587295) (lf 6272613645666841002010) (lf 17114587295) (lf 17114587295)) (lf 3178821)) (node (node (lf 2214780937) (lf 1080983767806247002) (lf 2214780937) (lf 2214780937)) (node (lf 1044953874766020804) (lf 8855473099850629562452) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 1908841) (lf 3359091)) (node (node (lf 123708011454621) (lf 123152013983784) (lf 123708011454621) (lf 123708011454621)) (node (lf 16040845519) (lf 134704671424600) (lf 16040845519) (lf 16040845519)) (lf 16175194349) (lf 12483657739))) (node (node (node (lf 73735) (lf 116557293060180) (lf 73735) (lf 73735)) (node (lf 11745452199) (lf 116554944118838) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 7453250294686092181516) (lf 1794139) (lf 1794139)) (lf 3211529)) (node (node (lf 2214731785) (lf 123156846313568) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 1144030866470584404) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 972878685319921696) (lf 123709622460577) (lf 123709622460577)) (lf 3457357)) (node (node (lf 120409073901723) (lf 1144050655263965304) (lf 120409073901723) (lf 120409073901723)) (node (lf 13758980291) (lf 8855473106447699329120) (lf 13758980291) (lf 13758980291)) (lf 136355549880550) (lf 3408255)) (node (node (lf 12013887651) (lf 11543543862) (lf 12013887651) (lf 12013887651)) (node (lf 16174948557) (lf 7969624018563054534664) (lf 16174948557) (lf 16174948557)) (lf 2007267) (lf 131952938975243))) (node (node (node (lf 106507) (lf 1035947767908483083) (lf 106507) (lf 106507)) (node (lf 1080969475363537040) (lf 116561118969940) (lf 1080969475363537040) (lf 1080969475363537040)) (node (lf 15101305051) (lf 7969714097152671875092) (lf 15101305051) (lf 15101305051)) (lf 3277079)) (node (node (lf 1812127763) (lf 112162669559884) (lf 1812127763) (lf 1812127763)) (node (lf 13758931077) (lf 1144040762075234406) (lf 13758931077) (lf 13758931077)) (node (lf 1603338648727339076) (lf 909828290939273254) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3318163)) (node (node (lf 990879889489084564) (lf 126450682740776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 112713566560397) (lf 134702523547656) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933) (lf 10470088804)) (node (node (lf 88859811120682653817520134) (lf 12886311012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14295916691) (lf 7969714090555602108424) (lf 14295916691) (lf 14295916691)) (lf 8523800679) (lf 126453166161974))))))
set_option maxRecDepth 524288 in
private def p25314 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bba390c73b0e411b7e39d86de8e2b1cec38a46538eba194a38dc75d0e351aee35d87308e4b1aec39247018d761c02373c6bb0dcd1b1635d86c48dff1bfc39747238dfe1c8a37ec72d0df9192e3ab864a8d831d5c36045db8e8a176a329c73f0bb5004e32980128c9f193c009464d8c9a004a325c64b0025191e32380129cb7062472d420580d608126cdc6071b3535de0458d7686d302341b440ad810e02b2104c06b0411081e0358206841701ac1054235811608d269fc08b1a7d18762f9861c883b17d420e413780d204da055c087015502a604380a8815f021c05744238bea108a20fc5f5083d106e2fa841a884317d4210461f8be6187a310c5f30c4134be0448d2e82cb02240b241638112058a0b4c08902d10836035820c9cbb067c6d8c0691b61396e04080fd029d396627c80329c8701a47214e5788ae182430e4da380d2067c6d14db3808e01a46d94e558b060e2a729c1a309ae0712728c4170255393e260840108f539362cb86428daf1aec36b46838cca1d543414e4b8ab20a02724c02f0605391e04481a91c6939160f48d3c9c87067c09b4e41833e035271fc317087919de1dd853c816f19dc05b4e3d808e019c6d94e3b8096355a71cc04b164138de07b83af01a938d607b8e338762035203dc023003601ea6d1c1370032368a718c62f13a538be0418dc69c5b1b1c32e4e2b80be02143288e109c531a14364471d8e821c72713c2dd06ad389607b8e209c471b2436ac7570da93886045825701a919c602f80b70ce21d5432e8077000607ca70fc27501a9387607981c49c3718bc24f4e1980d6096406a4e178326020407f82911b8d38561f080d49c2703041404093806a024a350c6610d4138461cc805f1b9919ee33d80b69a97131c6a54e0f8ca20c32706c671016d382e05b86710eaa197403b41f383e607f23a0c7590e82176a704c5cb0501381e26383ce8573061c31782b88d731cb435c4db98b9609f23a3c013016e36e432546a38dfe1a8a361c7470d8538162e18d508da31aec3684b1b82ee2c6a34ac695016d380e028823d1c03074c0f546738ce602da6ddc0b71b76053a6ffc2d50541352e05b83cf1a9619c26fec25d0b9937ee308829c9bf3040434f4da780d6369a6fbc3f5081d088604182209beb019c0248da29be71b9c35d866e8cdb1a8c37f866c840b0964102469b8e761a6a6f8c0bd0192372a6f7c317088136661fa84491b31369e12c8da69bdb17e430a4deb8ebe1bd63ac86f49bd319f43504de7899a35b430b474d8e9e1d3233cc679016d1bae3ac86ea9bcb069c1664de38a8634f26e1c0e71b851d6e3ae875b1b2937861d980d49bbf0efc260468d81ca1a326d4c0bd018636a234fc069035604da111c223016e36e434f46918e8e1a42330c7470cc1371e03080b71b8e04ca6eec0f509be071a333c7570ccd376e698870e9bb314046d6c5db1b5a1c3a6e7c08300c6073c6e782230d1e375e3ab869e9bab018c6e74dc5816e024434ac6710eaa1992346c087008e02a232ac0470092060a328c6d1016e195433d46498d1a1a5432486510cba1b3c6e246758cea02da6e2cdc500ed374e16c8309816e0c2433a86cb8e8e1b2a6e8c6950dfe1b3a6e7c1cf03f9373616e830e9b97012403d4dc9811a0eb406a467d8e8e19f26e3c67d0e8e19d26e2c0050611370e04381771b5137061328dbf80d60812343c72d0d0d36be6d7868c9b7b1d5434646858eae1a12363c7550d8d36ee3428db98eae19ca0b3c08902cd36de12d82cc9b6b02f413c4db381ca01ea6d8c101026d19fe33f872d0d2536be3aa865c9b5b1d7439f4dab8ca21a520f9c695016e194433c41ed83da006c0f9416b811204240b54da9809e02a26d3c1d104091d8e3b187398b76195e32b87389a6734cc3094da581de09f26d1c0ed00f53686044816a9a6f17e469b4d9f8b3a18fa6cec5f505fa123420d41db83b607742f84d7b892235ea6cdc5f308b6156c30e4d998822196637786170cb21d4a32dc65b0eb5365e04e83949b2b17e431a4d938e961aa63ac86a88cb7196c3a486169b2317e430b4d8f9ac200ca6c6c6ed0821362e30086348d631d743584d8989961bac3ac87049b0f0fd42084d85850a07e414947438e86176a376c74f0dd9360e302863e8de71d743794d818be6157430e4d7f837e13a26bec27704de03526bdc1bb013a06026bcc5df1a8135de13082349aeb0bc400986bf0eaa191a6b9c57b09060d841c54d718c6216e43ad875d0e6535be2658d6d8e9a1d3c3834d6b83aa074c1564d69857e0aa2217c431085e044a590c06701de01ea21fc2e1087d2c6e080812296332c6458d85410a9a2c8258dcb250a862c7a58ccb1b1632151c58b4d67824600b40f74d658d9a1cb433f45258a3614942f84d63818e03340194d6183aa075c2f84d5f8b9a09746aec3bf01a9356e24483909ab303b40cf81c49aaf03b46aac06700f5188e22e86229aa7160c3154d5181e6353e16a82809a9b0f2c3638d4b8eaa1b826a4c25d0b6510fe04683b506d110e621f85e70871137626e862a9a8f17f422586169a8b160c6a1c5e11a8312443154d3f83b208d269ec6150a0234ee3a587118eb21c4269cc583091218aa1f5c3d707d6035269bc6151a6b18cc699c7491a631d743ad4d2f822205921ffc5fd0c2d0ff61fe83ff006508360ec825f0419) (q (ReplayFast.packedGroup 6 0x1ff443f8169112604540408085091620fc0df862b0bea219c44f8ee107ea363437b84430dda13a420983dd05da215a3fecee9080205a4449847f0c561d9e40d847f0ece01f4040807f107e1e1c3ee87fd02b62e5c23b8b85057a0aec251809b01a9318611682ac8ffb0ac423f815b05520dfe2f1862a845306fc16b41698452219c22281151e1204540b4822910ce11141bf8d8d10fe021403f84cb09261ff43a586db06ee215c62bc4831df9312624281728ffb3bac459822910ce11146c8437f9b1a100443f422987f21e1c0b48eeb116617e4247844b0c2e1d4c38584cb1036124c24a887f02e7056c23b416988963bbc4338eeb116617e43b3807d010202140b486130e961d2437a8d311e0605cc233863510fe0ac43c38481023e048440d815b08f63c3c15441739dde219c37a8f031dd622cc249849510fe120423b8f0b0f0d05a677788670ece01f403f80831b3a08a443f8c690926131c0b4848107f611dc23a805708320b7c081803302e6318462b81d91d7231741528c670ffa39741488c4882e7040c02b817306fe02ac05e80e702c608cc66d41698ece01f4040808500fe020c78a844f02d131a629f83c31dd622cc2fc8f130c2d08a677588b30bf2020404284951dc6119a0b4cd171a5631a4664841b009e040c0b9847307fa34bc0b482291b513c56040807f082e1204246848f18d2332402780ab020602f40b24d9d8a7e3bbc43383c3010a01fc1748f1506920cfc02483f908363674240848f087e31ac07280aa9e2b3bbc22788669e271d2469886310b0a16dc45585790b993c4643f8f0d892a119a781c081010a0fcc1fd8f029ddf0f0c08a84451b1a21fc78687050dd610541748eee9e1b04542228d8d10fe3c3478887869b1b02040428ee107ea363437b4f119e22206a777ceef1ae6215a788c485098e06c42228eeb116617e40ad8181009e185c08a8eeb116617e43b3807d0e961d243758d31082218d41f982b108f60aa40828f0f850e0d9c0194f0d888a133477588b3092a21fc20084930f0e121423b8f0b82b6206a784c7050e0e1bac3a684110ba2185a783c3c309953c160c2839503620f0c2684e1f84da387a781c46910fd0fbe2d185a101aa3bfc1f784e49e03168c06a4eff837a06dc06a4efd86c211d277dc5e11c353be6040808508fe121c77bc87f1dc2219a779c22d0ae13bc6042807f0902120c4338ef110ad3bae7798ee91dd618ac2f1881b0fba3bd611682a69de70204042807f0f0e123c242849110ce21fc42b8ee10df21b7c778c3791ddf0bb444f4eed810a01fc7734eeb90360afc41f4ee98afa1f72773c3c706ed3b8e77186f69dcb06c416b4ee38e9a185a770c3f508d1379613082a51bc9191630686449dbf018c36786cb1b5619d400481fc9dbb021c07380d49db7120c23d471d8e3a144a76cc05301553b5e02a81ee9dab199c3644ed385ba3b461878e2d9c5a01da719c1a301ea38ca6b2c0610e8a35940994ecf89e615ba766c48b03093b2e12d82cf1c113b2602380aa9d8f04247214ec58966100423a4ec38b060e4a760c46f1a5d3afe306863e9d7b069409b4ebb880211fc25084749d73040c0ce816d02c519b612581cf0cd93ade06e803f1cd5059e0b18167022211d275ac65d00ed3ace0cf82d3038d396627d8e588a5b0974759452b8a5614b42f84eb38b8a0a02758c0f31b8605dc0278243015604ac757c48d1d5b17d43154eab810e060a754c48f0c5536ee041824d1b753a9e041824d044536be6d781fc9d4b168431e4ea384b603cc16982789ba3097431f41ff9ba207fa704c0f71c113a8603481ab01a93a7e30684ab0c813a7637383ce9d3706b409b4e998af615d274bc5ab0c791a7e34f80191aa93a562bc8e938b2e15ca748c25d0b8609f2720c0691c8117262e4862a9d1f09043154e8d8afe18aa745c193029d3a2615e80d49d0f096c0d78e349abb06bc6ae4e858b663a0e27985749d03113c1fc8d9c9cff13241e54e7d85b20c1a73dc59901a939e62be82469cef163c35d86969ceb00441874e6f877e39ba6aec2691ab937466e8830c9ce713cc29c4e718af215d2737c63b1ccd39b601a80d90cd939ae1b980909cd317cc3154e6784d216ca0f5c02303d507c66b081f09ccb198403b4e638be60a6a730c50d1cbf0b641874e5785a20a5a71bc60d0c7938ae2768d3c9c4f0ef406a4e1b8af618aa70bc63b04d20b2a1c1c0eb070602b2336c08f0cda0882706c60d095618f2703c0491aa9373e093848f030137361008dcb9ba20c3a6e2c07f1b8907ce03181f29acf0e84715464980ca19223aec0e107951d661ce8e068eaf021471347558756386a3a7c2511c2d1d161d18dcc8e8701546b3473f80da38da049c07f01251cee1258dce8c4717cc311407780be01da0a7c081029d07ee03181fa82a302040a8430b80ca0c2a047c07f011d0d4e0428352860f0194183430f80ca0c3a186c065061907fe03181fe8407018c10141fd80c607f2100c063040104ce030813286a302141a84355810a0d52048c07f0121025603f80948e630f1c1ba4357810a0d5a112c08304491cbe2f98e568e5b01a46e5471f8e9e1d0a389c74f0e3d1ad63a786b48e1b1d3c38946db8eb21b6a369c7551c19191e3aa86468d7b1d5436946af8d7a1aba34ec6bd0d391c2e386870a8df71c3437d46ef8e1a) (ReplayFast.packedGroup 6 0x31c46078cb5027e0b5466c4c71804200543f9812717e301ac03480671b5a2fc40a48c709b5b01ac0338143027a2f9a671c4ed1156180c6d645c188ae182430e85c10f221fce036806907f210f23c8c55b0f221fcc2238cbd90ca07e43f747f38fe607e444847918f46111c3cf45c19ee23f3422b80670f22309c034806717ea033406480bb00da008400a8609087a18741fc8401024e13045f68f9102722ffc1688d830b820fc42bd8d428f233dc422b879100d232f416a813f19c51e467b884570f2201b40348021002a182421e83f9024e31d4034814505aa32ba3c8c72f019a032405d806d00d2008400a80230c3615740f783f1027604fc21e8e81024e31fc64581c5041e35143c84fcd88ae3bf27e5c6071f93156c30e4fc78fe622440fc87a29f8b30540a08bf29f8331f47e08be900d2019c7e1c13917e53f060348c7d00ce2fe263ecc7d027e05146394c7d98fa04ec6564fbf840619fc0994fbd804200540934fbb890a056c0bf4fb980da01ac2ce853a99bb08dc13c4cb7890a18aa609c06d00d2019c65b8c13027e33727dbc015004607ba7d4cd55003636fa735c64903f91a0e06e819508c239ac3418fa89f6b072c7d9c25303f9399673286e49f6313cc2bb4faf81a203040e34fad84be08ec2bc827c9f570b7c1b44fa981fa05427d3c1db1b7d3e9623081509f47064407f81329f4301840cc867885cb0b942f84f9f817602e416f805700653e7612582029f37114c2708efd07d507060e083e509c93e660c08ecd020636827cbceff1b253e562d2863e9f27046c4984f9182361dea7c7c06b040e00a406a4f8d8e961c4427f4f8b8b3a3e26305863c9f0f17ec3094f858bae0a3a6c9c48b09c9174e2a685d30e2a14042e785d70c2a364c14745d38d561d4414785d30c293e0e0d08eba9f0307a414786ab0d5a1c5437785010baa1042205c5d50816140a7bfc7350b793df63148f7b830205fc02780ac87270d841c94f79892a118a724c0191c913a0e046808b1d053dde38687369eeb07e46834f739e861f04043808b1cf136be6d780769b3f182c6cf4f7188ae18827b7c08d0112121423c461f8c0e187a7b6c0291b7d3dae22a86209ed334c43194f5d811a021c2bd8f5c9d2715e47494f678dde103a7b2c087004e005c04481270305176e37785da9ec712441c84f618aea15dc2bc85b29ebf16143194f5d87ba0e427adc5850c7d3d6638a86aa9ea3021c0448f509c7f183c71f4f57890e11343fe4f558b220d3e37f8678869b0d341a787468fff17f42fd87fe9ea7154c30a4f51891606fc0c047758eea0b546e74f4f8a9e14027a6c4471b0d1df608d877c9b9f021c01380170112373c0be4f4b87f611ea7a4c6290301146628c85f09e8f021c00b808b00523d160f782469da70e847694f43802e00a40f74e93811a022c74947b58aa215343da4f41892a1192310c6090c413cf612c8f3c9e7f077c0f085f09e7b07441034f3b81ee0fc2323c0630396191a79cc3a51e6f0b74288830e9e6b14441864f3384a2066c33a4f31809e3cb2797c4c509393cb6074823901593cae2ff86329e5303cc793c1a101a93c962e582d504f53c8e0798f218346035278fc257046e074c11a4f1d8342096c16982c88eb71d6c3a44f1b8a9a3c662828d3b9a76185277ec0691df905ce20081729e2f3aec06a808905593c561b7836d18713c16782829e9e2716ec788c6570ea13c1630481a11e093c3e620814318513c2e2bb857b06d13c160e38f0388aa0a5c3104efd80da10e277cc0f501ce30fa77bc39b1c5b38b41864ef1806a3bbe1b780909dd711841a846a58d761a92774c055024d14c629882069dcb096c1644ee384b609e275dc08b04c2035275cc57b0ae103ee07d80ff185537661d48509061d36a60d382a504c20b226cec25904f934ae121828381d202b213dc283017e09ea68bc2d702f218aa66dc491014e0612459c2b11dc922be74384e8915713b4280489f8a261c6c387489389da376243fc4cd10cf1c2c3b24857890e106a3c3c40108ed04960958019024905a63c38ee902d11f762458e6882d31f74449848b02d11f7644f8d1710fe02140408eeb11663c3437c86df11561f74433807f02d2124466d8856915715e42bd88ab1dda215a0b4c1691cd222ba3eec169115e17cc24787dc9a2f05a445784850be61f72634c26105952e5e1fd841a972715e4315481b81d60fc23eec7dd0f5f15f431547678dbe0de2398c49509991b6e24083fb083905a60b4874b1dd622cc6f687af113d05a60b485790dea020404286db11263be431585e10bea1d9c77b46db82d215e436d86f51dd622cc04080851e1a21fc3ee862b0102020c3c3881b045a056c5c946db8dea1b6c77588b30102021439841698dea1b6c77588b3010202140b48ef911261cc67788f1082d322ac37a86db02d202146348893172e219c781842105d21cc417e8856972f227c2a686db02d23bac45985f9088a3bb430988570ea61f742bd870b19920ba45cb878699931bac38884ff0baa103a634c89f0db605a4042807f18d2215c664886719b70bb41bc4cc98dea3322634c6f502d231a44338cc99e06113420e4c698dea02040428ee110fe0d8404286f501023b8475d887e98cf0fec2104b97814e3c1241fc15b0305107e1fc841e8ffb0fe420e47af8aa21eba0b4c7871dd2))) (q (ReplayFast.packedGroup 6 0x18f2842c5850b9941f62fd907c85cb0b8c172508387d217327c3c44505da150c81e8f86a1031bbc20a440b8816103a83fc5e91ad141f62a18614a0f7183c29950798bde0aa283bc48502b640cc23b502fa05e190283ac2a7034e05921c0c3810c5514f6307853ca0e703441654d6d899a35b430950718206048a7ccc1bf1f3141be142828e9b33046c6cc506d85422e82835c02f003a049a834c6fb0eca18c2833c3c30b7141962448e68a0c7182421b50618826417e3778716a0bb182c29e505b8a8e412c816d02d0ec141662a38f86a0af06940848164a0ab1764208500b857e402a829c54d0b7541463a58614a09f1d2c30c504d85620534154504b8bfe161c31850498c12115c21b504781ee0a02822c3f51ef1410e0198289208310142f8503f85520ac47ea503d99921d2a722c5511c8940ee00e81ee8cb3196420a5039888a105281bcaaf0fce2ab281ac1a7036a06023adc75b0c2d40ce2f0862aa06301641ca502d8e9a37b2795c5871e5540ae0ce80d49a67143469950298bf234f2812c257050140463a58612a00b0cdc802500b8ad6190a802c31f0a6d3fe614e82d69feb181432043e187c23fce17f83949fdf0a645df4f9989163e626ddc1931b753a9e0c98ea6913f150444f4fe7874e3fca7efc5431fdd3d163128f449eeb152c7ba4f3380c63cca797c39d1e5d3bde0708ef69acb06646b24d6781c2359a759c0f31d653ea60318fde9f4b09647d44f7d832a3e921c9c48307253d760cc81329e6b0ea479a4f2984b63ca26dcc0f71b713bb612682208eb3038c3ac475583361d523a2c0650e891c2624287089d8312048084e0180b2380275ec3992015385e0d490049c0b06a47f34d9d81d23fd265ec491197934fe12e8e049a5f12247ae4cd981de36723f3c541115514c613385308fbf06bc70b4173890a05ca3e9c1091d791f46077869e81270364049451d8a3a3fe23dfc45119b11ef60d48ec08edf097c69f437786ee15e42be87de8e1b1444735470982b611e236ec3bf04c60352233c3c709950dde36e857d2052124c3148081010a1dbc3df83770db21b7c69886f30e12119c3e8815b0e1a1f341fd847b0aca0aac3de82b1057e362c3f3470da05640941b5870d1a5e1f4c1e38447099534be31481bf09d206040758f7c86ef40ac2be9025010a01fc1bc837705da1f321bbc08500fe40941bb83c306f20ba477687d30afa18a4040808308b213a421188570346370c1fd8d2f189a159462546dd8dba40a62be87c28dbb409481687d31dda1b7436c874d0de61dbc818857d206a40cc15f90290c8140d6314815b08ee11e42f78565055940ce04080850fce3c343e850318afa1efa817c5e9054d40b6314845309c606fc3b7c57d0edd40ae2be87d88e1b110c812808500fe0bb41bc86dd0e1a1bb420a840f051a102a3e9c57d0fa540a62fb860b0c0a05a43f185470c29364e0df8d92a023056c808502783a236fa812c57d0af61f1a7a7c1e91e9d408e227841aa0430964105501f805a00640f74f0b9e1615c2782c2d11e090c2e16c830a9cd7000c7354f9d839e3e7280ec6eb0821406e0778280a0333ddc2dd501789920f3a80ac1cb04a207ea764c0e51d91404e46c88e105da236a700c2371c0140461fd8476a01f03741cf8dc4a01b13dc0194d338bf234cc318500b85b60db41a85009855a0b32697c16d1a5d401e02284fd05e540161db84710981400e2bd84f906be15ba800c8bb03d223827ffc0f30386071c13c828109163f4a7fec1ab05953fee2c386330ec21ad438982930bae144a44fc4ed1156161c44f4ff98bca177c2f58ff783b608227fac23900a602a2178c373007e03741cd82d91cfa1b2436586c10dca0bc422383ca8e8f020407f81910e8d3fce0408065032a194473e4ff18d960c1a7f7c5fb1f1b13b47c686149f6714447d94fed892206127f5c5e10bba110232dc65b0c613fa62ca85369fcf11c40b24f91837e3e427f2c62b0b8e09f27f1c48307213f86333808e83d700540f54fdf8106073c325468380861a0a246c48d07f210827eec06d00d6183c29c4fb98ea218621c3c3871f713f6e2f785e908813f6616a8e089faf073c0f94dd5849637527eac75b1bd93f4e2c0862a9fa3181430e4fcf8196308e05d828097bb308c1b88bdc8a7717ac2f2843c8a6f14ec2f285369f8312343fe4fb9871218aa768c5f90c613a361b0856e997b160c0538394996b182c7dc4cb185ba0d42638c75303621c2c2664c0f819202ec0e38790800700440018ed08feb1244746479b89da13fa3c8c06900ce3f022e0ccbd0f3d0bf676a80908047115c17e8c0f0fea1e4400a80230c4207bc2e082d51969170610782d519610bf63c885c1078601b403387a3068e0d042ae855b0a7e0ba43d987a70f5a0f1c276879b09fe0bf438b879f0dde306608d8414981f0a5c31047f58f22032c05d86210c1218743fa855d05011fd60338021002a1fd43f981270f3e046c5f647f580d6019c607806917ea005401181ef18120b3c60c829103d21fd23c8c5c1078601b40338791068e186c31047918c3a31c466c87909f9b171c3154ce3850a338a6d6c1e9106d336630487f28b83170422b8cd8996301a40338cb1181204fc6684cd98c12032c05d8d81050132d6035806900ce303c65a813f19b117063048f7108ae01ac03480670b82) (q (ReplayFast.packedGroup 6 0x1d2469884270c1a1db4439904b092a203c42d81730ef51db62fb8739084e18343b688270f1e05cc3b9cd9911151db6306860f019a032c2da85b30bee110c30b87491a62109c2f285e72096416424a83c70f9e202c3b98ef30ed9202e0b9913506c2202a3e7c0cd004a20443e7822d1e152236306806d00d210044464891889e1fca446c4b50881204e2a690530f473c4430a4647806e191c75a47398f461ce440990f7112d204e44688131122225627685fb1c89204e39c806d00d615647f447398e72225401188970aa6204c2c285a51e26226a39ccd0b102622442fd88951ea61d442a485850e71204e4098d0b8046225a409cfcf112a01ac308855322ce22448b6889b1f8e45c440982bf0abe342a8b8c2b11d7d45b62c3916ca2df3bcc11690a4a2db154c789516789e6032c05d881304fa3bce2be8ef2913f17fc44f51538c12459a88fc57922a53b0e0538ec2972f121488f43938af60e4a3c3c47f0f0d05662428158871f12045cb434d810a0d3215cc25505710e361c78629071945ae02082d909fa103417a4dcb8a22372c7d9516984e209ac06a50bf88fe42fa8b3c4550c3945963888504a2c71b2c18745b18c1616c431f516189621392780c5a11e01457e8ad863f0c820b5c8aec25d1e45456e16182c101a942fe25284e49b1712546c54c159972305409d8c9e81cb022404390be803f030c06282cb003d02b607280ac9d9b06fc766411fa182123c08f8032a2b306746d05157830a06040818ee8a2ab06840be4c1199f2083c60850e18066055c8625045a1c24112583c44b160d3f0e2cd85708f0f12843c34c7d98fa2fe47e18be8a2a716542b850418c1e41028a8c08901160ab285fc0b9018642fa63ac08d18e944ae0d782a882b30564895514f9c9e11e28a4c0d32291453612b825d0ae1452e12b82349b6b033c6da5149818209e263fc1a71b4131d616f803297db2fd463f8bed027e31d2657c9ad03f22cc25facbff17ea05146574bff827204ec5ff42e385c60da289ec6351b1644f2864c15508ed047e08f815721913bde01b8ef68707014c1c15147880244d269ac5f91a69196e2fc865a881f174420751459a0633b41078c149977338460b813f1975450e24783fd0066047c20e5141892640b289fc0a71ec544f62ff8a76a277015c093513995d2125457851378afa39a2761c4911d8544d62428474a2670a14524513182060602897c1cf1d4d44b604d8180a257102423b465384ba0a02287c50f0ca540b68168ed0a25315f46a04e8985763a22893c153055544962be9123891618aa890c55112e13a6e21e8e9b086d447e0ad847aa23b02fc05e82caa237138427484af1dfd44661ee8d92a22f096c16551158aa2266a7b5c4ab1ed63a7a889c2bf1d3d444625081729ed7122c22a8f6b09c606f47824fc98daa1b8a303c60708ba3f22887c2c702a60aa22d1c2c50b4618fa886c4af0c850fbe24583ef0c7942de16290b7054d442e1f283d301a94036247841c89eb183c2f884f5201944260ad82a8a20f1254883468b8dce1a2a826c3f50e961d2437a8d31209a1192883c7490ea634c43858d95099a0ac40d88ff88eb717e43ad4fb99f721402882c15b02e612dc63447fd889e1ff238fc2850c021c7a881c2b11b1542262bf9088a20315fc1ca4deb892a3d046f58d8a9be737cc1e5459d8b3a3e2c74385cc8d7b1af43324fb98e2a3ee27b4c4bd0c7927062a1855113811cce7b48732a1ff02dc37e849aa1fb05340bf4f818a9e3e0287dc4510ff943e62ad872e90ff21fc31a50f78c12115c6c050f58ba21192879c48f215d144e0fc85129feb360c1df8ff49c2b0f4470a4e2780da389a7a5c48f02b63d2a7b8c2971ee143c682f85048ecf1d9c37c50ef82fe0604876c04f024d43ae1338fa69a6b34d430b50e98b0a124c84350e78c1618fa173c40306220b9a872c34b1dc1438e6c48df6a1c31bdc3768df6a1a7434c86fc053030531a61568c69055142b61588f2aa0b342b47889058a1bb161431e50db82363d3286ac60f21a9436618b907aa1af124c32050d5862e14e20a7c0fd029d41fe30690b088d3118c83f8468829f053c343864c9adf35bc30b50d382fe060c07380ac9e830fd47a050d1896a05ca867c5fd0bf629827fdc6011ff5007e044801f2189433686082a694f317e42fe85fb14f1432e1db83b9210d41fe0a6907ea19342e415481a102fd431e12b80e904f9431615482ab0116430283fc49320fd430e044808b05554306143828900653aae0448eaaa17f071c0c050bd81a6030413e507fa0fe42c285dc2bf05ad42e60bf818301ce071a85bc2630c7d42d61df863ea16715a42f850b1857e1902811c3f9091e408a789cf131bd942be1fc8451083542b62c385470b71425e0a68468a0c70fe4831500ba016425a855c1e912d5418e2289062a15307a44b950a78afe3aba852c5ed054d428e30785f087f712041fd90a180b20154210504da09a365284fc1e917413d9e7b3871692c707a44b14d978922365a84ec6ff0d9d426e08d8410991b0bb46644c81990232342888c868153039c0544fa581de3e9284cc1370881425e15f902ea103420438b509583d225d2849c15f058e11dc848c5e70c81378e27685fb1bc5423e14286030ca511ce23985f0a11b0f8c272508b8c1e0c5c21b508987be15642e650878c0a) (ReplayFast.packedGroup 6 0x41e601784071db641e423a51998472096c15681a701a90d662c1826b22d2442c1ac8d5aa1bf08b412390ab81d202aa84fc4b51c6d2e9e31485cc974b114c25084e097470d6c2b74b8784e61f025bec25f232526d62f180290116005c04391511e8a1f0242fc95503d223423bed0ab1459167e2f981470b3e0a745ce459f8886167c4da844910be112c0a481470efa04545be80ed170e2e8c5d291a321be070c069916920012e9671e85f3037e46bc1508bc317120cec1948bbd05e22ee25d1c5f5165e07a44d64b8781da2e1c5d14b7d829217cc14e8b7e936b05240a3813d022a466484f811b235a2df44da82d523552e8e6aa8e3b009a2e8a5bec62716fa06124dac5f50be62cf44da81e9170e0b545bf4b879c7a38ec5c38ba906760ca45d382f1174946b62f982a117222e747f48b7ea13f04542f985f5235a46bc150840d173a2dfc4da8b3d1c76427a8ccc11b233146be2f991ad054246aa8d6c1bf1d9a2df671e8b7ca3572f0c5db833516fd38ae1468e2aa33f467c8d181bd21bd46860df84e2a1bf189c8d080d49a9b353440a42fd81ba20541b782fc9f57189c2fa82df1f560c0c23890de9f87177c3128fc2a3533c0470651a7897a3a926fec6250b9a37f442f85dd0bc2357c06a83bd086d469606886250762357a8d1c5dd0bc2068c0cf843aa34312a47cd519f90be189c27184e9095a0faa8cec44b1661466e2f9829b176d46662f985f5126d465e08d89368efb045431385f50ef9465659e8b450a822d02755c5470a9a2ce2438cb3b0a862cfa42fc5dd0bc201a4036843c8b3f110c08d859e8efb3aac3be459f8a7e177c2ee85f30bea17848cc887110c62cf442f854b0aa62ce48ca859f167521c629f85df0bba17cc2fa85e10a8a15442a78b4110da21c48cb8b44a33314fc2ef85dd0be617d42f0879f135e1e844da854d0a8626cc4d89197862e167e21e8533086e06b41df859f01aa0fb40778346a32b17d418b8b38a3270c5c29e51918afa463e27985708a27180c28951818af2165c8c085cca31b13cc2d285709d5317d4754518b999240426e0c1db1b8146260188dbea2bb0efc8ae470986c21c228c3c60d097e19028c2c3bf076e3b3a895c1a9225514d630585a50a69460e20082e28367131c0d94fa7884a3e9a8c0d0871d0e360a768c4951da10ff624783fc815b011c056517f80ae106a239c473055945f62fe8f529c0b15f411682ab054e17b40878e050ae9447e279911e820f040c0838476a2f7123c21051798a82161c2ff8d70a2ef16547674dcd8a1a09446e6470d87521c32296c2d50a5945d606c8076a2e70634071867aa1eb125469886f321ea18c28b8d15b0c81459e61c8c3118760ea40e582d91b952dbe7e28b6f139627542a089d08f471e8c2de4fc59f8a459c4e48547138d45b60f489dea2cf150c2a689ce9f8b152c2a8855316d12dbe7e28b6f0a922daa7e2c5450a9e2dd27b6cf6d01a932e67e2814b027e32e28a3c02d02453ab62438eac845f16a4117857082cf069c1528166a20f0edc7d54be182822f8286bc45f02c93cfe79f8d769f5b3eb4315509d84a21b4a83cc1a902c5312e04180811895416609c8c34a00f15f43ee4fe981da067c0e3425f83b2097c6df4fc79fee082c08680cf026d3b7e12c82808e4b012409345578a163ed434b87250aad002e76f830f001600440f94e1384ba384c6a44fbda13a163a7bbc3ab073e132a788c3ab0b253c2e1b08eda9e0b099c1054e2b8bf638aa75ac3990799382e29f872e9bcf1f4c2204ddb890a39a2699c3b706d1342e51084471461329622584491431326e2bd8e6898eb161c80c88aa98e316e47bb84fe982713cc29a43fd87fa106a607c4050879226e7958ddb0fcd225e02c8c7490370dec40d488b896a451a440c5110a16346a43ec7110dd61414146841290ef15ec6a0486580be382a42ac36d200d20761d38e7c90330e6c73e4815874208d616e830683c308d40f0856e901f165c2b8480ba1ae13323edc70b0faf124c2664647841e191a3c4c4f31de517de0ad9078884f1ce42fb844b084e1e122fbc4270bee1e1601188468bef109c01080150c2217dc2498efd089e0a6c0938c0e8bef1e1421380bb0192071c308806b0042005414d8c130f22049c307883d089e17dc68147858c1a109c425477f8752072c6e5477b869615ba3b6d00b08e917de2888d32884f109c3b686090c1a17a406680c9089e3bf426087e1104217dc3c4476d884e183430785e9019a03243b6844f1dfa13043ed88190bee1e123b6c4270c1a0334064844f1dfa13041c782e91fbe17a440a87d70efe17de0ad8c608a1f11146f344278e72143c2138efd092617dc03480670042005422581270c2e31c45f6450f819a183406484271dfa130430485e90e7202ec034806710da3ef408d844717da208464f8f0522120712213c60d0c1e18242fb84270eda22b440182850e7222e4436806d00d6008400a81271042143c44281730f11143e08d849521b60fd464d8ca50a1e1ba23b6c5f708861ce430b84270c121834307877b0eda1f3c405880f0e961bac88390db10e5203e2fb84430c2e1d2c37585dd10b6220408d90390fea21dc17688549017109c2ee8173090a2e4c40e47cf8042005409480c9017607143c7c29d0f211dee4328d9910fa20640b987848edb17dc22187390c2e)))) (q (q (ReplayFast.packedGroup 6 0x352e1ce8d4a9df330fc77c80f1063e30b45e991b3829631028d4c39f187d466e0769181985a454619381411881441e0468771187a311419d8c3f065239fc61d50c980ce03bc06a50a38106093433a506d87320e741cf8c3d1886311c046915c9c4b092c7128c329cff0cd478a80e307320cf46208e7f0dca1b2c40a501783b2074473c4fff859e30d27e8cda318520cd461c83a91cfa1b3c6d580ed1c723554617801b1fa2096410385591faf354461a4fd1970630c412985110396080c61a829105aa30dc12d8faf83423ffa7d4c2d518693bb616c8c3890ab0cf4620455581c201da19fcc35067e31041998c391c7230bc022855504ba0b641cd806517060b547ff819d033e30ac614808101fe0c1c36486c10c9621540e68dff987a1c8e2b58c328aab0cfc620833318720b6462385091bb216dc3678e390e4646bc2aa86111bfe30d219fc53f060a0f0c221833f009a355a74ec33d18891a9612782210d4a163a73bc0831fad398e0d18c429b5f36bc6198e771ba936be1dd81af00ce3aec0768c2d0316398a1f7c3231875000628583ef000200246d74e65810a0e643384e63886230a2721cb830c5538a66f48c3480e30ea428881cf0106094c0318dcb061e1b2436580711bd219d2038c0df00e230b47d480f91c8537a63e98c2b0312064c6168d0b9cae30da3e8c7d1188a32b61088e39185d1f461948c3b066a30e4041825300c614441d482d91b4630b43e88c3706760c3c7148c3e8a3f1dc42db8c3f04b61cfa28cc51f0a31329e224844b165d2fe666f8bf9028632b2636c1430292052c6364bb39dda37a47d14bb1994a342a21ac4350be12eb608d88da97131214864492389220e2a330c661194e0dc461f466186e60db461e43d581c2399475a409384e6024c7e886610c4e17cc139858105322e741ea8fef06660cf47d28e3b067238f480a8bad23363d145d58bbd072a13f4108837313490f5613985f305320f541edc59f17190f561ea83da8cc3024c1ea85f504e63f4439286608d430b646ec466184e617cc14c8b8d01263f442c08139172219840a38fee8cc306c431384291cc60ce471e833323362f042728b89177a06141ca8373098e248a1edc5f50e4904a61cd9016812717cc13982a1012608e41ea85f504ea09b41398661025246043508bb1010e017c0348e41033e0e5c7d781c307b605bc8d48bbd172a0b2c07080fd236904a60bb81288cc3024c1ea85f504e62e7487681452301024e5d980e10b02024c01b85f304e60a845d6808f0cd2198403b8215041e2f0c5d58dcf8ab2428a5d9c093006e17cc13982a1175a2ef406c85cb178608548ba8fe10cbd1a8609d8b90812741b41398bad0d4241b488382371b9e3d0c74e83d504ea09b413985b522a2024c1b9919a812703842f985f5012619bc1508ee91765454607085f30bea0164181836b012619bc150913b17674604373813b079a2e441cb8e408d4341b413986a1175b17cc8a846a1a20e00d411b85df0b02447c2b88f3d0b8617145d68bcd1766073c125821304421a848ba4129809e04a2371c6e30daa0d4a8a8c2991711441e1399014a0db09cc11f90158be641b274ec273202a3a7275ac36d1d6940561ea82730be641b42fa81451dd2460274ec5f305422e721f7c253042619c21eac5f304e60a841f79107003200840138275202a387c74e80e101be03645de8b9d17120f540bb80aa9d3b008401390151c3e0fbc0808b91220e407c5d0803704ea09cc74e813f17393a761cb85b51d62071c5c484c307b6023c5de8e9d0cdd4056883901f174200dc1f7810117220084013802d0bea09b4068813f024a2e747948177176a2e246df80d9011e2eac334820f05221a4480a43efa20e09cc2f982a1230245445df91b3177a038402f80f90042009c31385dd04ea09b409d814517222e740848e41033e2e541cb8faf0386135c1f7818304722ec416591b59b762ed28d9c2730be60a8409d814517222e748d8c19f1bb93fbe2f98feea30317cc1508b8ca2a3441c13991508c8f0b7432351518be60a840a48b8ca20f006413a82731aaa3f42851c20d1e7a091a7e8c5f305422dfa7a2c5f31c170a645e14dcf806200747a24c138b2a304a600c8a519de341c1078c16914b2294109821118012296672821518152116810825f223d20ee15681a7054d207e08d89328f7313048a780d48f6b15e48a6437d86fa11ac88344d58af23f4474985972302421c2e684d500451e661fc90a28f2b031405c82808ef302340458e7089a30f1c26847718f6a1e5404380890ef205f43b847798f2a009c00b87988ee31de413987708f6b1ee43da854d0f2a373c3c147999b9e048a3cac795107621143dc85530f311e5641d87b50f2a06fc3dc854d0f051ed63da88a48f2b20ec705881f0f72154c3ca4e0b818602e48d881c69077030c05c883b038e09cc3e0808b22a2430c15f85ed223e3d8241dce0b0f321ee42a8883a9c1706fc3dc876b0aa21e0a3dac7b50f73382c3dc51b185a6430a8a7c0c701860234044914e9f6315f47414e85811a022c7d845338bd217b429948b79d0a15ca3dcc7b90116229c2a2854f1162447c45b51af985e13f461c51738d121b5c1ab4f61818e0314046808b1ec138a63689172970f430c5c347458e8a38a47be51ad86060d0a8d5c40108f9468e018802f0515) (q (ReplayFast.packedGroup 6 0x72415cc24f044101ee283807b03b34084618407b80f62f4c283839b03a201940008511188e0efc12e8e6f186e076471080d5186602240e78ea7185507660348c29186a34fc8dc407b800203b461691071cfe30f41db8e19219230c412e8511188d00460008249219100366d58f9c8003004461f8001073a310c00681d917a500361858c3b1f7e004461f8001073a310c0d68c29034605046164001801a30b40008bd3057230dc0d5807b18510ae60008bd3001a30b41858c3b00f630a419381ad0b22310a03dc30b22a230ea000c00d185a00040408c2b034a4702000c011187e0744000807b1862061c15c8c45042614b433842b9861630ec1928526801b004461f81d1000201ec6188187001a06740d08bd3185630dc04082510ce2084c61a82b9188a34fc62341d181c2038c0e84001861630ec0088c3f00f630c40008bd301da30b4194831d064e311461c8c410a161324623849d061630ec0088c3f00f630c403181870e9e1c8c05b86d30dfa1b841e5836b087e117c25b849b18851c8e03d872318611d3e0088c3f187a198416d86e307950006000807b0a5a30c2000c527061630ec03d8c31030e0c9418c8c451872084c0008039188e219424ec083010a37fa185c07b18620c2c61481ab186e09440c381a5185602040088c3f033e30b407181ad1886018c6a585b5073602dc37e86750d96131c06880cf093a0c3479a862d0a0e16cc62343ef867a0ccc6228e6118710c2e0088c3f061630b4071839b00f630c40318187195a30dc0d38c2b01021d3c707874f002230fc1858c2d195a30dc0d78c43098e0e6c071813f17a60fbc620807b1862094c1258c4718660ccc1868c390d961b941e5856b0cc11d3e1858c2d027e2f4c1f78c4100f61d3c6184cad802230fc1858c2d0736038c09f8bd307de310403d8c3104a200243a7c50d1d390c2e0088c3f073601ec1858c3087df004461f839b00f630c40a08c2d061700340ce81a117a630ac61b80e10e9d004603d8c3100222f4c6dc8c45195a00445e980ed185a3734620830b028230a2185c01117a60c2c6dc8c4500f630c40d58e39186e30bc12881cb07de07f26e6c01106722f4a185c6970da236e4622801117a601ec6188323065e30ec61c850d06150fbe28683ee9b73004419d8bd28a5f0c8461d40118022311419b852683ff08dc6dc401180f630c4776852f01be30b40cf8c29034230dc7318291042614346e6801103fd14be776807b1862084c0c3852f18761434005852d84a214b461b472384961c8a000c21304a60002776c1d918860e9c731cc3b0a5f0c7c29341d9835a068c0ec452d834206ac0ecd1c11859074661680ed17a501ee0e8807b17a507460e880cf17060ae42938c47041614bc7d341d180f6074462382b917a507460678dbf017a006c6aa8bd303b230b40e88e6283b346fc61441d183a230bc01b81d91866020c7768187017a30b40d08c37186a09342968c3f01c20e74432407b819e36fc05e807a9ddb02f40678dbf003607446aa8bd30572311c6178215238a31122c8c0bd019e149c5e98d55003616446df8c308b2331042938bd301da30b40a08c29034a30ac0be80bd1aaa012c617804d04a2164462291af042223226a7c81d093a1bf4366459182962f4c19a8c3906520cec61d8c3f01c63f9a15cc2b90a4f3104787814b033e30b215cc2b90b2230b215cc2b9188a033c5c1813f1852353c618820b1b7e149c21281da9a9f353c15c8c45027e30a41928c3b01be061c02f81ab186e09540d28c2b010219d43658fd106623bb41874fd18a223f422c8cd4f05723114067819f033a06846148c2b186e164461a8c310e9e03847ec8c3e9fa30c9461d42b99fa230b40cf82b91e1d3f460a582b91881353e1d58729188606b478742b98e5214fc2c280cf057230c42c88c291b7e082c0ee842b20f51ca61d4839f18760c7c61f42b98a16084c1298187057230a40cf8c2d01be000215cc253027e30b40d181a1188630dc14882010d261ae415c4591827e30b40d18c43075630d40968f0f00c216440708c3f238e353c39486cb061a0c7c61d4591834230dc12a81a3188618bc1d5819d185602040c380cf0cf61aec8e48fd10b21472606785b51aa1353e0d08c3704aa068c621862f075602f406791c70b2216d46a751c7819e3f428e2c0bd0a463a4473cc20d1cf1126611b827c879f094c109839707760ebc1da8591188630fc61e80e11cca12641e751c3876e310a7e8c50704153e0e2aa82151c83369c6174da381e639025d9c39905b60d4a2abc32918890cfe1cd80fb8dca1b2c73e40ed9f4a003661880fb188a03b40068c471c723554617804d042246bc2ab85b722ce07ee1918c3e801b30c403380fb188a1dc412e80ed1b4630a47d482810b8a30fc19f8c3b077a003479490c9186630dc0ce81cf05222ecc61540fb865230ec7e88c471a7e30d2006c3bd01da019c0458f8304c630dc06a8e4104a2068c0ce8c2918860a4407d8f5d0d0236ac00681cb03f6084461a8d3f18893efe1938c40801b38ec6174009832e018414880070cea371c348800d0405001e00380091f7d3e8e124825904b630c461b81cf0522080c33f8fa2a38304fc61451bf827e2f4a8dec0ef23772f4c07991b9827e30b28dbc2cf0fbd46d609f813718513b1e0cc8195031e30a46158ec71859) (ReplayFast.packedGroup 6 0x30c405a8027004200041eb80d501ae002c61d83a5187a0894086810b170639dc619856d0869002e2028c47044a009c010800107ae035406b81131862042461580b50a220ea42198c2d0312002a219c0d701da1c345e943a5880a311c1d28027004200041eb80d501ae044c6188063021230ac040810b016a03e42198c3b085e127c6214433880a311c0898c310a2218e2202c43307ae11f42d98001080a30dc01380211afa0b2a23ecb8300020424085810d080a30dc23e8c3d0a0e14ac31c8c3a88fb159c2b5847d0be118e61128027004200041eb80d501ae044c6188109185602d41d0800b031230b40768e6b17a5127e0ca80b70d0e3df2219c027004200041eb80d501ae101461b81131862018c0848c2b0102043408580b5170618b431c863b0be2310c0ca8567187a0e8c23080b70dfa127a112c02700420f5c2028c37022630c42198c450cc230ec194832517a6310479482248cc3009c010800107ae035406b8405186e044c6188063021230ac04080b50cc2311c28883a91e5230b40c48c350cf20b3c37f911d0d3f18b42c94661804e044c61883d7086631142028c37021a042c5c185190cc230cc34f85c30b651a7e085810d0d991986084810b021a0f5c0138021000203545c1811318621d3c06b8405186e018c6158081016a03e410f847d0be2198431d8c43032a02dc3438f7d0ace30f2330c001201111f631c900887af19840608405186e044c6188109021a07443718c3f07620eb423e869f0eae2f4c06f8c2d07ae3aca3abcc2b03a230fc1d68c3d0762310c23083af188e1d5c19d85368eaf30c40e88c3f075e30ec28889bc8d3f1cac34f8bd28e57084c61a8ecb1889198671483970182101461b81131862018c0848c2b010202d433c867b0dfe1b5c3958c470cc20ed461d85110b1e16d47ff82808cc304246158081016a0e5c0898c3100c619ec36b872b080a30dc61e8c47072e020405a80630cf61b5c33a86cb0cc2118462183bb1e6e30ea330c39706ae0b7416d8c3b18720c7418c866117a51cae1cb83bd077e0ee461d8c43187a11843ab42219bae0882219c001042643245e94405880a1cac37181091856044c618810b021a1d3c0318b83086617c42b488648e57101437181091856044c618810b021a1d3c395868701f2310c6568f7d187932b661580630ad621968978c328e9f2e0c3a78c43074e0e8c61d8c3d0ace10d23a7cb83086230ec3a783a118791d3e2b384330be11cae20286e3021230ac0c981131862018c04080b50042009c00080b7072e03543958c430e9e0e6c2188c3a8e9f10140848c2b0326020405a81131862018c37180b7004e0084000839701aa1cac6218e35187d1cae1ce83a71df230ea371c021004e000406b81d101aa0ecc61f4405821230ac0c98113186202d407c8021004e0004623840501ae074406a8c3f075e0ec461d8c430a2218bc371872b1e211b8e0e88c3f0762310c1d68c3d08c21a1c0a84405988e04246158193022630c40318081016a0d5405b86750dfa1b2c2028f35187510160848c2b032600840138001086210ac6218c410c5e1d54797845f08c230fc61e8e15087d0d56085810907560ea4621842f187502d6124802d1b7e02d2089c02d1b7d02d6618824b1866094461b874f054a00bc0138021003243041298c47005a2e0c2b480b5188610148218433022502d6618824b1866094c623856b187a094461b874f054a30ac000802704921b8c8648bd300423ca461686e1187e02d407c84611efa1a2436b835706aa0b7478a8c3b063246ca3a7cc310002009c12486e304a230dc01080d5049630cc0168d7704e20b22371cc3104a230dc12480010dc60b341298c47077230f41de8c3b05ba0efc621824b1866094461b80b501f20a94615846122e63df2371c2530b56311a370c253188e00041d98e248d9b18e485946bb8c7a17942b74697a10e0a7a330cc41029630d472b8c2c8b43017c262839d03a21b4c370875d0b420dac21f845f21fd0f3e1cf83c3187a19842d082db0dc507f62858253042607f434b86e70d760f3a2c5c39f07520e9461f8c3b187a023439f449b873e095433a433f986e065c6f48c28844b052c61641ff84ae07fa0b5c4c7031e30ec1cd816b1a9e0cfc2c3875882d7131c0c7849318760b641cd81d100020c3c36686cb0dfa1b943ac85b7188a0cf46a7849b0b1618bc22f82251fce30dc0418c2b186610e4152816a868730e461d82d90736019404681d100020edc1a18c470e9e30b4432806701de432470c8e2104b630c46198c370a2206348b190a290cb1d3c61683c317a61c8c1a0474f8786000407680f30682135c7d481c686870edc1e1800104ba43241a183410b861d3c7eb8c2c8e9f00041db825d21922f4c391c13f085230a22d0c1d1078630f43308399079516460a58bd28aaf0ef4000825d21921dc42ab452d84d203b46168067000203bc167910705020b2c2d080d48a4f09746f044dd848213740e3430b8b0a0c1429b85cb186a354479282572321093e76383a9049e020c18585270a220762293c083049e0ea403281d11c1d0c2e03281d10cf61b44283830c844b074403280ed066a30b461c818f1ba5081e12c827d076e01ec61e8e110d92375c1038c33049e0892103c259076e30f470886c91bae081c11d9184840f083410381c99866))) (q (q (ReplayFast.packedGroup 6 0x4461d8191188a16dc0e880ed185a0ccc61c813302d61b2c62186e5068607ea094c0111876064462285b703a20ea40768c2d02521b94112c6cb0619080e8e18c3c83f73ad461e401180220c540088191188a0ebc61f85b701da30b41dd8c43098e07ec5af832709cd07ee2c2801103220ebc61f80ed185a0eec62184c703f642142c08a2e83f72e9c272401183f606446228771002203b46168067000203bc71090c91c3230cc12d8c310106073c3e88c3700c630a40c68323052230fc10181d10d22126a0fdc191188a1dc400081fb186203bc70c41fb844a310c0768c2d031e0eac0c88c450ee20044033800101de38846198e7703a207ea112c191188a1dc400880ed185a000411280b3031a30dc28f8dae844b064462287710022019c00080ef1c424324619825b186e0894148800d185108966ea86930d720ada0c8c0ed185a0034614814110a906261dc825d219104ce1cd8e5e822730cc0c690a28223099c2918f8e821f311461a8d3f185a0cdc620833b0b2102d67d48c2c81632f4c005800d800e000409b400b81be30b40e88c3f000230d416a8ddd1e1d002607b8526800f2e0c017818918760644615810f0222001c1cb83a9074e0e841cd8c47188630f461f847106d2159c2f8863707ba385a003c009188e001c6218021004e002c8ae8c2c801700340048c47093a001c6218225022630c40c48c3b001630a403080b5031604fc33a8bd302821b2c11a4009801630a400c8009185a04fc5908bd2801300340038c43001630a40898c31044a02d40c48c3b0a22002461b82d301e60a0479a85b51f7900360898c31031230ec0058c29016a00341578c470a22002412d8c36801b034c0898c31000e310c0c48c3b001630a407c80b103a230fc1d2825d04ae04cc6238c330d02144400642af822630c40058c29016a03e41348263186e30cc0cb82911c5d089601080270002035c0e880d5076230fa003c007022630c2003c00b1852001c1488355186d001e0c48c3b055e311c288830b001630a40cc80b501f208940038dc686ab062461d82af188e14441858493000230d4167869705950c2e0058c2901f2095c12d8c33186e0a441aa8f5c855f002c6148199032230ac05a80f900020974371849d1b8e0abc1488c2d186e0b4c07982c902ae070a157c25d0dc6002c6148199016a03e46e3813f20b20a445e9852d186d08d61f78c4083230c2c623800b18520084013800104ba1b8c157830b188e002c61481910102062461d8061016a0e5c1dc867b187a1b4411a430b8616062461d8113186214440058c2904ae3e8c619430b831230ec0898c310a2203e4010802700020c2c06b81d101aa30fc1d883ad18861d1461e430b801630a40898c31061630d41488c37031230ec1d48191016a020403086790dfe144400082cf0d3e0b2a1ebce1118790c2e0c48c3b0752002c6148191016a0204030867b0da219e46d581131862144473a8202844b062461d800b185203e401080270002035c0e880d5187e0ec41d68c431aca30f20c4c225001630a4098800b185208940898c31186a0a4461b830b17a60f5c0c4850700c202d401780190042009c0008b8304b61cfc1678c3f05960b240e8862d0c1643042028213188a146c29085f1188e044461580810cf21bfc2c94405804e002c6148225052230dc05a81890a0e0f5c1858bd304b6000461a82cf0e7e30fc0e88e77186636a461580810ce10f5e20283d7186d1016112800b185200b4148820518610f5e1eb8bd3072e002c6148021004e00048cd80d504d2311c19191a887af0e5c112800b18520084013802d00023c3c09f8729185a311c2988c31052230dc13480f301a90e960058c290042009c0008e8701ee30dc70c829118610c2e005830b185106260058c2903120c2c5e94189844a002c614813f186a30b40c48c310522342a112c00b185202d407c8225072e0eec1da83af188630f461f8199010a07446e34225801630a4010830b17a63c3c09f831f185a30fc8368224861703b48c04225801630a403080b501f20c2c12d8257186e30cc0cb8083044a19d40e88c3f063e0c8c7878bd286ab19fc7ce430b801630a4010802700020abe06a90c92375044e12c8112844b19f40994189805a0822005c00b031209746234221838e30b20c4c189001604246158081021a042c05a8b8304ae09646198c3104421a3c11285071baa1f445e98213188a0abc2928c3a855f30c403183a90ce6074406f8c3f061630b2112c2210d1e002c12c8c3100c6042461582571866073c0c48081016a0d54339822518763ecc3e8807517a5089600582591862018c0c481091856020405a822106aa19cc0e88c3f04b630dc12b810b055e161421786450642310c622862f0a162afa110c00b04ae30cc12c8c31039e02d411041898016034c0848c2b0042009c0c48193185a3ca461b400b804e0f5c0058da31859002e2028c470002162c0848c2b0312002c2028c47004e008400083d701aa035c0898c3100c6020405a86790dfe08942c9400b801630ec2028c47022630c40848c2b0102042c05a850b188a10ac217831b06420ca46208c43187230fc2d08bd2844b04246158189010202d4013802100020f5c06a80d7022630c4031867b0dce002c61d8405188e042c112850b0b0e3114217832118861d6461f42258226) (ReplayFast.packedGroup 6 0x445e98001187e07441cd8007187a384436586e500e230cc0458e211c3230c405881910b6a170c1e68c471e2a094c0998e01041e30ba058c069185200445e980b11ace09440ec40b18316065c0584071987601dc0088bd3187e001c61e8071022230c412581291ace38a46144111843e001c001800b188a000428e81110aed01c60038c3d187630fc001800b188a00040388c3104b2392c7c7407180ee00445e98e110d92375c0058c45039e05ac15c8c46800f30ec61f839b00222f4c0e8800300ee017c0388007032230cc1408c3504b630dc19f8225214506460008fcf1c4104a61cd801117a6074402f8c35059e30dc19f829121461a447ce40078022001c5e940ed84ae1262038c0030002023470c8c31187e30ec0058c4500222f4c2e18c4704a604cc1078c2f00e209cc0f58d7c80e3002c62285c3188e30fc2e38b830c5600445e982530266083c61780371866093c6218c3500020df461c82d900e23c3c2698723044100de12b8cdc800730ec03b800b188a034c0018629006e03b40b58e090502311c61f85b50252373c6184129872e00445e982530266083c61782371866073c35240ed806e0e5c03b800b00222f4c0768c311f5230b406f8191187e072462383bf077204a46218c3d0d96021479981d99ffe30da0e4c01117a6094c099820f185e30d411b82cf18660cfc1278d67040506460088bd31f5230b406f839701a60334063805f0002043c71a83ad0dc2311c6218c3d031e021433a86cb1e7104ce0088bd303a21c32094c01117a6043c1dc83d7187d03b601b8629016b097c6d38246806f00445e99149000f001c0008c3505aa04a2001c00b01a631145c180031fca00445e98e43048230bc1078c31202e0812001c00b00ee30ec622801117a62e0c05a8c3f00063a441dc8c3d1c221b443318555006e3a3c6174003872e30ec0088bd300ee02d461f81d10c92000c5c18c471f6630c40768c3d076e310c1278fad186503b61cb8c3b00ee00445e980b5187e07440018649188e3ecc618800b188a2e0c1a583c11f9a081a05ac00b00ee0e5c622810f075a311c61e80ed186202d461781ff0e7630ca076c2dd061e1b246eb820504be072205ac2dd0efd02c60768c3680ef02c4618800b188a01dc0b58c470a2202d461d4129a36a30b205ac0b11862002c622807702d6311c129800100da0c841928c3f0266388405a8c331886020c094416b8b86194a05ac01117a610c47874077816230c40058c4500ee170c05a413387760ed46218c3d010a04a203bc0b11862002c62280771d2202d662385111876002c622801117a60c9403dcc41029602d203bc0b11862002c622801117a6017c000826b026630fc0e88077187601b418d8c39007201ec61980830496073c0948c4307760354044808d185630f4218839905b61d1c6144129863630e41928c4100222f4c76385a080f701b400083131c4101de00580b1186204cc61f81d1188a00445e98511073601ec623816b186615ac11b8c3d185e083c01b8077025219720b5cc4303a200445e9805f0106092c0e78fff186e066c1114133988a043c62385110a5d02c628390208017002c28380b103b104a636388148163002c3b880010a1614346238c3b04ba389a005c01117a602c40358c3104261eb461a80b1001601b4035853f0a6e032c00091b7059e0b2c7c58280801700445e9806b1862084c0368c3b00d2002c0038001186e09447878e6b073646d461a8c3f185a0b546ee40b180222f4c0588213042a390461840b18252311c0088bd3000204cc0588c30826705ac3b8801117a6001c0008e19062a30ec6d38c2f026606420b5c16b03b106460088bd3006e0e5c716416b8252311c0088bd3000202c6129816b1c4230cc0588dd51b7a19740c88c3b075239aa0c8c01117a601dc01c800d18720c64787416b84a61dc40088bd30002034c1cb816b1cd630ec39f83bb076a30fc6218c3d0b6e39940fe81950336073c6158c3718660a9478f81cb185d05ae00880b0826704dc00541298ee200445e980010012097461f80d503a20e5c1de83b9077e30ec61e8c431c220214365813302d63b4c01b8c2f1e7a30c42d5812882d700445e98213042a30c479e8c2e826700043b88009187e00445e983b9187a0ef461d8e110da2198c3658085077e310c1cb81d104ba16bc0948c311f0600445e980371c8104a60088bd3000e00047998c37236a0b2c076c2d318590046076850701de0042076c0ef025230ec0c88c45026630c42868011825230ec0088c47032231143b880ed185a019c000800904ba062461f80d5187a07441cd83bf05ba310c18784c70d961b941e58f15009b01346aa413380223c1462341298022155c623401181de064462280110a1230ec1918c3f0a1630c43b880ed185a000418e83271872310426483cf076a3862008c191188a00440948c3f065e04cc618816b185e08448b3416b825230fc0088c3b07520644622832f18720b6418786cf1b5604cc618825303f603c43b88067000205ac6198dd50fa230d46148291186e096c16780d507b2406a0fdc0f103223114033800104023e741088c33185e05ae7108257046e0f6413e4133a04200440c885850a6e369c2c28191002214dc12f8129187e0cbc617801118760ea461c82d9061e1b246eb8c33039a0ae2094c1291882)) (q (ReplayFast.packedGroup 6 0xc42580cb10821b8c41e8649108e1e5c41b8dad1bc51b8e2ac8cb48a77110c06588410006212c87b8453089e211c39c882b0a761bbc3a986170c3217ec29f8cb5107914ee001884b111a436c41844dd89563bf2065c0cb0b6a308a001c6e30dfa000c03680691dfa14ec24984dd0f091bf637182a108ba01b40348efd0a76124c26e884722a643e429f849f1079137626e905b10791376036806b1fba14f429f84dc8dcb13b42a084fe8dc7210487b829a8c930fa4033855d08ba1922370c1bb225914e611982ac86ff15f41bf8c60846b0afc86182348a6717b42f485ef0a7243ac2994423891e108a148c29122b63afa36ec6250b991b5e044902a8d9f18f416646cd80fe0214626446d88da0edc17143a987520c32184c06507520c2235cc409080e00ca352caf7222a2c02271c03b1ddd10c632084e308621382351c07707723bca34fc57d09f608ac2b8469790323b5475b469381161b7226ac55d09a91a4615f82a68d1f1a3c467854311951a3e2a2855112b11a265bc8b7b0a822dca340c63f22ba19021d0c3a11c46205233fc2ed2102072233ec3c70b7919e62ca90888a5f15642974671888a361a335c5a51d9d19862fd854b0c29194e1dc83688ca316a4767464980da0d1a322c3f910ad18e63758d868c3f161c0fd45c7951a111454745bf88922c1a126c251049a33da2dcc4270fe516be2cb909e87ab13cc1ea443181ea10c22d0c5f50f310d761ae90788a5f14bc6cf43a1874232c22cec36d1765080624482008a6b08e48634189811a062227bc4f30a6908be27b822e8b3700d48ba4591875a206a015c579101d007e015801e838312240e0421582ee08522c5c60d234d15b62bc91768aaf01fc62545559b2a44f2298d0d1220914be65a859c8a5b04f45ff401f802e007a295c4bb21250f8604c83e081cf039c76c452980aa363a293c123024a015c1c74525891213a2291c19b0c5e3d52132c2650415148617684452315118e265846307860d2c491451fa07a186228ec5811d5111be2f785e7216211bc6b4421b8a9607e410d451b8ab6187a26ec5852059134e3de843c893f161c3b1904a893b122c45782288933122c6bf448d87ea361c232811521f911f62c38d36886b122c8d0443389da144a218c3b3006d10be244908c880b0fbc06a84bb22e10fbe25c8e9687af12dc5c443d58b4a3b3c2bb857d0edd0a2e085828a84c715d42b782630b650f3e39985b88783161c08741c781e6071a1d7c43d02023a6a0f1c23303c50e966698cb3027e302a1d1c1e51bc50d5687c896e846b0afc11a90b0867f111c19f43518802315a1a1c7370e26144a1a0c6af051d0cfe4b3833f0ab6286c50e89db09da180c0fc81e91e9e0a1438787190d621abc14a813d051d0cfe2618bb0861f0c1421e430b89d6173c7af85708573112c6c841ff80ca07fa15bce591ce10abe2df862a8523456c8c38f0084cf148c782424f8c1612bc2d7863c846b0b5c8ae863e844b30741b78c1a815f039c0574223887e0d04110c3ad06d1087e1d18eea842b039c109c04f015508462cb8ebe840f129c5c442038af63a32100c5dd1aa507fe35083a90ca107f62be822d048d07ee1e385b883e71c443548f850a0107ae2cb863e83b316543c441d18b3639ea0e4c2ed09fd066608a848c832300bc00e81228317046c49a4133948228c41e38a12825311248ce4113811a0edc7904111982a0444639814917e504460a1813d17d1043e2a084ed18e102ce65c8bf8816346442c285ba80f7177431540778afa08b42ba407186c23a6201cc583227d00de1348f26800b0e7406e836f08c2054434486870dae19ac1a88005012100460d39154801b16cc1dc8574801715ec7674001801a30a48de8000800f02fc6df400388ae0a82000c00b188a000c0008c310a524082000c007187e000c036800100e200441cf8399188e30f412e808d01a900460388c35000601b40058c4500020044623825d02d603543ba82cf2185004601b8c330496001c61f81d100222f4c02f8077039e00e203bc0371866073c61a807700163114059833f04b60b3c0b58281188e16d43524071806e30cc0e7824b00222f4c61a8007187e0744001805f072e0eec1de8c43188e00e46f48199185100e604186790d460ae201bc01117a600e461a820f185e001c61f81d1000601b402f80011c4203b401b83bb076a0ef42da82d5059e310c61e8c47185a30dc0428253031a352a01cc007187e0744001806d00ee000461a80711c4200e41cb83bb076a0ef46178c43187a311c0e580851f6a094c6d580b103e501c661a8007187e0744001806d00ee002c622801117a6017c0008c330106092c6ea86911b5601ec03880d5072e0eec33c8c43016337a47d08c2880e3023403887b080f730cc04181d100222f4c02f825d04b6311c61b833f093501c628d85210aed00e60038c3f000601b40088bd3000238840768e01076a16d461c8c3d00720f52003c00b188a0c84001c00b188a000c003801117a60cdc03d40078016311400185cb000e3b7c61840079876002c62280030b960cb461c82d9021e311c1d4807700222f4c02f830f000e1b2c3958071050230dc616825701be044a038c00b000631142e5801117a600045c1820f04f6137461740078752372c3bf81cf185e07fc6194003800630ec03b800b188a) (ReplayFast.packedGroup 6 0xdfa336cc65006a036433647cf835611023c7c0e905011db608d8f808d2709dc34942918b160a42349c71f0f1e4432237c46f0ed917de24585f68007000c34946d780061b5a3e5c00322bd1ae600186b8846b000c11a4431800610c2294c0030a511a060018680893b000c24e44058006101215bc003056d044e00181128f7f000c7cb44f5800613d20e8c00303a10a4600182908f77000c6e447b98006225a004c003001100de00180368f6f000c8cc435980060d623d9c0030f711ec6001919e8f5b000c82147a7800646923cfc00322e10ff600183fc8f33000c866479780063db23c9c00322d11e46001915a8f1f000c7804785800645723bfc00321c1047e001811e8ee7000c744476f8006450a3b4c00322151d8e0018e148ec3000c860475780063aea3a7c0031e2d1d360018f288e8f000c70f474580063b7239dc0031dfd1ce60018e328e57000c6ae47298006391a391c0031c691c7e0018d7c8e1b000c6af40d5800603521f5c00307d500ce00180328e0f165c11680b30c791bf62458b928c9304c47794607894a315a2fbc0032235158e25a9087090a222c2b18e6887ff15341ff45d18baa07222e0c5831cd115de1768cc90e0a1cd423390e903f514f617685210b9e17447b384fe8a1f323480844dd83d21514671449f812644a222ac0a71d86060c1a59096884f124464d43e78b06029c12341e184c207841f38f3e84f309e4074818081673a54059802a8813000c2bc85970b9a3a4c35d856f1d0e17940f543ff991a413a1f3c5e705c611b474b42a589e616942bb41618c163e5204cc0031e16058462b83610af20a9415b85731aba0f9c04c8fe2869b08b485280768573000c0ad8f4b06ce4312112c5f7172d07d60fa82a51e1507de1df8e4e83eb15ec1b080710ae613cc737416b98ae1c242f5816789060d84038816708f1033623f84a50bd6179423a85670199058e2f8813180063962097c5a50f110336252863c8193407439a40bb858a3742059c4f91a6501d600182bf218608d485d85e91e4608c434840738906386a036c48306c215ec62b84791a8610240b140698b4a3e22033d159030900960ce816d0385008e1698fae804303cc8124015844a2f62001c023004a01b4034915308aa182426e8efd087a124c1f980030ab61e4c3d687bb21ee1ecc3d3904b09da1c7c3b0400380e6000c00a802500421efc093802308aa3edc03480670c0e170444e811b03d22f946378143191501ce00180250046115477e849322a614fc26e81f9100a43dc24f880080070054001802500421efc093802308aa01a4033864917e23e445fa402380460092035c54118e900960598025004200540b58126804b000c012829d0f2206fc0354025853a1ce401287b7089601cc227879f00da01a43c881b10f2617f46a3850f0e96124c375873a80e7000c034806702220b545f6406b804a1da202ec46703f6124c86e4025853a02cc21382b90e72033406480bb00d601a4033805d004a008400a8891024e1e440e28171092212141b483ff100621b442c888502362fa46478c73193a01d403981f703ea04bc098834c87ff0334012836900d2019c00a80211122049c08884430f2206c4001806d0a7a0ffc3a587530dd61c2c266849308820fcc84d88510f96134413988688a7b01a4033811108861e440d887ef0fe2046c7848c9d18ee118426642b9857202cc0b542b981661f3c059873900061bf40d882b90a7a1c3415f907f0fde200c24984450a1e13342fd87070ff61d346cf86190aa62002386c1b10e721c8c24987ef10061c34402472383621ce40b987ef100620143f885f9092a143a29ec53d05721bf40d880b30e72000c39485fd1a8e112c3a9870b0e46143c249817320fe1dca391c00310e60afc391472990da1cac45c453d85721bf40d880b30e721d1443684470a7a05cc44287290e6114f6300862d0e72033406484930982133443f815b0e060ac469882a90c62178c2f6853d116a3f4c3f0474581661ce437e8d4708961d4c385874503621f5c39c474581661ce437e81b10572112c6a387530e161cc43a586eb00da01a40b9885b0e771cec1f9909a8e1b17e428742b990421c3437e81b101661ce4225874510e60ae43a9870b099a1d14386874710e51d16059873910421c3437e81b100da01a43a788050bf2143c24984950e8a1fc23a7c0b30e72208438686fd036217f428788270e8f02cc39c849300da01a424a88110e8b100439dc42708811cce0fc85491ff51c3637e80b30e721c34436872b8006111c0d8860d111a2214169864109261334394c7050dd6436a386c0030dfa02cc16a870c8e471834405470d800606c439c870d0fde112c1ff87530e161834266849305a61902386c739088a000c0d8806b00ce109c7db88a505a6186432087db0ea51bf60108015024e1e3a371c57d0ae1188e2fa84870f5d02ce14e80b28a7b01b403585850b0e14f445640b388a6000c00a806900ce04440108623016519260358bf11931188e0df81228b731204633453b88be0da20b5c44f0b71032e20c913a80073f3c065883d0ab23edc001806b00ce30043cb40cb800601b403580cb1f6e05ac6748ce50a2233c20b5cdad0f2d032e3f580cb000602ec035879702d63dd2065c8470006157431187848007000c29d80cb1082109c6c082988007))))) (q (q (q (ReplayFast.packedGroup 6 0x29e4309874b0e221bac45c879b1992287245cca251bee286a386c579174a0ba453c88b90e1a206c620cca71f1a04a2386c7c10c220a742008e4911aa32dc1eb88550bba2efc09b832b06620c6438684409173392489d82e91172310462248b9880232dc0b988b9172d3116308829d14f22084621ce4922760ba4309874b0e2231141988c431941311664f8c439f261e6c40f4ba587d211fc5d24c4194f2206c69d8c41088a236a620c77d0a0a23823bdc5850ef5251e2228946987f0d942b74be987ae12145f4879280bb182c02e483d853a20f261ec4b520fd30ee6cc890298730afc1084c37853a300261ac44911b530464de805303f92fae6488beb041e320a2cacc1119cd15b62ac880e8a6f165488f856d04be10fc29b446d888a286a152c06908da0a9227bc53f09ee3f12619c35b01a930ae4b2897103f625aa383c22d18561c1a58ac5ad0b560352446c98d130a26244c3888d1305265e382873500b90a0e028828292fb2cc42878b1092f325e44be49939332264c4cb853d132916c616085b0961b2c542238b0c87ab13cc2d283d523252a4e5578a93156e14f454f4c319192231c461853d118111ae305857d0b4a11ac335497f931e2b042a78ab888d711ac315497b9eb607ea18ac5a509e60c541db83d520b913a61f584e892f325e44bd89771f0e25fa617ca090a1e285a0eec20904be077401549c1937e268c4d689c10a1d08861ee8220985b2cd41768b1482b3183c18b8158985316948c8806921ce089c6144bdd8ed2356a592cbdd164912961dc863c8167102405984a5185717940154c2989620b22611c5710ae613e41b44b8989762e221b1c363183b16ac2b74c1b937a013c0fe434986920c4c1f84c1582523f7c65346378c6e34cc2b74b5f83a215c2235c46b0c79196e1df82628c0f112c5af44a58af2165c2e6914b006208820b3c5fd0a1d02ce2cb80b30c79033625280cd0c0e059c84844979eee125c32d4c138b2a2ffe27990d883930bb483081c8840f081c06a4bf5854e20ec165456189f604c42b0808b17a52d1617c857b06be0f74491440782b61214203836708f515a606990728ac304c42b48561018a2fd2438c871168922362a6853c8d1322343444b1f8a0a22ac1768b1e97f318342d58f68911b22342a3854d16d9139e25681b909cd1f3e2f485ef035e1f3a5fac4f917a6358c2d94bf386be3a625f8c6eb1e992fa61b28ec497bb0bb45a24b3b8b762cea5edc5e90bde37ba5ecc43b064a11022d0ca790c29100e2799041080600ca286c4f30b41142e12d827c8287340c0a18cb28a131424285850d1a39142667e85091a110036006857097a715c42b9808d02612ece6989102907b0b5c6db825b10790d0e1a181fa974f121c22e915307f21ff430490af06360eba5c1c54109da19fa5bbcacb05da2b525b1c36d06e631aa5a1c44b08922b52522ca471492292c29e8a44960f175420945d18ba221f222acd871bee045422a4af78116021c123427f9a4a172c69040b98172031413f4abf85d204542114a8f80420f9a4e9cb09078e2cba25fc48b111512f625f84bc9117183444544a788fe129a218c60d08611f4615f87d08a7b111429e44e381ba138a0d9c0e3036520fe242883e86bb120c1ae47a781821e9a366c0810d99105e0bc841702491ede04387b6800b065400249bd8afa437a3d8c4530f6106ce0c781b291730edc7d547a7818e1e9a3ccd0c30f310c0e02b8302916b183c18b83f9089e3a6a162c2c7058a1d3a457c3170c1e0fe41d7841e915b06fc24591311d992276308829d08a6127244bc4590fdd115617484549123361c3988e5b1e81055605e8154911b2dc42a18b76850708fc141488b88a610c2362c4530d8921fe59d855113651b162558e9f05a2139a17ac40110fd004e00986c505e922165378551130121fe18b860f10fd1b3e1d883b30d9d21fe6f391aa90b3121c42c48738a9a2472436c44f083d21a625f8e3688f3057c43484790bde44aa434c15f08f514ce2f185328523162c14880bd0e3d21965a1844516c5216e24788598c1e0c5c22783f9075e1ff20acc3d70802056484c485794da11145324855817a148e060871e894f06e425343ab8756148a35cc29d04510e0e24c83831d99057635c815d1db5214607482129097027c1c8484780a201540c248458892112c59946178c2e1d2c37586a920aa0a3a420c0cf107b02f413e483784b203dc13e4831817e034c1f844a7894e13923b7c2fb0edd20ae23f862a90431a3c470454b9042152a2ccc5990e3d1a3e308868e8a9727342a58b6c904f15442a58a349043150c2a889d282ab06d424281551ef50f5e20083d6903704a42a18ca687db06ec0bf43d987b20fb406a48118b2a13cc77988d6901f15e42ca85cc9017024c6da4805a2fe1072401c5f9092a35ba352c54d0d4910c6255843090033664552447589460d9423a47fb877e1e4a27ac48f0ff9100e20184f48fe71e242d385a90ee6449c06a4645908a304a226c44d0c891fc61f185248fdf0a7424ec1bf1ea2127421a4455892211523f5c5a70b520352059c5970af202cc0f547e18bea123c5c941e18b2e1732059c1e1016510c6218863c820f041c29347db82a61e4a25ec4bd01a91f5e23083a08d030b4c3404015802a2f741b6837317b51f463e0879080cf019c0c1437f82b6) (q (ReplayFast.packedGroup 6 0x449413885e104d6081c2fc88011535081e7a8848b08ea081a207c2b902220bbe7a891250bc6177c17743f79bda1d2c1928a98857337b43a886570572086c1fb8905121619f447f43f784360ae408883f7081e11b611689bd1822306c00c801d0b7211942f6907518c10fde10d8ded0ea2195c088861111920fdc4a8446580ee1a8c1b4440f9bda1d4432b874b0e2230c40f48de30a0a103c176892907d2249a207c93512660fa611680b08573044410d83e90c460ae21f4c1110c46086c6f687510cae1d2c088861107d2103c46081e903e60fdc0c5440f8222086c1f48ded0ea2195c3a58611064a24d446183f7845a26f40fe829d0036011c10280b10abe3002192c71106490fa62fc89310f06366449d847f09421e1c0af826b1f350ae648388ff1bda1d2c388890b120222fc7a782ed05710e0e0f4916485df09c40fe86a30f6e0aca175c5f5056b123c3d742b3845a0d34155916f07721f6a13fc57d045a3bcc41d87eb0019086e139811083cf0ac40b3c58522dd04762c28f1282330bb4207850e8223044408c853f182604740acc54d224104764b68553146d046608c8111023a216c45d411d8222059c08c811d03ce07a44f285fd0c2a23a43a581f322ca0454174815883cf04440b38119023a079c308829d089607a42278cec83cf37b43a586a90e221df44ee850520de0ba408a88df02b3113c211411d947628346f687530e1628b44f888e108960564233811d146d056624984951d82289208cc38302ce046451d8a33142a14f4511411982ce044408c8158823b15642bc827f0a6d04666f6874b0ea61c2c38885f90c2204640d8829d17620474503814f83d2046c0f9411d8436286426881e9143e1564677411983ce37b43a587530e161bd437587110bf2053c10d8a0b0f8e1f140f48e45088a27a40f984ef09e2045408e81191f76193450486871121053e6f687491a621d2c37a87110bf228644ed87cd0f9207a472289eb03e614142ea84ef09e204540218fbb142e12546c58465056a053a10dc52105da1df428241e79bda1d2c388821a82b3329c4708ded0ea61c2c3a586eb0d52141c5168a1b13be1f6450687d5092e436c08d8c192136289483782ef05d60fdc0ac81e70c9e124c37f84671faa40b4159858e870725d46f6874b12da1c444b28967064b0bb42e842b98baa21f20b3c1670572184444b88e882cf0ae451d89e5142a288c22481668573044442c8111057206fc308829d05ae127415884430eb634d424985851b260fa441b9004857337b43a5871111c2086e80090130a090446308811104362dbc2bc8ea91041086e0888383043625d46f688bb0ea2195c3f08324843716541c1811114f217d4308829d04360ae4308846c8573123c273421b8a9623846f687530e161d2435887510d3628b44ef8a3508960a144f881f9052a0a4c15887fd02420ae45128731027e086a2caca3b03d2378c51f454b891e2382273c1e9090f378c471438382220e0c308889711750e0e3088111053a0e0c24385f508db2e4c2af81e919dd0e0e308889711c106ce1328c0082230444413896d02ab150c4b74111822229e40aa8d3b08da06cc3be81e9088a259a0d9c505115621946f6874b03e6103450e4155822229e430987510cae06cc4ba83250222152c53c8613036627044bc89750ea61c2c3a48d310c22055414e89691b1622cc398432592e225bc2c38c2a84ff056c83b8cb70926178c81f41b38222152c1c1861103660c940aa855f204209fa192ca790c261d2c3888a23174a28ec17684e6836704441c18611204206cc2af827fa17a3cec14e8d191a4a300469180ad064e319434b8d1a836704442a5902114f218442da8155174a0a7413f832519de30043458339036206ca192c5b52042184c3a8869b0b96170c19e8325036606c416985950d16085c6788ce90c5e14446b6897d16b11a2e30987530e161df4398881a83670b5c158875b112a33ac66581b30d161d6244ac6130e9234c43be916d1b16206e6178a2484ff33b4681827f228a45b405681f918c60dcc50741558af212148a7827702aa32dc38f81d10bbe30fa2a5c8210a9611b445d88db112a251a2a5ca790c261d2c388854b11c2236c17690011156249a273c1e911562c8a088ca790c22044414e881b037e122c1148a2b16de139c1f481af09c928ae114825b05621274221848b037e3d44309874b1172124c6c983e910820faa45cc6f50dd612367ea8a23091a28aa40dcc3508a6206a0dccb8705ae06e438f481b824a184414e8bad193d1e6e5d48baf041e2e02088c61102211c368d182e48b332f0c31541118f0e0a743e9811104520f5c8888db6822311fc250812508a6138421c83230221152e41086130e96311447044e78a7e1dc42bc859921050e0e273861116de0ba453c83830c2a1d2c388854b0f362e922a5c4e70c220e0c5b7855f1c920ba453c829d2276305469283330a961214869815b12c24084600454b8c220a745b78c4287070ba4229854b070641ac181454b8c222dbc53c8c4689cf15e438682e909ce31042a5881b1171310653c8c411749139e724913b07d2114c1c18c4b0a7e1dc4841827709ce0742625c611053a29e461a8c428f3711b43cd850503d225ba236c46d1459311e4709051188b1c448008504917336443a586eb1172150c2a8896e974b) (ReplayFast.packedGroup 6 0x111430c851f0e960ba437586f501d623741fa867108d206cc1a5866b11c503ae15f90c3090614ac2378d73072601cc25c80eb0bc6177485b80d487172354059811d1a5e23a42448e1b0bba178c2bd82bf1ad21a4485b90b10c7e06a42b5876917ba36741c5440fa2c212bc38f4199814a0bfc1c9411d8a96121c25380b30af637b43a48d310e961bd42fc8199023a3b4424a85850c6a0ac48b7890b0b0e2424279852f07ea3a04480411d9bda1d24698893f120604742f684f31dea42b449e411d823a3bca0ccc54b0a4202cc4638949033207a4207892e833337b43a58711118e25240f485050ba60ba40cc454b84e6121e25385210166121c47288dd1bda1d2469888df1da2161c2a584f311c5152e6f687491a62237446f857b0e961bd429783f51d02236a297ced10ef63de2243c0b30cf2400424344a7894e02ca04cc36100ee0d342f580988a4302cc2bd8489094e386c75785e30bbe34bc297850d0a4114be46d88dd0bf23662290c5f912063664480450d9dea13de35184e584e21dca253c0730bc2177c25344bb853a04940c58b8c894f080c62b8585228111ae2258fb887ff34f47dc85fd10ad02ce059891107fe15442a680b308fe12ec4d443ff8166244423580b307fe13cc46c892911fe3bcc09785851e2624b2235c4bb08fd0ffe059847f03ca378c49343d58b6201a42d2846b025e0f52059c4a709ca1dc42a685430aa202cc490891d07fe246a059c0b311a1139623f81e5094e139427b85fd0c2a1d2c0f99165022a0ba443644f788fe079447d8de311ee234c09788ea89cb11fc0f284f709ca24846f184e7123513de23f81e509ee17f46f186150e960c94499890111b604bc49c44f791e214f447a44e589ca17f46f184f70c2a1d2c192893302c2240227bc93905da3c62272c8fb222623aa253c47f03ca378c253854d0aa2233425d891b11ae076447e44bb84e607b2253c47f03ca378c2fc8ded1a7a1d2c3a885d70e221aa432b850505d20bb4147811510da13ac46d893312023bcc0ec858520a624d20f1c28703c511fe03a847f1231128e2cb8e0c88270bb4209447f80ea11fc48844978b0e0a9223fc07511ae23f42be822d08da244c1768fdf123646348c881d91242161448e85f9102510ce0978c288813097c8c843ff8af214ba1d5c579019e09845af4363908a110c1fc8e3f116a042c2864161857e05821a7c47f105642fc25384e50bc60b34251874e854b151421941e389f6078a0aec01902b90a4627c836284cb156460941f589f22fca0d9c5431c5505ae12a83aa82bb030c0ae402384b6008a04cc099022307d40b541078902041c36d4075822206cc15282bf07fe044415282c3036601d47c4857d1f6246143c94075822202cc0d982a5057e01d478e82cf05820b0c14886110abe09947b98cef1a0e33841a78792877710240c0434f872e34a4129862d0afa0d3c1db8723077615cc69188810472038c2c98c650e4e00f47f0434f872e34a412980630c5a349c35d818f087e0eb44408d2302d2164c071834e881306140818c7e80eb044415282c1036602cc03a84850afa09c43158f470bba1012177c5e722690a960d98611022202cc03a827108ea3afc7b98b15036a3fe20d9c111016601d40d982910c2216942d682a5057e0bba152c6110b5a09f40dd8ff883670a9414881110c223afc16082bf08120a741ea861103650f5627983d52326462469944098c2204441488ebf057e0b0403482ef853a06ce4b08da503650a9684f81108367157c0d942918222053e74982908167184429f80b116de13dc30585a509e6097c31f82a50ae218946e040b18812165c2bc827304de09dc2e687bb058618fc72685e90bba1ca425d8d69016501d603a81110a42125c475811100ea053c17781e9092e17f430a8de31a7a1d442758657121624242d28b7d0161148615c88be89cf12ac03444d18bfa23aa24bc075057204421ffc2c30b563dcc3c942ef920e0ae615f821b845a3814817414f84e601d6470811100ea053c45d821b057e235210dc1e91bc6234c472917d11be236447187510c16195c4bd41b9878e1e8a0a7c1111872235203ac8d51176184408882bf029e0584810855f217a2104861807504ba432461b414f857e430c34980d1053a06e203ac2bf0c8612bc14e8074822304440a782b90a9a154410d847504e6263210dc14f057215340888611043609cc48542b98222053c15c847504e626242a98ab685731844088814f120e086e3b8822d137a09cc138801d16de13cc3c486a308ca1fac3b9815f0555053e0a7821b05720444177847505d62a5c559853d15450bbe0a7890f029e086c15c811108da24b449c853d12990ae610d814f0222188c15c82ef224a09cc5618a9713222a8c0f483ff0b3e174a177c2b9029e243a15cc1110c46086c0a782ef0572217c49c840f8236174a15cc11104e60bbc0a7895c8437053c0888abb08ea25520a7c11105720bac24b840f043613442738a8d029e2232273cded0ea2195c3a5832507ee19f454f44d1892e103c10d8aab152237b43a886570cfa2ada24bc2b9022211d60fe8271010e028415987730d4617b4098815718c1103e0888623081e11d415c8111092e2a344c1814f9bda053c3a54497a24a06fc6f687510d361d2c192898503d207cc10e8145173511d620782b90222))) (q (q (ReplayFast.packedGroup 6 0x476021857b0016124411080430af604747418f60824f400c75c82330065047608c861100ba03ac021857b0016124414e8ca5108204742af8155013a35ec1f08fed02ae049a0aac7eb03ed04760f68cef1a4a1df4670811d0382349c2638d230ec60ce415d815519750466021857b0016124410381190443177c315420781d6184441e420186c22e5a0fbc57b1d7215bc1188c32838315ec2608ddf17450476248836104061c240ad847903ed046600581bb036a06c402e804302320c2c30c87530e1627d44f7873113d904661018071000601b208bc181020644ec1c98da081d7010c00580eb0af635e43bc8117057a148c15e87790af61dcc0e88ba2822f12445c985e3055209dc0a9811681d7002c021857b1af21de442a811904de03ac08987850add03ae00580430c2215ec6bc811901d63fe208cc00b008615ec6bc877910aa01740f684911726047408c83ab059a06d46fd8bc1173a2e840e0877d098e2ef20e0c57b0b8a0dec2b741178af635e43bc8116823b002c021857b1af21de442a849102320eac81a82cc8233010c005857b1af21de442a8111036a045e0e88ba30e3d04463088ff880bb002c0218491037e017408c80a70402060408881a9022e121c7cc411980163d44248857b1c36177408884af0962046404e83e51b2e3b34456913a82331f4458a8ebe82233d446c981c107a61e7a02ec00b00861844088805c822f06fc24880a7030206a47a883588223124405381bf030222b46a28f51090e04440d483591b41044662b8c7f0d710176021800b00ba110c1ee849880bb18643a586f50dd6017400581bf00861244308857b1a86045c88c849302221ae208bc1bf107904461588111091903ae0d782cd04c209a475c405d80163d440df804309220f8c3f8842f088609cc20786190e9606fc3f884430afe35e421783e309221ed424981bf0c220a74114827705620d3c45c40438016033417580cd00ea045c08e804301d601742e340eb857e430c138826b046e12f4817405d81d6033408b811d0086002c103807503ca378c5498a450ba617f42cf8f1b07aa0bb454e404380ea079430c874b0e2207cc280850509de13c4021811701d618643a5807503ca1c4445587530e161d4432b86eb023a0334005811900ba081e15f81e7a1860aca02eca93153a017454c411d819a01d4005835d04823aa208bc07503ca002c08b8443023a079c10385cf0c2a1d2c0f98abf22c9081e69e85f90bfa11ac53641e78c221fba08ec07503ca045c0f38de303320334005820709d615f418581291de611940b9811d1d0609c43954207a0520ffa0f3c117088601d406680eb0016122c0df884703de075c21a84990762079c6a4869e83cf15f40cc848b037e126489288470bc207bc0e9822f04e215d41038220822f01d40cc901f03ca033400586190e961c440f981151f72141427582e9022e123c2dc84210afa1194033823d0aea15c41dc82e2833300c481d411780ea079407582450c321d2c0f98711001606647dc850509de13c4021c043022e046c429884f1ae9066603a81e50c321d2c3a48d310ea2195c37580cd02323ee427581990cfa21ac54f8b470d4613940f341998c321d2c3758119166e0fdc1128198848b01d400581e5019a18643a581f3022a3b341228ea906bb002c03a80cd037e122c11f91568617112c2248a98858b2c548b742259bda1d24698874b0e220c9442e857d08ea08b40f282710fce14041858b3105621e2489387ea823b056c24282252212047415586e10bde08c40898c4883cf08b48b782ab0b0a056c7688b2a83332c4c6468b3282bb123c1fc9023089e201417d807380e61dfa08ec15b090a04720aac7d3026e0a24154411d85520a2487740eb84e603360f68074816715ec58a8ba2813f10248c9400b813e02cc00588728167055400588110d1e027e00580b3019a235c47e812f013e0e8c48d409f8af608b40fe80a5013e07d404387610f3220ec1628b1506b615ca066c00b019a055407589210bfa18543a88657123a16ec46b85850b0e1e2448d40eb801623b2066c0b3019a03ac7498155045a086c74a82c706b61d1a075c11d001603ac066815503b224840058a790c2a1d246988915122e125476881e71fa9055600588fc823b002c07580b3019a129c47e40eb8166002c066848911fa08b47e98fc30bc62fd2066c00b11ad01ce1198798801701cc29f80cd04e6002c07581548017184405980730a9a03343b88273023a0554279800b02ba08b428686a304e21dcc70282ab20ae2f6a0aec54d1215002e279857b0906129c0cc836106ba19440058071045600cc0ae87eb0ec6212a0aac5430a9a255a08ec57b0912188c25d862a81d716945ff40cd80e61534472807301660f7c2a8853f101e0552039c38b01d6047415c84d1019a047405985830c2a1d2c3758073120a23ac4808445050a240c6c383f503661d0448484eb080901ce3a5871100e60ba428281e9117d0336059811d019a23ac48085fd1875047608e80b308de121c25388fb0bfa18543a586eb1272250c86d894c894f120c8a78098890f160c2448d2f0c56178c2ef850c88df0474487446989e610162d2918d062e097c82e40738b060d8403983931e8e17742ef809f0aea089c20240eb81d60e2e74080b281d70474059838b11d223542bd88db11be) (ReplayFast.packedGroup 6 0x1fc682805f043e39f41c98cfe801f01bc0d8814b1a060d74682818f028a323c1d2810101be017c1ad81ab034a3304215823119f2013c043800f03be00cc07b8f30801f33f467b8dbb2146003c7f843938d96428c33a8cf704aa0e4a1d1c3731be63ada1c8c193032e33043e98cb287172eac31540d7871633f40748c5b01ae03cc66940f1866a341a06bc39101ae00d40788669011d03c603781b101e23404365814b074a05146818c8f020220641ccc0cb19f50e4e2b58d0887170e2c1c8c0ef18150e2e0798cd300de052c1d2837b8856340a1b1c31d18150d7e18c8d0281eb052464740f181e203d405e835a86bb10a41d2435b99a6302c1d281451b62323a140c2810ead0d665c7862a869f3bec08c403982261ce401c40a3a03e0abc2e480a30c910ab657e8a3d04e60ab44ac42c5a2de0d34702900b07723522156ca3d04d60ab455e8a3d05760ab455e8a3d11620d3c3c980c105890d3e0a9822d05550aee2be8ef5045a17b400642ad96d62af415f8b7905760ac45ba8a3d14ee22c42be822d001a17ac2f685df0bca13ec156814d069e16142b98959224611d40ad815716c21ee408e8b5322f637ac5a0434f957a13ac15f8b7914ee180415886330ebe1c447a789d08683140c3778b0686171c64142834085b7180c2ff8a7a843f0b6c1b8821f0d7a024200dc01b228d0bfe0f68ba905f342a451c42e783321192145c1d5051506160c2818102061c92172c96313fd086e15f82b304350b3663085ed00ed0b26229843484f309e47e48ebc853708dc0f64281817e02f4164427f8e961d2437a8d310a5d09e61cc836d0eb909be067826e84ef2fb463682770a5a051c5f7427798da2f845f1426f817a0a02130c1c7019e091212ec2e506d10916079828084830ecc2d9423d877e19da118ccfd074e3412117c4951b12361a112c4830b8108862498d70840f17cc894420385d2118a0e8c4cb10ce412a0dec57903a217320dbccbd00720ba41a5904482b3124c21c413183d225c2090c5872031019e227812100cd04a61ad892282430484180917a824f2c9c1768b48823315ec62b836103e902ee3f58eb880f715e45af403797a615d41dc803680e7022404580871e92091a033c76f07f900ae0158067093e002a015c06707be002c02180670056046400f857b02b201ec039911d1dc501ee2bd835f05f2248a015c57b092236d409387f500f608442ef8ea3005602ec6d48278824f3b9410840678086002c094806707ba07043ca857b0072028c1ad901f02623ab4053857b0922455c8a6873a80cf04a41ee806681471244051903080cf002c0948067037a06dc697812709e61fac8c9825f1d71019e094806708861492093c12900ce110c00584911a5e12fc2bd8159168a049c27041598922028c7f94127825212b425480431a5e002c093811880cf010c005820300ce3fbc89440678016010c10181c10f2a029c0948491040e137c26b8e811a8a407c65e80391dd2315c17f835b02b2019a103c0a7092211648ab4203808609ea100c13f1721049e3b0812702ae31a20fbc1570559049e09881271cce01ca0fac65b0add04a602186110d4a04a20d4c35f006504a6021800b0c2204a40d48e81168506a6053829b03ea0d841c981a9007107d60e0901f014e15ec2488ea922ae3ba40c1806702a6071a0e0c0a70af6124454783e719b60604113822b208e040c1408f631f3e0e520d4c32b065a34920acc22d03ea1d343cc4129825217d443b800a8253010c005812902aa279a094c043194a275c4fc85fd0252046c30b41558af612448198200825318643a586eb051a361c4fd41198086279a08bc2ed081640e207bc35f05f213e417340438232055413980430a861534094804301ee184403a8b6f203e22d408b415581ee0332094c3630c0d03de07b8119913a002a07bc0430af61534005861101ee09cc5b783631d52045e2a8854d138622146a3874b0dd61aa443f811b183213f483740f78016124402185510a86184407b90a7172607b414e8ba109fa2edc08b8bbf0cf204a208bc33306320cac5bf8bb91dee2ef2075c4910af601ec754868101d503de0ac804281d742ec3e0857b05ae35e408b405d8bea21da021c05d1d02010a059c11309490176005804301d601740aa809d8922160c7a3807b1aa6178c04e8d791a8a029c66d81810206046463f82030c76315a04ec2bf221e42c43fd863e80bb03ac00580430922184402e81b503763d9414e81a91af201ec05987ca80bb07b4075811100ba002c0218491059e06a43158bc3173a2e843be81c1013a35ec07b8d971fda040c89d41c1892201ec31582cf057e0b0c16087d104fa3a9436783b7177a248c2648331177d06a62bd8042822f0afc1618117013a02cc3e841178922045c7f6411980f6190431f81a904ba1c8c6d08471072103ae00580430232055407541a78abe2f0a0aac4911eca06d413587930ec60d6c01c411d833214a208cc00b008603ac08c85df22510466005804301d609cc05384910302022408c81a71bca09c41f3826b1b6e211c0f781d504fd0466005804301d6029c248818101120acc005804301d6184402e830b19b6029c2488181020644ec3e98725053a32f465d83371972337a075c00b008612442bd80eb023204747b282210c220a740dd81b50af612440aa855f0b31)) (q (ReplayFast.packedGroup 6 0x34241b583b307e100863b88cfd000a316c0098c0b01b201fc0018d01001e334c5d58261004606d467c80090326342428482550611004e0018d010672000c680800f19a6004c26c8d051a060cbc67d833b0646341c67e881d0d921b046fa8e3b191e45ac6724013801e334c0098df5191d004e68180031a020cbc67d800f19a6035c08a813d1966067c6ac8fe90846004c248802119fe02343dd83ad0e3e20c2010cd03000a316c1b885bf0c422c32009c115001e334c681813d1966356400287d3030500160018d0100260e140078cd3000a05ec1c54013801e334c0028177191e004c605813b1966052468180031a0246c42148d05063e067c04383371a0e002416982831a12190c284900519f230047184013801e334c002816f198202040bb8c8f01fa000c6808047065e0ce419d832319f6340c6838cfd081a019416c8012800b000c680800f19a6035c71e8c0b000a071426f8d03028605240268c8e800b38f401f8c0a8007000c0028e3d1815001600280210006003c66980d7009e071426d84891a06084c07a404f800600fe0078cd3033e32cc09d8eb1191d001601f84c30042001467e839b0006003c6698bab009e302c0708061015e02a41b58053079603ec67d40619756000c121862a809f3b246a9868c807f000c71e800f19a6035c01081c5033e32cc0018bab181604ec64782151aa6370a010c00519fa0e6c0328003001e334c0bb816f02f6323c66080fd0042302c070813b029232cc681819f007e01840278cfb05b210a46828eb319f20c1c04086c90d961a1433a849b02a2092468484610e8a0ee467f4061832a015e2148d04809f2eac027862a807f000c0078cd302f62eac315803f19f6013e02983891a5500fe001800f19a605bc6608177191e008460581491a06135c68284c3007e33fc2308278807f003c669800302f62eac3158021181603840bb8c8f02de330407e800519fa0e6c032856519ee36ec0118cf8804338f40014005800638f400183c3001e334c5d58c0b000a008464782151b86160c01f804d809e2c6a01fc143070200ee6e1804f02ee08547288e548043302c09d8cb302920dea002c003001e334c5d58005191e05241af4005870e0852001c03f19f600ec0268c0b02860c6401f8cfb0076013460581430662316c0078cd30006067466081a31a0a013401d8cb3007e33ec60581430276323c20c80ff034233e406180cb00c2037403f8bab1a0e00140928179036a36ec157802119ed013601f8cfb01ae0132012c36f0fad000e01d8cb3007e33ec62d83c3001e334c06b80031a06050c60583351a0e0c740128cf904b60b4c16581c30166071a012ccfd0ee2032c03080dd00fe065c0128d050f0a3424284849b0d960ea2012ccfd01ba01fc2628005031233fc1b78d4c800b342428485b702d5000e01f8cfb007632cc0308c5b01ba003c66980d717560ccc605813b191e008c67c80030386071c012817909ae33043158d0501fe0012001cbab001e334c01f8cfb007632cc1998c0b0276323c011841900ae000c114812a8007003c669803b19662eac06b803f19f60ccc605813b191e008c67c819700c2316c06e81c502da345c66080ff00063414002c39d000a36ec67f856519ed000e06e807f01ae0c6467e839b1b7633dc12b80030226342467f82550d2a3bc2059c1430bee302c3b880f08077003c669819f007e33ec6d88c8f007610ac681814906c500ee62d800f19a6067c6d88c8f007604dc01380cb01ba33f403280b305fa33fa059c00f19a6067c6d88c8f00761f4c660813701f2035c0598cf9032636ec0d28cf68167067c09b802704b60b4c3a685690c1a02ca024cd030292323c72e8142808b3d0c08e403f98b60dcc17483c3001e334c5d5803f0092008c0224049801e334c0658c0b00be0dcc06e807f1756008c67c80df1d6e19bc33386e70eba0f3426185b504c2012470e8187033e19cc6598143049a04ec11d8c8f082e18aa024c00f19a63adc3328cf901962eac0da87930092093412a823b1a1218ac68b8785077205c46478d0519fe1a0c660404999f2037403f804881bf003c6698bab004633e40658c0b00be0dcc06e807f01ae3adc332866f0dce0f342da827d049201261c886d2808b0234861838d101900fe62d8045009601246728c8f01be341c27e8373007e038c07b8cfd0d860c9c17b840d1a0503de3348eb681c70dcc01f82d905e61afc363881881bf0cf41948d0305e233f2065c39f073a34243c28d04801f035c0078c0b019632cc09c8e07191d011606b8d54802738e47968ce519ee011427e81cd0025032e0078c0b0196323c0a38d03066633ec2148d0506720c9c680823101c6131c1d18e3d18b5032e0078c0b01ae1cb2007c1b100de052c1d28d030856003c03781b10296340c1ae8145191e0e941ad81df0356030c682818f0202037c0658cfb046233f40808bab084a10b407b8c5b009e058a0efc35b00de06c40a58d0306ba051464783a50202077c62d844f21d9077e660823119fa34140c780df006a0404040805f01ae032c67d8e7d043e1b2436581df19fd0d6e03781b10fa60e920efc6670cea3adc12487bb1a01069603f856b1a12023c12a8694801f003c62d806f0362052c681835d1a0a063c0a28c8f074a040406f8df90fa610ac67e8231073203de6608cf9006a) (ReplayFast.packedGroup 6 0x4b6304861d02fe109c29f80c901f62ce458b811b078e111c0968b4b21b608bc375899716d904b621386090c3a14fc0bf80c901f628d44508be881f7182430e817f0a7e07a407d8a6114b2046c176817b0bb203da07dc1e90c1218740bf853f01f62c2c09681f30e6a04c48038a1c826319f401a412d961607a430e853f0be604540a08035153a04b4282850105d213ac50e84750f5e01dc0cc8e39090a088a096c7110e6a19f207dc11b050a03dc17680fb200e283a07dc0f705da2c440bb8f80819329d45b48b3f03d2046c1858b1e815f43dc31080fb0e5e14fc30d817f015e278450f8a3703f2046c276813120de060c35340af8e5e188407d817f0c3614fc2f9816b1436277c0fc80c90d4e1ab43778427141a02bc2ea8182815f277c301811b213602bc2238a3b1ed628b2064c62102fe277c3018a1b0236186c29f906f025a17542138a0d015e02447b58563145a28942238192815f161c0578a2d088e03240fd412d8c4205fc50d811b13be41bc0fc82850c06186c29f81830e0606541498295056204b40c483f30e3a16142c38d830121065630186b30d6e1d0439083f50a2628942c3856301210626310817f1436186c2f9843d08760c842498499145a21dc22384671419060e14286030d621c6c84782950a2a0fcc096830e82d713b40f48f4f031e1c644ed86af023605ac43b89d882c715240c7412185621cca08ecc970002325434b8c9281f743dc2f9872f0a7e05fc07d811d225204840f48a630c060a140fc8188824307a4276812114b6046c4558f5902d504860fc81e90236065208ec18303ce2ada07dc6210e5e05fc30d853f01f6063c0c1862102c604740904163a1861dd2090c12103ce2aea090d1871fea1e4a08ec2070b0e180c090886316122a6c07880af165200d44e98495023a0742090c7330562081c08d9137200e12140b1844703ce2a940908a9082c7223c159800882430f1c11740fb81f6297c08d812114e6161c53985f302c644a452b41638bfe046c3fc80af14d2111c1e3822f14ce03c452541219ed6081c5348a570ac6111c5338bf1132d03ee803812103d213b47a787110e6a058c2dd84ed1e9e1c5c377858501f6046c22384110bb23e0207dca6501f6291a090c4ed02423d3a0cac1f30d32085a0c4c1891155064e4cb811b0c71063e0fc82850c0613b40f48f4f03131c3c38c86b10d3a1abc14a8219027641ba0c1c2cf0c4105fe304818282b30c6c74d4141891606fc24c817f06761f4c13b411d83f2180c1e3811d03f6175c39b873d0d6a1c4c38582950a2e04b40a0830502b2133a0c1d0f307f2403418d817082f70bb4878841282f321c4755919482ef111c585417187f20eba0b7ccd117ee052463c416d98a231541b68c5282c7109c22b8163006a05b47e58a6a82db295417685050e321abc276811b02d70a3c2ec81c882c7277417588f482a3122c218414395b626542a78ded0e961d2438886f51a6215f453f89131e9e00fc27585d50a5e2b4a07ec11b118503ee15f8d8280bb23344e4805d13aa010c4cd405d930225c42f9805d056a26ca02ec05d01fa045407d899b12e227244c689a913860bb422384150de21abc07a906e81fb03f427a88cc80bb017407ec99b01fa17cc07d89b31386046c223872f21f2272429f89cf09da19fc4d489712252233209ecf3d1cf101ee3bc807a827315e40f0412b8bca18da08ec5490685044e279856081ff113c45740fb9336233424580fb01fb275402189c881f744dc4b840f583ca11d2078c3d702e612cc3c940478dd61bd4023406787f2019a071c04f0559002655580f101c62ac46cd800881e303d4899803501e22ac4555811b130e07a414786ab21f21c5481b40f78a9e07a42828f59051d03c654180431555002607a80f1155e2924556860309da261c0fc845b226607a407b889f120a224c0968ab3091e0fcc302841b001210f207bd1331e9e0a54358870e81eb2a0c13989ee81e32ab45578541155503b609086e481c7010c54140df8b0e151c78940d9a32e002c7c940d785820faa065c5f50f5d030e58a864881670dac23f40af893210d41e18220815b181478140a9a29a1e3a048d095147501e617c8cee80c30c5c30788b5089e303a02fc7eb0f11015e056818480a70fd413f404f83f2000a026c4470aed011e1fa8454800b460c002403594322b5413989ad14ba01345988b2f09da011c56a8b33006a3d3c302870f15321c6c15f8f5b0549013687c8046809315f460e4047965e2cd40218ad4807f12141bf4035966e2ccc4d681e91662227c6578a5c80471224245847e8043061432a80790dad004e28582d6801f17ec16d400986361cba002c43f086d000e0078cd30026302c024800518b6004c60580d900be01fc0018d01001e334c06b84df001207147298187034233e419b831f0656341c67e823119f60b6418386cb0da219d43318255049a166c68488a50b8a03b2004c0031a020cdc18f832b0012171467d8cfd1a0e001462d8013181600d406c8d090d423f843644009800634041958cfb063e33f416c83371a0e1dc40078cd309be001462d80131816036403f80d7175600fc2cd88a504c2008c01080ed036a33e4660824d001205b46848c8f03fe04ec0cd8057196500fe0028c5b0026302c01a80d90006340406b865d0cbe1b1c3338dd90122)))) (q (q (ReplayFast.packedGroup 6 0x29f456690d1159206cc33840af8b2e162c2d7821110d2308c3838280811f010c01589f70086016c047802b0016282c5178fdf05d20bb4811803480c3010c2be89fd0056010c02d857d00c2023e500800b0086150c7ef853d05d2408c4fc4061808627da02dc46904ca15f413d40418116023406280c7116d005e00b80e6805317d40478301005222d4030802d004e042c2014029811e0c0407d80af0082010c17580290ffa048c082810318c22432014c02905d603ec05780410086023c18082fb090203c4072803300b62432078c0fb015e010402182eb1d0211b448640e5805a023c18081ee80530bac04783010052009c07840418afa3aa422780e509021b6c083852700820414630890681cb023c07d830105f63a044a980f508fd02be31180fb011e0ba407e808f01f603fc24780e506020bec740811f0ec214c405740ff923e002c48c40fd95122a147ef8a8681f7113c0008f70811f408c436844f071e023c02a8e81032203d2047c0fb1ee23a04811808f01f73a0407f886d089a113c000827304e2157c7038349068900c601880ae81cf00a407340af8afa13ec05740f58afa07bc0eb80af845602ba078c1230ffa039e31481ef15ed035e04681a8815f15c4329857480b3006402c83fb22f60592047c47f123d01be5c6862a80cb000414e405b83aa074c83a8d6a80831ef440290710839006e3b982a8802b049471e8df5030900060008015003601047e088bd1186232414290f91196180c27688bb044a160c83288c5118e0fd42ed90da80833a04092401b803604943a188bf08da22ea00dc01b21ee017402d86090c3a006c02090f9088e230c2f9860921ee017403783f9083e0c6c1968e9b203e0194644406f81fa05241fc841f1192230446582e9066a0c6c19683c71fee043c6068511183d010687c801b008243dc02e805b878e2302020c6090c3a006c020805b098643dc190832d1062107c10580fd1932328c4658511195622fc45d82b90481016e19080fa808318242f9804107f23fdc68990f700ba232c02d874319ea0196800846d117d016e20f82e9063634b44648511021d010609280fd1951006e00d88c7174e230a00dc609118e360446086210c12187429f805d21f21dac46488cb00360bb407688d080373a7c36282c301ad00560008015084e43dc00d811b0c12187429f85f30082268c4b587af090a26e41fa800908ea07940bd89be8083017421a84991ed6401c24983c312da25d48bc83548037006c01a900712cd006e304817f0c390056000842721ee0174304861d02fe43e400d8447136200544d7401ba1ee182430e805d02fe43e400d83c7133e25dc4d289a709da1e744b2805b1305006e87b86090c3a017487c853f0036046c02089c7134e19fc2ea817b12de03d44c540418c12187429f804112ee1e744d28965130613b402dc0f11342436c1fa908f0dd1010608d8b830f5626244b680f11376436c11786eb132e273200dd0f70c1218740bf90f9135e26c402e8015930a259c3d0847503ca086c03589b680033f2c057804100b63a0400088510c420b5402d8e810e5e18240578041000205c418d838f03220c4c1b4801b04120c84194874300ca01bc00a808f0296333c666837302d9023e67a8b6319e501be057805b1d021cbc29f90f711de2494493818f125101960328015041e01bc0a58cd5189e0dc466b406f9a1a2d8c689406583d22492000ce8107f21cbc30486210be643ec20f831b066a0c047fb80e7087a418c74d81ad06fa009c80f82d5059e42ac5f580010d9a019401e90010f260e5c047818d00dd023e63d820f17c501be06d808f027a1994031909c80cb2f94645814b18f1016e020872f015e049408e8e3d066a0cec19480650e5e0474194833b066a38f402d80af024a010429f806e80cb0194000411d823a0104057812d00b604942f986091f8e04f40988908827b2f9c64c814b18f5047609680af024a09dc02d80af024a0104397853f1c7a0cd419d8329000201bc032c1ed00c901be09e811d00de04c60fc88ea825b0b54310405b815e016c31090f7059e0b12037c06f129e07a40f986990439016e31082cf00b50196800812c80b7049487b90c300b60aa415387d31082019202dd0c30c4207b4092872f21ee18242f985ef0512016c74d82ab06521f4c16a827681cf1f4c073412d9916322464282f1190d039e269843880cb188416a90bd04ae432413b405b8bde17b414482871d360ca418d83110f5a14d402d40418e5e14fc87b80af022a010420f806480831cbc29f90f7015e0104032c81f025a062c0c78f9280831884304872f06360cb419a80af21ee04c408a85f307f23a0487d830120c63a6c21e837d01f21f4c7fb80e70282052416a90ab00821b340ac817700ca205416e816f0d9205ac6064177828e2fea0b7c065102a0b7417e86c917ae05ae0e5864a82b3051c5fe4141808242ac0a0820f17be308461282fd184d05066898d0f1a220bf462e40e7815e18840738c0905aa051466840e7822a05246018c07180a2054364866709c62f540a380e702dd04c608a853f03ca407c09883f902b2107a098c81f025a062c7c981f90fce1c6434e8216825b046c47840fb82e20492064c1e905da0a3c35586ad0e2a0d02057d0f721f202bc21386090c3a14fc0bf80c901f628d4096900716b1) (q (ReplayFast.packedGroup 6 0x15f4024802b013a1e4c2d582910c7e04ac321404980fe06ec2be826b010a01d457b849100920352019c2bf1e3a01fc01587930066012606087af162a17742ef8048806701fc05680a1014e00ac3c9806d0c52028c01940498c7a0edc0244033806200ca056c07f057e01b41dd8491015a05f4073807480670a4401940ad80fe01b415f83bb092231fc051d01f00e901fe03f82b900862382042cf430c1a1a0203fc043120d01b625a8c3d00fe028c05e806d00fe021405180cd017a3dbc3c940a3810a3dbc3c8879f0c86179c5c48b14810b0d9417783ee80ff010c61e890680e7267415681f914a500be56b807315ba01fc56f808515b200bc56d854d149e17f430a87510cae27e41f48a7e810b00bc56d854d149e17f430a87510e42125c4ca407f80e62b7456b800b00b620bc25f407388ae01cc7e58ad880e72b5c527802f15b6058c4ca402f932a2b5c0f4802f15b201cc2a2899480e7293c0178ad909da140438786b10e3627e44ca86031b0a144c158816714fd00be53f81d913f10046008867a804b004405b4019802219ca003c0070216043418b8101003200bc214844f004900be013851919420d1c6ab807e804f0f6c5df40258216043418b813502120404013908b2092114c012856720821fac3138b8d01b20fb485c4025821a422c0038317021200bc00c80731a46331c68d8d1f1a4e00942308c65074238f41b591ac80e70044086810b01f20064016833d04ce14640018bb9177a2dfc5dd81ef1742038432340078a7e0c5c307802d00e6001c7394073826a009c3f5404f85da07a406485d70bb2140c82f8412809b463c156402b9e8601ca011c083004600ac0268b5500c22b9a026c083004600ac26a814f15d100ae026814f005501360158aa71106086c513402b95020134027802b1699013e308867903ba00ac14c804e809b01344fd404f94ce2d2c02789ba809b1c1c57340238106021402680a3015a2b8c540802303ca378c0978ae48047008c0658023122a3d9444540ad8146016c57140a3811e010c552408f857e430c10d404d810a020c026808f1112086c554408f81060134574408593f6020c0268a2900862892026c085009a117400080ac809b01340308ae0809b17cc22b872f000214fc5698ae3009a245443b8ac8810b116c00085f3122a0ad44fd4083810a2d5c041808508ae2d5a042cb5100862baa041c00115d501fe67081471a4901f6594807d165a010c569407d80c22b4a028c22d0fe5011e248857b07ce024c051401b808e06dc3828f0680230144008804300fe006c03e8011010a22a46f6853f010605a433087a8810b01fc0288c39102d020e33c8536810307a402e407f8102004403f805081030044028807d0106010c0404083802217ec0b485f90bfa014440381610fd1006e00d805081033d4c3d4407d80a201f404180810037006c02180108037205c3c08377003502063a586f50022020404280c50086023c43c40c58af23aa400880430f01020e008807f8086228a03ec0510022010c03f808300fa086c40b408380fe004402187491a6201f43fb88a90bfa205c116878101060ac415940838c663cac2c2919102d101fe00880430fb101463e1883900221fb42fe805110860204042800b0a9a18543a586f5101200fc4198ee1005220b2028c77700a2122c3e180930f5d0146008805b1071004600880510eed00de24f8706802301444248051018a1f0c404842701e200dc2f9807f00221814865825d045a020c1518556802303f401b81030022445a081c03701e201fc041c1fd22de159c173407f806e01fc0428083045a317a07ec0f1006e07f4073c0311dad00de01b8808811f3b844304037806e023c04d80a100fa0396630822d05120aac16380c2806f029c01b85810a3a376c426882910720204042807f01ca21d401a8ee105da1d9a072c8330102021403f8f0d0df21b7c1bc82ed105900de05380f1108600dc41a808500fe039436c80e6806f023c04d80a1106a01f4040808318c215f4166822d0bda0a242c88bd319860aac01b872b197e131c66240f1807e2022073cee71051039641986f3010202147868a8a811f05d489b405180a2023c063c45d000103161bb87dc811f1e2c028807d011e1f8c89285df09ee208a047c05110461f8c89285e31de90146047805100c2221c1bb80c510de3aa43c540c5810a020477086f70dda436a047c051113221d4000844308a200d408d8d8c80a30144030c457000101463c5807d1046101c0ad87e3045a11d4630855700a21d8200dc15b090a01f4040808500fe18ac83b85e317322e141db80e90035016e021800b00b600a4811885b05d23f7c500405b80c2016c021808f15e62b7c29e85430a9a2bfc1328b02811f010c047803513f2050c021808f0bf2099456c84ed0a86010c0158e451325023e2fc806100860bb47ef808f018a11146c8874b0cb21c44375828d022d0316576826515dd023e2a68ded064a1d2a030c04300b600ac0058ad1159627dc0148ac7088a364453e857d007e2b2424a80530bda413202dc02b0086016c047802900c22ddc7ef8aec80c3010c030808f0052016c0628043005602bc063853d0a86153457d40c7808618448678adb02f206e2062c04300562934030808f00521844021805b005602bc58c800b0bfa18543a586eb158e) (ReplayFast.packedGroup 6 0xec22b800113f500f6003912480770124003803b007a008437e805a807b012401e8007007615f4010912300b500f601e827a80932b8c01ec03b008628945528273169a00ec015808310f60084138805101be2d2a01dcae91552008c0108a29169e2224035827316a900e61e88128805b16142c3804c804f001c69c402191ba24540108273127d00860108941122a24ec4628001088623cc142845b0eda01f2010c93b0086245200cc4fb005a08cc143806d00e241d200ac54708f900460038583225218ac2448944801b0a7463e4007802a07b400890bd1082001c2f985f5053a2e8417c8043143611245df800d01162dfc12c8797007a03cc5ce400d801a177c66c8020802b003431385df0be617d400c829d002a3e940138021867a435200cc021072e03440068317000e09c413589b50a0e189c2ef85dd0be617d431285e1053a2ee45bf8019061a1b24342803d173a0b4c5da8049172238fc7f5813b0e4608f41db803900de02d48358303007501263e98137172a03e4745403d8c4e18940a2813f00de36c45c84021800e09c413589b50be61e4c14e8b7f003206d416b8b9d1d42080200cc6270be617d43128125014d00460068559001a177432240078032028c0498625002217cc14c800d0bbe17742f0825b208e1e3c05a91930fbe43545ec8007026d00662f980a3012618943ca80110c4e177c2f1914d1dea09145448a8500b6114c2744011901609ba006c5f30042157c01085f316de015c5e182d5173e0b3c5e2818d0be6014c15680210bbe1894040826b003203448c38d49001a098c5e8820d0a6a0a6c5d78b8b1752018c288803d01b62f2417080110b1216345bd401184aa03446e2801106d61c041b4845f096e1d545e7401980ae014c040826b17860b545cf82cf178a063401089b50bbe17743128793072e0124006820d0a6a0a6c5d78b8b1752018c128803d01b63f8400c40818be60bfa02bc0210be62dbc70540538042015c4da805300b6177c312914d01021ec44ab40818042015c04080330b421d4432b874b0bbe18948a6800d00a614d45c5805b0986414c2de809d01ba0e7c1928df3012902762fa8a1d045a2a72029c02100ae02042fa80330bbe18942f08b6d16722da42d087510cae02745ac80530cfa2d2c08c8b16813b015c4a785f500662db42fc8b391b322ad48888b4a810300842f98b6e80af00842f98b6f00ae177c01980210c4a45340068081041a2ebc019856b17a202440fc89cd0b0e2722048ca730b0e29ba040c5f50066008402b85fb0bbe18948a685dd0bc207d41318bcb0ade0e5c2c28241077a2f345e4843705ba110c04086130d921d2c3a886d50dd6195c1ab859d1bee2cea02bc5df00660084312914d001a150c02b8bd1048216cc1de83b9179a0e5c5e48bcb05ba020436486d506a60dbc29a8b8a810320545e440578a8613b42fd85df0bea00cc0108625229a00344da862700ae41f43a587510e22195c04880810b0e1e8c3728b0f07860ba41ca8239144502062fa8543143e08dc0408ba8812317d469e81e501661ec401a867d15b62a7c23a8a1e80af18942ef85850ade150c2fd86270bea015c1b5850f05da167c5e3835905be0c0a02bc5430066015c3a585a080af150c31285df0b0a15bc2fd8033229a0034313871100ae08e411b8b8b175200f41068baf00c6094c2888bc9076a02042c387a30dca0f0c80782e9030e0e54864879b1355015e38885df0bf600cc313805714220d3c6cc8a2680af00cc2c380910fcd00862ef877900ae02742ef8625004202c4056914d219102b606987a7015a3faa058c09d01de1cb4010805701620ce40de40b18042015c04e80ef0bba17cc2f08dfd064610dc3d3871f0532009a02bc09d01de408404986270bba17cc2fa85e10b960cd42e181ed067a0ca421e872d004e36cc150910105aa033402b82ad05f2465c640402181a2033c04e86270be617d431280b1164237c471e806f00420362058c5f30539029e06c806e813b027405340ad8e7e0ef436e40a78126028e0f682e5202902760499021011717cc0f6829d16fe2e8400182f9041e010c4b6401b888e125400d4047845a011a043c3f5092a080c6fb406b88ea09c40f2805100d60ab2025c4e509e61a8a019c04b006501fe045808d1d3101b61438538809701fc036804b005609ea025c02b0c2215f401f822d025e02141238f3d0abe3f1414c8f450332345463280030496073c7368c17009621dc07a4085810e026c05080e502ae054c061406d80da016c0158a8480ff00ac306859703d618f40d78ee5006e00ac036805b13fd00de01f803680db00cc251806d00fe122c3d7802b0866184414f81a680db00cc03f802b094602e4019806d010a1d4432b8e0d0b0a3a7c1348bf90956419c3df408589ce186430a84430ffe0542036c4a300d901fe3b884be80db00ac5014033801600ac48c4017a176005c30585a50c7e0b4428d80170c16169431f82d1057e00ac01981bb121900ce30585a50c7e0afc7428069062a1f2a00bc03300da01fc0588b6f00562f0c03c860d0f5e005c340407983da01e203fc033029e157a036c29d0067181401982bf21861a02019c6051ee61a02015c07f005606d41618110805700ac03f86110066124470d89b5053a03aa019c0cd005700cc0154049a16a1902015c07f00da))) (q (q (ReplayFast.packedGroup 6 0x188c002806500f200f4006804f002901e601e809c80cb2dbc2af829d00f10036063800d01ca0362006c00d0591004e0df848b053a004a006c115037e019476680c7085238f4006406580ca1272073c273017d004e01c80e90486004a072c1151ead038e0f48004800f093c33580070a7501b602c806d000311dc00040e188f6000206fc361000103760af800081b70d9c00040d589660002069c4b70001034625080008163056c00040af890a000202cc4010001012e7d8804a80ab015402c405f9f62017a050c03f0065027e861815c80ef01dc1a684f305623cac06740518b6a033c09082c4806f13540a7806f00a200dc04f405180a2053c46b40518142157402840a1813e04e405082c70421028605085a30bca1ed2050ce9307b1027e26a803e80db12d4000403f819609cc061402f805e09cc3f080fe805f09cc036809f04e603fc01f822d005e1604136824715ee01b413980d301420adc5fa9117087e1f3a017c06d04e600bc04fc581015d00be036822d01a20ac41398053223e033c00284ed03ca09cc2ff809f005e0bb428180ff0e1e00fc69880b10c69034e14481f680db01b402840d18b0201ac028c27301fd00160028050805b00140164073800a01ca03cc00500f1033e00282ac819b001417c40cb800a2a22062c005024d030e00289f28183001458040bf800a239a05dc005121902e6002897e816f001461640b5800a2c92059c005026502c60029138815b00143c640a9800a2bc2053c0051425027e0028ace813b00144674099800a24aa049c00512950246002895a810f00145294083800a271203fc005144101ee0028a4080eb0014518406f800a2812033c0051485018e00287e480bb00145b24053800a2c12026c00516f501260028b26808f00145624045800a2d9a021c005152900ce0028ac080630014550402b800a2092012c00513c50086002898e803f00144af4019800a25ca00bc00511f10056002893680230a7400b400b891e18341fc80670042014c0f14005803e00441398005002a002c55b40118016005454240058022007c01e8033000a00942a985a10ea2195c2da8015001600ac55d8ab500320022015c01100da007e00a800b13e100560198011002a007c01d806e802b007c008801500c6033200ac015003f0044116802b04da09cc13a8bf5003e00fc02385ed00ee01ec21f81530f9e0aaa015c011000a00943088b6f0abe16843a8869b005611d40f2822d04d608fc10b821d05760b3c3368d14805718440028b6f0016157c810802505322bd47ba80911c2634a200ac00b13fd0046008800b0066001430880ff120e09cc1628955129e00544a84019956e187c548400580320014132806e803300ec002801180162382002c0050f12161411684f300ee1a8c0ec80330016183c18b801100ba460c29982890a7e006402281990506119441f89511e26255200cc0750085004603680051f62026400084f300161e242c28033003201fc86a853f12aa40b424a8010800b00cc0058abb001600c42c280250056154c00280271bda1d246988aab205a3b44249800106c20bd2018c4f3013d00ae005802b04e62ada002c57d0056001404180750066002c13984f30c1e100418b804d009201fc29991930a7e16140188493205a2dc45398b1d16ba0f1c2fe844b1add00c6279860f0802012418b828b088100160158075001615f42798001006201fc30790d5232614fc2c285a7010e40b424984951556114c00282370ae9021e0058033157501fe279825f1b7e16a4371406f819a09ea02ec0490d4601dc1718077045a01ba02dc4f300fe02fc0678227017500ae0058a84804b02740058025139a00ac4cc4025810e029c049800b00b636443a9870b004a0004242815b00ba1d6c26682b10362266415581811c0601d202ec49302e500960438d910ea61c2c3a48d310e961bd4375800b00b626943d28093092a200c76887310eb6119c1e283c9031a095402e80250d0e22443f089ae810f112c049405b8126002c0548033139a36443a587530dd61bd438588c90af602b4000808700b502b600588c902aa029a054c0930016111402d40a780162622051c3510001027600588c88127002c4df88c9007a25b202dce81135d010e2be80a9048d002e0058043007a016a021c0430125020604080008127016c46b848b0159014655c80a712a6028c51c809316b6000457c8b730052027402840ad80e209ea049caf91472024c453821a814f254c51c803f157101464a989cb114e29c451c803f006209c4102805105660b3c07140a3807a28e204ecb3d0036254a04ac08503f9024e542802b1571001e003870c808b001c022408b800e1eba041c007105502060038cb680fb001c37e4071800e2e4a037c00708e501b6003912880d7001c8914063800e1fd202bc0071a81014e00381da809b001c6b04049800e17c201dc00710ed00e6003862a8047120c0004021800e42840f8401585620052000c03b21ee115c0008ae715c6008c316802114a21804024804d0b06014c57285870a8203b41748cbd00720f0c1e782b1150235248b740538092008402685830076115c00090f70ab613cc0e090d5229a409a026c03b08ae000487b8ae715c601345708ac9078e008c0248029005e0bb41e08ae50ab613cc018820521a90136010803d0093) (ReplayFast.packedGroup 5 0x6c2c180228017002c0614001804a004c0738000804b0004005803e8003004c05080010121004e00980fe8047028c06880d300461d8c06f80a3109601e2008c493092a028a003c007000700ec0014007817600d407f40038006001c008806e800f030c001c003004a15f401b80cb0c1a00a40038064805315f40128043005200c430680370066002486d84470dd61c144cb8467092601a45b740299d5202ea012c57d004a000e0979021011e0a640398002804b00e405780ba803b08b41538287051245bc1a683b9055615f402080250052037400e80a501ad0076055801d0a7500a68b7834d0772017c6a44025845a0a9c14482ab069a02f404b90d701b61d8200cc02901f6030c00580be802700bc065400b801e01bc000c001000a003c005807b00d615ec00c854f014e0094006829d002607b4066828501ee31640f983731efd002e03e8001808a0f0c02480010ada033a000c00f000a002c03f800107ea009426e801880930114007804900ae02ca022c00f0092011402b80a6808b00140078075000201140338495001601fc1fa802505da438c025807b04ca006426e80ce8097002c007804500ea00040338495004a18048bc833f019e13cc86c85851ae2153c00c4049800200bc00780750092124c24a907f00cd0126007800b000215ec05385790166001403f82ed00ea2ec48714001801e0204002800b00fe15ec05382ed015e01c405980b1004a0164036800101c2019c249834b0aca0dd41558bb30db1002e00780190fc201ec012806310b6002c04f80cf0242019a022c00f00de00d6306829d046900be037800f801e00dc0978095045a02145b790210abe3d0c10d829900063454632824b039e39b471c8c16801f00f400780af0115003e0078035045a0b3463082ab011a17b401784f7018100d601d85b5001e15f411682cd18c2010415585ed0d463bcc27b853b04d21f7c1708ffd1fb5003e0078083007601140a68049001e038c02e80050052153c05b8035070614143af870f0de6439403b400f808a12540a9814d00960d348b7834b0b0a3c3437d87650c62003c30080cf010e09c402f404b809200ec022849502a6445c158857d02ae054c044800508ea012c27b81e5019e15542f5811311361d7c02a8b6f016a4592024c14d04e601140548495005e07641a6916f019e0d2c2c2800f20d23c32022c049008a08b4155804b00a5012601d804502a602c411684f30afa017c3518575013614ec0cc81fc808b01141398052808b001401d80490afa033c2768045009a1a2433e87350e2213fc75480c480f3034c06a87b280cb01e4013806480f3019401e809900ca)) (q (ReplayFast.packedGroup 2 0x8b42be802d04e2027402887890fd60af400e82ab048e053406e81e521ea1a9c8374005802600240068003002a005c04e8027050a02640648004801302fc001c0030012002c007811b00610026005800f0042002c00780010b6a00f4023802b001200c407180050172013c0f980430ebe004482580cf00b6) (ReplayFast.packedGroup 1 0x600143108000800b115c0004003852e0184000c019000602ec000800301b1000600380130012000c00b8005012602b400085b5003e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25314 : (runProg 6 (evenMask 217) (s25314,get4 s25314 0) p25314).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h64 h76 h84 h88 h90 h91 h100 h107 h114 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u24 := (R u88 Z1182 88)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u29 := (R u62 (R u30 (R u26 Z1507 26) 30) 62)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s25314 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4358 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z942,(R (R Z5242 u22 22) u32 32),Z942,Z942⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6796 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4638,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5513 u29 29) u32 32),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u126 Z2380 126),Z7082,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R (R Z4969 u14 14) u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u100 Z1753 100),(R Z5650 u32 32),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7592 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3757⟩,⟨⟨(R Z702 u94 94),(R (R Z5099 u84 84) u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1959,Z6022,Z1959,Z1959⟩,(R u126 Z2813 126),(R (R Z4099 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4414 u29 29),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z5275 u22 22),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2187,Z6865,Z2187,Z2187⟩,(R Z3120 u128 128)⟩,⟨⟨Z290,(R Z4676 u114 114),Z290,Z290⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5549 u29 29),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2428 107),(R Z7135 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3521⟩,⟨⟨Z484,(R (R Z4990 u14 14) u32 32),Z484,Z484⟩,⟨(R u100 Z1850 100),Z5745,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2645,(R Z7759 u28 28),Z2645,Z2645⟩,Z3789⟩,⟨⟨(R u71 Z739 71),(R Z5140 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1990 7),(R Z6362 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2859,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4458 u32 32),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1115 88),(R Z5310 u22 22),(R u88 Z1115 88),(R u88 Z1115 88)⟩,⟨(R u107 Z2241 107),Z6897,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 Z322 71),(R (R Z4910 u14 14) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1588,(R Z5584 u29 29),Z1588,Z1588⟩,⟨Z2451,(R Z7322 u28 28),Z2451,Z2451⟩,Z3633⟩,⟨⟨(R u12 Z553 12),(R Z5034 u14 14),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u100 Z1866 100),Z5781,(R u100 Z1866 100),(R u100 Z1866 100)⟩,Z2667,Z3835⟩,⟨⟨Z804,(R Z5173 u84 84),Z804,Z804⟩,⟨Z2024,(R Z6558 u28 28),Z2024,Z2024⟩,Z2910,(R (R Z4200 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4567 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5468 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2310,Z6978,Z2310,Z2310⟩,Z3353⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4931 u14 14) u22 22) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1698 65),(R Z5625 u32 32),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),(R Z7451 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3689⟩,⟨⟨Z644,(R (R (R Z5059 u22 22) u29 29) u84 84),Z644,Z644⟩,⟨(R u117 Z1905 117),Z5845,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2746 117),Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5219 u22 22) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z2069 100),Z6731,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u121 Z2952 121),(R Z4246 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4371 u29 29) u32 32),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z5260 u22 22),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u121 Z2128 121),Z6802,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4644,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1280 121),(R (R Z5519 u29 29) u32 32),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2388 126),Z7090,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3449⟩,⟨⟨(R u65 Z424 65),(R (R Z4974 u14 14) u29 29),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1788 u36 36),(R Z5711 u114 114),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2619,(R Z7596 u28 28),Z2619,Z2619⟩,Z3761⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5109 u29 29) u84 84) u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1969,(R Z6062 u28 28),Z1969,Z1969⟩,Z2831,(R Z4114 u14 14)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4427 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5290 u22 22),Z1054,Z1054⟩,⟨(R u107 Z2222 107),Z6884,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z294,(R Z4691 u114 114),Z294,Z294⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5564 u29 29),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z7163,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3564⟩,⟨⟨(R Z491 u90 90),(R Z5009 u14 14),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u100 Z1854 100),(R Z5762 u114 114),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2649,(R Z7768 u28 28),Z2649,Z2649⟩,Z3821⟩,⟨⟨(R u71 Z746 71),(R Z5145 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1996 7),Z6394,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u117 Z2864 117),(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4463 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R (R Z5424 u29 29) u91 91),Z1129,Z1129⟩,⟨(R u12 Z2258 12),Z6913,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3318⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4915 u14 14) u84 84) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1600 u91 91),(R Z5600 u32 32),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2472,Z7373,Z2472,Z2472⟩,Z3644⟩,⟨⟨(R u12 Z561 12),(R Z5039 u14 14),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u100 Z1870 100),Z5788,(R u100 Z1870 100),(R u100 Z1870 100)⟩,Z2673,Z3858⟩,⟨⟨Z811,(R (R Z5180 u84 84) u114 114),Z811,Z811⟩,⟨Z2045,Z6646,Z2045,Z2045⟩,(R u88 Z2920 88),(R Z4213 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4578,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5488 u91 91) u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7012,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3375⟩,⟨⟨(R u88 (R u71 Z363 71) 88),(R (R Z4936 u14 14) u22 22),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,⟨Z1712,(R Z5630 u32 32),Z1712,Z1712⟩,⟨(R Z2506 u128 128),(R Z7524 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3707⟩,⟨⟨Z650,(R (R Z5065 u22 22) u84 84),Z650,Z650⟩,⟨Z1919,(R Z5854 u114 114),Z1919,Z1919⟩,(R u117 Z2758 117),(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R u26 Z879 26),(R (R Z5224 u22 22) u29 29),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u100 Z2073 100),(R Z6738 u28 28),(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u121 Z2957 121),(R (R Z4315 u29 29) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4390 u29 29),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z974,(R Z5265 u22 22),Z974,Z974⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6839 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3071⟩,⟨⟨(R Z269 u14 14),Z4654,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1358,(R (R Z5536 u29 29) u114 114),Z1358,Z1358⟩,⟨(R u126 Z2394 126),Z7098,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u65 Z431 65),(R (R Z4980 u14 14) u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z5733,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2632,Z7619,Z2632,Z2632⟩,Z3776⟩,⟨⟨(R u7 Z716 7),(R (R Z5114 u29 29) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1974,(R Z6194 u28 28),Z1974,Z1974⟩,Z2850,(R (R Z4122 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4438 u32 32),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R Z5296 u22 22),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u107 Z2233 107),Z6888,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z304 7),Z4704,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1553,(R Z5570 u29 29),Z1553,Z1553⟩,⟨Z2437,Z7211,Z2437,Z2437⟩,Z3572⟩,⟨⟨(R u12 Z499 12),(R (R Z5015 u14 14) u114 114),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u100 Z1858 100),Z5769,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z2658,Z3825⟩,⟨⟨Z758,(R Z5152 u84 84),Z758,Z758⟩,⟨(R u71 Z2012 71),(R Z6454 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2869,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4514,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z5435 u32 32) u91 91),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2271 107),Z6938,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3326⟩,⟨⟨(R u71 Z331 71),(R (R Z4920 u14 14) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1638,(R Z5607 u32 32),Z1638,Z1638⟩,⟨(R (R Z2480 u46 46) u64 64),Z7407,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R Z625 u29 29),(R (R Z5044 u14 14) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1893,(R Z5827 u114 114),Z1893,Z1893⟩,Z2681,Z3862⟩,⟨⟨(R u65 Z840 65),(R Z5185 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z2057 100),Z6710,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z2940 57),(R Z4223 u22 22)⟩⟩,⟨⟨⟨Z153,Z4584,Z153,Z153⟩,⟨(R u88 Z1222 88),(R (R Z5497 u91 91) u114 114),(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨Z2336,Z7040,Z2336,Z2336⟩,Z3382⟩,⟨⟨(R u71 Z367 71),(R (R Z4956 u14 14) u91 91),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1734 u36 36),(R Z5636 u32 32),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u57 Z2516 57),(R Z7530 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3715⟩,⟨⟨Z682,(R (R Z5070 u22 22) u84 84),Z682,Z682⟩,⟨Z1931,(R Z5861 u114 114),Z1931,Z1931⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4056 u14 14) u22 22)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5229 u22 22) u29 29) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z2080,Z6751,Z2080,Z2080⟩,(R (R u121 Z2964 121) u125 125),(R Z4338 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4402 u29 29),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z994 u28 28),(R Z5270 u22 22),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z2177,Z6852,Z2177,Z2177⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z286,Z4667,Z286,Z286⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5544 u29 29),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2411,Z7103,Z2411,Z2411⟩,Z3509⟩,⟨⟨(R u26 Z450 26),(R (R (R Z4985 u14 14) u32 32) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u100 Z1846 100),(R Z5740 u114 114),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2640,(R Z7746 u28 28),Z2640,Z2640⟩,Z3783⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5121 u32 32) u84 84) u114 114),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1981 7),Z6270,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u117 Z2854 117),(R (R Z4140 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4447 u32 32) u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1105 88),(R (R Z5301 u22 22) u114 114),(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨(R u107 Z2237 107),Z6893,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3255⟩,⟨⟨(R u71 Z318 71),Z4730,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1578 u32 32),(R (R Z5575 u29 29) u114 114),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2441,(R Z7253 u28 28),Z2441,Z2441⟩,Z3610⟩,⟨⟨(R u12 Z547 12),(R Z5020 u14 14),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u100 Z1862 100),(R Z5774 u114 114),(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2663,Z3829⟩,⟨⟨Z794,(R Z5165 u84 84),Z794,Z794⟩,⟨(R u71 Z2019 71),(R Z6542 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2899 u54 54) u64 64),(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R Z5459 u91 91),(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u100 Z2279 100),(R Z6949 u28 28),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3337⟩,⟨⟨(R u7 Z335 7),(R (R Z4926 u14 14) u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1663 1),(R Z5612 u32 32),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z7419,Z2489,Z2489⟩,Z3671⟩,⟨⟨Z632,(R Z5049 u14 14),Z632,Z632⟩,⟨Z1899,(R Z5838 u114 114),Z1899,Z1899⟩,(R u100 Z2698 100),Z3875⟩,⟨⟨(R u65 Z849 65),(R (R Z5211 u22 22) u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z2062 100),Z6723,(R u100 Z2062 100),(R u100 Z2062 100)⟩,(R u57 Z2947 57),(R (R Z4231 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4627 u114 114),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u88 (R Z1229 u84 84) 88),(R Z5502 u91 91),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,⟨(R Z2345 u125 125),Z7068,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3388⟩,⟨⟨Z387,(R (R Z4964 u14 14) u91 91),Z387,Z387⟩,⟨(R u100 Z1739 100),(R (R Z5641 u32 32) u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7588 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3738⟩,⟨⟨Z691,(R (R Z5092 u84 84) u91 91),Z691,Z691⟩,⟨(R (R Z1949 u46 46) u54 54),Z5868,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u117 Z2800 117) 126),(R (R Z4072 u14 14) u32 32)⟩,⟨⟨Z926,(R (R Z5237 u22 22) u32 32),Z926,Z926⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6783 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z3019 57),(R (R Z4348 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4362 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R (R Z5244 u22 22) u32 32),Z943,Z943⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6799,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4640,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u88 (R Z1234 u84 84) 88),(R (R Z5514 u29 29) u32 32),(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u126 Z2382 126),Z7086,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3441⟩,⟨⟨(R u65 Z418 65),(R (R Z4971 u14 14) u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1763 u114 114),(R Z5651 u32 32),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7593 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3758⟩,⟨⟨(R Z703 u94 94),(R (R Z5104 u29 29) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,(R u126 Z2818 126),(R (R Z4100 u14 14) u114 114)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4415 u29 29),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5276 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨Z2188,Z6869,Z2188,Z2188⟩,(R Z3123 u128 128)⟩,⟨⟨Z291,(R Z4683 u114 114),Z291,Z291⟩,⟨Z1485,(R Z5550 u29 29),Z1485,Z1485⟩,⟨Z2429,Z7154,Z2429,Z2429⟩,Z3524⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5005 u14 14),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u100 Z1851 100),Z5746,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2646,(R Z7761 u28 28),Z2646,Z2646⟩,Z3799⟩,⟨⟨(R u71 Z740 71),(R Z5141 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1992 7),Z6370,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2860,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4459 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1118 88),(R Z5312 u22 22),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2242,Z6898,Z2242,Z2242⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z324 71),(R (R Z4911 u14 14) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1589,(R Z5585 u29 29),Z1589,Z1589⟩,⟨Z2454,Z7338,Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u12 Z555 12),(R Z5035 u14 14),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u100 Z1867 100),Z5782,(R u100 Z1867 100),(R u100 Z1867 100)⟩,Z2668,Z3837⟩,⟨⟨(R Z805 u76 76),(R Z5175 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z2030,(R Z6562 u28 28),Z2030,Z2030⟩,(R u88 Z2911 88),(R (R Z4203 u22 22) u32 32)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4568 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5470 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6997 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3359⟩,⟨⟨(R u7 Z343 7),(R (R Z4932 u14 14) u22 22),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1703 65),(R (R Z5626 u32 32) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2503 u128 128),Z7479,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3690⟩,⟨⟨Z646,(R (R (R Z5060 u22 22) u32 32) u84 84),Z646,Z646⟩,⟨(R u117 Z1909 117),Z5846,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u117 Z2748 117),Z3884⟩,⟨⟨Z859,(R (R Z5220 u22 22) u91 91),Z859,Z859⟩,⟨Z2070,Z6733,Z2070,Z2070⟩,(R u121 Z2953 121),(R Z4247 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4378 u29 29),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5261 u22 22),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2145,(R Z6808 u28 28),Z2145,Z2145⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4646,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5520 u29 29) u32 32),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2390 126),Z7091,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3475⟩,⟨⟨(R u65 Z427 65),(R (R Z4976 u14 14) u29 29),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5712,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2620,Z7603,Z2620,Z2620⟩,Z3762⟩,⟨⟨(R u7 Z710 7),(R (R Z5110 u29 29) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1971,Z6094,Z1971,Z1971⟩,Z2834,(R Z4115 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4430 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),(R Z5291 u22 22),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u107 Z2224 107),Z6885,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨Z295,Z4699,Z295,Z295⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5566 u29 29) u114 114),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u107 Z2433 107),Z7169,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3568⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5010 u14 14),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u100 Z1855 100),Z5765,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2651,Z7804,Z2651,Z2651⟩,Z3822⟩,⟨⟨(R u71 Z748 71),(R Z5147 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u117 Z2865 117),(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4466 u32 32),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5425 u29 29) u91 91) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2261 12),Z6920,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3319⟩,⟨⟨(R u71 Z328 71),(R (R Z4916 u14 14) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1604 u91 91),(R Z5601 u32 32),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7401 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3645⟩,⟨⟨(R u12 Z564 12),(R Z5040 u14 14),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1871,(R Z5823 u114 114),Z1871,Z1871⟩,Z2675,Z3859⟩,⟨⟨(R u1 Z814 1),(R (R Z5181 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2052 u36 36),Z6666,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u88 Z2923 88),(R Z4214 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4580,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u88 Z1210 88),(R Z5489 u91 91),(R u88 Z1210 88),(R u88 Z1210 88)⟩,⟨Z2323,Z7023,Z2323,Z2323⟩,Z3376⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4952 u14 14) u29 29) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1717,(R Z5631 u32 32),Z1717,Z1717⟩,⟨Z2507,(R Z7526 u28 28),Z2507,Z2507⟩,Z3708⟩,⟨⟨Z651,(R (R Z5066 u22 22) u84 84),Z651,Z651⟩,⟨Z1924,(R Z5855 u114 114),Z1924,Z1924⟩,(R u117 Z2761 117),(R (R Z4052 u14 14) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5225 u22 22) u29 29),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z2074 100),Z6739,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u121 Z2961 121),(R (R Z4318 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4394 u29 29),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5266 u22 22),Z980,Z980⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6841 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R Z270 u22 22),Z4655,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1363 u28 28),(R Z5539 u29 29),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z7099,Z2401,Z2401⟩,Z3503⟩,⟨⟨Z436,(R (R Z4981 u14 14) u32 32),Z436,Z436⟩,⟨(R u107 (R u100 Z1796 100) 107),Z5735,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2635,Z7623,Z2635,Z2635⟩,Z3778⟩,⟨⟨(R u7 Z719 7),(R (R Z5116 u32 32) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1975,Z6246,Z1975,Z1975⟩,(R Z2851 u53 53),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4439 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R Z5297 u22 22),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u107 Z2234 107),Z6889,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u7 Z315 7),Z4707,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1571,(R Z5571 u29 29),Z1571,Z1571⟩,⟨(R u107 Z2438 107),(R Z7217 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3574⟩,⟨⟨(R Z519 u43 43),(R Z5016 u14 14),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u100 Z1859 100),Z5771,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2660,Z3826⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R Z5154 u84 84),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u71 Z2013 71),Z6474,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2876,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4515,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R (R Z5441 u32 32) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6940,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3327⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4922 u14 14) u22 22) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u88 Z1640 88),(R Z5609 u32 32),(R u88 Z1640 88),(R u88 Z1640 88)⟩,⟨Z2481,(R Z7413 u28 28),Z2481,Z2481⟩,Z3661⟩,⟨⟨Z628,(R (R Z5045 u14 14) u114 114),Z628,Z628⟩,⟨(R Z1894 u53 53),Z5830,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2684,Z3863⟩,⟨⟨(R u65 Z843 65),(R Z5186 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2058,Z6713,Z2058,Z2058⟩,(R u57 Z2941 57),(R Z4227 u22 22)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4586,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u88 Z1223 88),(R (R Z5498 u91 91) u114 114),(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨Z2339,(R Z7043 u28 28),Z2339,Z2339⟩,Z3384⟩,⟨⟨(R u88 (R u71 Z368 71) 88),(R (R Z4958 u14 14) u91 91),(R u88 (R u71 Z368 71) 88),(R u88 (R u71 Z368 71) 88)⟩,⟨(R Z1735 u36 36),(R Z5637 u32 32),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7542,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩,⟨⟨Z683,(R (R Z5071 u22 22) u84 84),Z683,Z683⟩,⟨Z1937,(R Z5862 u114 114),Z1937,Z1937⟩,(R (R u117 Z2769 117) u125 125),(R (R Z4066 u14 14) u29 29)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R Z5233 u22 22) u29 29),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,(R u126 (R u121 Z2992 121) 126),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4403 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z995 u24 24) u28 28),(R (R Z5271 u22 22) u114 114),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2183,Z6857,Z2183,Z2183⟩,Z3106⟩,⟨⟨Z287,Z4670,Z287,Z287⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5545 u29 29) u114 114),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R Z2423 u43 43),Z7104,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3512⟩,⟨⟨(R u26 (R u12 Z456 12) 26),(R (R Z4986 u14 14) u32 32),(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u100 Z1847 100),(R Z5741 u114 114),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2642,(R Z7752 u28 28),Z2642,Z2642⟩,Z3784⟩,⟨⟨(R u7 Z725 7),(R (R Z5124 u32 32) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1984 7),Z6294,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u117 Z2855 117),(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4448 u32 32) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1106 88),(R (R Z5302 u22 22) u114 114),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨(R u107 Z2238 107),Z6894,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3257⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4904 u14 14) u22 22) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1581,(R (R Z5576 u29 29) u114 114),Z1581,Z1581⟩,⟨Z2443,(R Z7255 u28 28),Z2443,Z2443⟩,Z3613⟩,⟨⟨(R u12 Z548 12),(R (R Z5030 u14 14) u114 114),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u100 Z1863 100),(R Z5776 u114 114),(R u100 Z1863 100),(R u100 Z1863 100)⟩,Z2664,Z3830⟩,⟨⟨Z798,(R (R Z5166 u84 84) u114 114),Z798,Z798⟩,⟨(R u71 Z2021 71),(R Z6546 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2900 u24 24) u54 54) u64 64),(R Z4186 u84 84)⟩⟩,⟨⟨⟨Z87,Z4558,Z87,Z87⟩,⟨(R u88 (R u71 Z1163 71) 88),(R Z5461 u91 91),(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,⟨(R u100 Z2282 100),(R Z6961 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3341⟩,⟨⟨(R u7 Z336 7),(R (R Z4927 u14 14) u22 22),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1666 1),(R Z5614 u32 32),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2493,Z7430,Z2493,Z2493⟩,Z3672⟩,⟨⟨Z635,(R Z5054 u14 14),Z635,Z635⟩,⟨(R u117 Z1900 117),(R Z5841 u114 114),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u100 Z2700 100),Z3880⟩,⟨⟨(R u65 Z851 65),(R (R Z5212 u22 22) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2064,Z6725,Z2064,Z2064⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4234 u22 22)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4628 u114 114),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R Z1230 u84 84) 88),(R Z5508 u91 91),(R u88 (R Z1230 u84 84) 88),(R u88 (R Z1230 u84 84) 88)⟩,⟨(R Z2346 u125 125),Z7069,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3390⟩,⟨⟨(R u1 Z389 1),(R (R Z4965 u14 14) u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u100 Z1740 100),(R Z5644 u32 32),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7589 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3739⟩,⟨⟨Z693,(R (R Z5095 u84 84) u91 91),Z693,Z693⟩,⟨Z1954,Z5872,Z1954,Z1954⟩,(R u126 (R u117 Z2806 117) 126),(R Z4082 u14 14)⟩,⟨⟨Z938,(R (R Z5239 u22 22) u32 32),Z938,Z938⟩,⟨(R u121 Z2115 121),Z6786,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3020 57),(R Z4350 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4366 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z5245 u22 22) u32 32),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6800,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4642,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R (R Z5515 u29 29) u32 32) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u126 Z2384 126),Z7087,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3443⟩,⟨⟨(R u65 Z421 65),(R (R Z4972 u14 14) u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1765,(R Z5652 u32 32),Z1765,Z1765⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z7594 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3759⟩,⟨⟨(R Z704 u94 94),(R (R Z5105 u29 29) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1966,Z6038,Z1966,Z1966⟩,Z2825,(R Z4102 u14 14)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4416 u29 29),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R Z1047 u22 22) u29 29) u53 53),(R (R Z5286 u22 22) u114 114),(R (R (R Z1047 u22 22) u29 29) u53 53),(R (R (R Z1047 u22 22) u29 29) u53 53)⟩,⟨(R u107 Z2219 107),Z6870,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u126 Z3204 126)⟩,⟨⟨Z292,(R Z4684 u114 114),Z292,Z292⟩,⟨Z1487,(R (R Z5560 u29 29) u114 114),Z1487,Z1487⟩,⟨Z2430,Z7155,Z2430,Z2430⟩,Z3525⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5006 u14 14) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u100 Z1852 100),Z5750,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2647,(R Z7764 u28 28),Z2647,Z2647⟩,Z3800⟩,⟨⟨(R u71 Z742 71),(R (R Z5142 u84 84) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1993 7),Z6374,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u117 Z2862 117),(R (R Z4165 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4460 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R (R Z5420 u29 29) u91 91),Z1121,Z1121⟩,⟨Z2254,Z6899,Z2254,Z2254⟩,(R Z3263 u125 125)⟩,⟨⟨(R u71 Z325 71),(R (R Z4913 u14 14) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1594,(R Z5586 u29 29),Z1594,Z1594⟩,⟨Z2459,Z7340,Z2459,Z2459⟩,Z3641⟩,⟨⟨(R u12 Z557 12),(R (R Z5036 u14 14) u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u100 Z1868 100),Z5786,(R u100 Z1868 100),(R u100 Z1868 100)⟩,Z2670,Z3840⟩,⟨⟨(R Z806 u76 76),(R Z5176 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z2032,Z6594,Z2032,Z2032⟩,(R u88 Z2914 88),(R Z4209 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4570,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5472 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6999 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3372⟩,⟨⟨(R u71 Z361 71),(R (R Z4934 u14 14) u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1704 65),(R Z5627 u32 32),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u128 128),(R Z7491 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3691⟩,⟨⟨Z647,(R (R Z5062 u22 22) u84 84),Z647,Z647⟩,⟨(R u117 Z1911 117),Z5850,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u117 Z2755 117),Z3885⟩,⟨⟨Z864,(R (R Z5221 u22 22) u91 91),Z864,Z864⟩,⟨Z2071,Z6734,Z2071,Z2071⟩,(R u121 Z2955 121),(R Z4248 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4380 u29 29),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R (R Z5262 u22 22) u114 114),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2151,Z6813,Z2151,Z2151⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4650 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z5532 u29 29),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u126 Z2391 126),Z7094,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3498⟩,⟨⟨(R u65 Z428 65),(R (R Z4977 u14 14) u29 29),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5715,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2623,Z7608,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u7 Z713 7),(R (R Z5112 u29 29) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1972,(R Z6130 u28 28),Z1972,Z1972⟩,Z2842,(R Z4116 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4431 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1058 117),(R (R Z5292 u22 22) u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u107 Z2225 107),Z6886,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3211⟩,⟨⟨Z296,Z4702,Z296,Z296⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5567 u29 29),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u107 Z2434 107),(R Z7192 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3569⟩,⟨⟨Z493,(R Z5011 u14 14),Z493,Z493⟩,⟨(R u100 Z1856 100),Z5766,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2656,Z7823,Z2656,Z2656⟩,Z3823⟩,⟨⟨(R u71 Z749 71),(R Z5150 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u71 Z2007 71),Z6430,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u117 Z2866 117),(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4467 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z5432 u32 32) u91 91),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2269 107),Z6926,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3323⟩,⟨⟨(R u71 Z329 71),(R (R Z4918 u14 14) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1605 u91 91),(R Z5603 u32 32),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7403,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3647⟩,⟨⟨Z599,(R Z5041 u14 14),Z599,Z599⟩,⟨Z1873,(R Z5825 u114 114),Z1873,Z1873⟩,Z2677,Z3860⟩,⟨⟨(R u1 Z817 1),(R (R Z5182 u84 84) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z2053 u36 36),Z6682,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z2925 u128 128),(R Z4215 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4582,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u88 Z1212 88),(R Z5493 u91 91),(R u88 Z1212 88),(R u88 Z1212 88)⟩,⟨Z2332,Z7038,Z2332,Z2332⟩,Z3378⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4953 u14 14) u32 32) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1729,(R Z5633 u32 32),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z7527 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨Z679,(R (R (R Z5067 u22 22) u84 84) u114 114),Z679,Z679⟩,⟨Z1925,(R Z5856 u114 114),Z1925,Z1925⟩,(R u117 Z2764 117),(R (R Z4054 u14 14) u22 22)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z5227 u22 22) u29 29),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u100 Z2075 100),Z6744,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R u121 Z2962 121),(R (R Z4319 u32 32) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4398 u29 29) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R Z5267 u22 22),Z986,Z986⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6844 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z4662,(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1365 u28 28),(R Z5540 u29 29),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,Z7100,Z2404,Z2404⟩,Z3505⟩,⟨⟨Z440,(R (R Z4983 u14 14) u32 32),Z440,Z440⟩,⟨(R u100 Z1797 100),Z5736,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2637,(R Z7650 u28 28),Z2637,Z2637⟩,Z3780⟩,⟨⟨(R u7 Z720 7),(R (R Z5117 u32 32) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1976,(R Z6254 u28 28),Z1976,Z1976⟩,(R u117 Z2852 117),(R (R Z4136 u29 29) u84 84)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4443 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z5298 u22 22) u114 114),Z1070,Z1070⟩,⟨(R u107 Z2235 107),(R Z6891 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u7 Z316 7),Z4722,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1572,(R (R Z5572 u29 29) u114 114),Z1572,Z1572⟩,⟨(R u107 Z2439 107),Z7223,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3575⟩,⟨⟨(R u107 Z532 107),(R Z5018 u14 14),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u100 Z1860 100),Z5772,(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z2661,Z3827⟩,⟨⟨Z787,(R Z5155 u84 84),Z787,Z787⟩,⟨(R u71 Z2016 71),(R Z6534 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2878,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4522,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5457 u91 91),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2274 107),Z6941,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3328⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4923 u14 14) u22 22) u29 29),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u88 Z1649 88),(R Z5610 u32 32),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2485,Z7415,Z2485,Z2485⟩,Z3663⟩,⟨⟨Z629,(R (R Z5046 u14 14) u114 114),Z629,Z629⟩,⟨(R Z1895 u53 53),Z5835,(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R Z2687 u36 36),Z3866⟩,⟨⟨(R u65 Z845 65),(R Z5190 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2059,Z6717,Z2059,Z2059⟩,(R u57 Z2945 57),(R (R Z4229 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4623,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u88 Z1224 88),(R Z5500 u91 91),(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R Z2342 u125 125),Z7049,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3385⟩,⟨⟨(R u71 Z369 71),(R (R Z4959 u14 14) u91 91),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1736 u36 36),(R (R Z5638 u32 32) u114 114),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2547 121),Z7557,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3735⟩,⟨⟨Z687,(R (R Z5072 u22 22) u84 84),Z687,Z687⟩,⟨(R (R Z1945 u46 46) u54 54),Z5866,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4068 u14 14) u29 29)⟩,⟨⟨Z919,(R (R Z5234 u22 22) u29 29),Z919,Z919⟩,⟨(R u57 Z2089 57),Z6760,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4346 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4410 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z996 u24 24) u28 28),(R Z5272 u22 22),(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2185,Z6858,Z2185,Z2185⟩,(R Z3118 u128 128)⟩,⟨⟨Z288,(R Z4674 u114 114),Z288,Z288⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5546 u29 29),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R Z2426 u43 43),(R Z7131 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3515⟩,⟨⟨(R u26 Z460 26),(R (R Z4988 u14 14) u32 32),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u100 Z1848 100),(R Z5742 u114 114),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2643,(R Z7753 u28 28),Z2643,Z2643⟩,Z3786⟩,⟨⟨(R u71 Z733 71),(R (R Z5125 u32 32) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u7 Z1986 7),(R Z6310 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2856,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4450 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z5305 u22 22),Z1108,Z1108⟩,⟨(R u107 Z2239 107),Z6895,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4906 u14 14) u84 84) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1582,(R Z5579 u29 29),Z1582,Z1582⟩,⟨(R u107 Z2444 107),Z7283,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3620⟩,⟨⟨(R u12 Z550 12),(R Z5031 u14 14),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u100 Z1864 100),(R Z5777 u114 114),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2665,Z3831⟩,⟨⟨Z799,(R Z5167 u84 84),Z799,Z799⟩,⟨(R u71 Z2022 71),(R Z6550 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z2904 u24 24) u54 54) u64 64),(R (R Z4195 u22 22) u91 91)⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨(R u88 (R u71 Z1165 71) 88),(R Z5466 u91 91),(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u100 Z2285 100),Z6967,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R (R Z4929 u14 14) u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u1 Z1672 1),(R Z5615 u32 32),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,(R Z7446 u28 28),Z2495,Z2495⟩,Z3674⟩,⟨⟨Z638,(R Z5055 u14 14),Z638,Z638⟩,⟨Z1902,(R Z5842 u114 114),Z1902,Z1902⟩,(R u100 Z2709 100),Z3881⟩,⟨⟨(R u65 Z853 65),(R (R Z5215 u22 22) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z2067 100),Z6726,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u121 Z2949 121),(R Z4235 u22 22)⟩⟩,⟨⟨⟨Z194,Z4630,Z194,Z194⟩,⟨(R u88 (R Z1231 u84 84) 88),(R (R Z5510 u29 29) u32 32),(R u88 (R Z1231 u84 84) 88),(R u88 (R Z1231 u84 84) 88)⟩,⟨(R Z2347 u125 125),(R Z7072 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3425⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4966 u14 14) u29 29) u32 32),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u100 Z1749 100),(R Z5645 u32 32),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2576,(R Z7590 u28 28),Z2576,Z2576⟩,Z3754⟩,⟨⟨(R Z699 u94 94),(R (R (R Z5096 u84 84) u91 91) u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1955,Z5970,Z1955,Z1955⟩,(R u126 (R u117 Z2807 117) 126),(R Z4084 u14 14)⟩,⟨⟨Z940,(R (R Z5240 u22 22) u32 32),Z940,Z940⟩,⟨(R u121 Z2117 121),Z6787,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57),(R Z4351 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4367 u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5258 u22 22),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2126 121),Z6801,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4643,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1279 121),(R (R Z5516 u29 29) u32 32),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2386 126),Z7088,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3446⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4973 u14 14) u29 29) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1787 u36 36) u43 43),Z5710,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2613,(R Z7595 u28 28),Z2613,Z2613⟩,Z3760⟩,⟨⟨Z705,(R (R Z5108 u29 29) u84 84),Z705,Z705⟩,⟨Z1968,Z6046,Z1968,Z1968⟩,Z2830,(R Z4103 u14 14)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4418 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R Z5289 u22 22),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u107 Z2221 107),Z6874,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 Z3205 126)⟩,⟨⟨Z293,(R Z4688 u114 114),Z293,Z293⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5563 u29 29),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2431,Z7158,Z2431,Z2431⟩,Z3563⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5007 u14 14),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u100 Z1853 100),Z5752,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2648,(R Z7766 u28 28),Z2648,Z2648⟩,Z3820⟩,⟨⟨(R u71 Z745 71),(R Z5143 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1995 7),Z6382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u117 Z2863 117),(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4462 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u94 94),(R (R Z5421 u29 29) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u12 Z2255 12),Z6900,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3317⟩,⟨⟨(R u71 Z326 71),(R (R Z4914 u14 14) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1595,(R Z5598 u32 32),Z1595,Z1595⟩,⟨Z2463,(R Z7360 u28 28),Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u12 Z559 12),(R Z5037 u14 14),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u100 Z1869 100),Z5787,(R u100 Z1869 100),(R u100 Z1869 100)⟩,Z2671,Z3854⟩,⟨⟨(R Z809 u76 76),(R (R Z5178 u84 84) u114 114),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2044,Z6622,Z2044,Z2044⟩,(R u88 Z2917 88),(R Z4211 u22 22)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4571,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5482 u91 91) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7005,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3373⟩,⟨⟨(R u71 Z362 71),(R (R Z4935 u14 14) u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1706,(R Z5629 u32 32),Z1706,Z1706⟩,⟨(R Z2505 u128 128),(R Z7522 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3696⟩,⟨⟨Z649,(R (R Z5063 u22 22) u84 84),Z649,Z649⟩,⟨(R u117 Z1914 117),Z5852,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2757 117),Z3955⟩,⟨⟨(R u26 Z866 26),(R (R (R Z5222 u22 22) u29 29) u32 32),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z2072,Z6735,Z2072,Z2072⟩,(R u121 Z2956 121),(R Z4251 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4382 u29 29),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z973,(R Z5263 u22 22),Z973,Z973⟩,⟨(R (R Z2157 u46 46) u58 58),Z6814,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4652 u114 114),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5535 u29 29),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 Z2393 126),(R Z7097 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R u65 Z430 65),(R (R Z4978 u14 14) u29 29),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1791 u43 43),Z5716,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2629,Z7614,Z2629,Z2629⟩,Z3775⟩,⟨⟨(R u7 Z714 7),(R (R Z5113 u29 29) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1973,Z6162,Z1973,Z1973⟩,(R Z2848 u53 53),(R Z4118 u14 14)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4432 u32 32),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R Z5293 u22 22),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u107 Z2226 107),Z6887,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3231⟩,⟨⟨Z297,Z4703,Z297,Z297⟩,⟨(R Z1499 u125 125),(R Z5569 u29 29),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2435,Z7198,Z2435,Z2435⟩,Z3570⟩,⟨⟨(R u12 Z496 12),(R Z5014 u14 14),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u100 Z1857 100),(R Z5768 u114 114),(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2657,Z3824⟩,⟨⟨(R u71 Z751 71),(R (R Z5151 u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u71 Z2010 71),Z6442,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2868,(R Z4171 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4513,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R (R Z5433 u32 32) u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6933,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3325⟩,⟨⟨(R u71 Z330 71),(R (R Z4919 u14 14) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u88 Z1637 88),(R Z5606 u32 32),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7406,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5042 u14 14) u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1876,(R Z5826 u114 114),Z1876,Z1876⟩,Z2679,Z3861⟩,⟨⟨(R u1 Z823 1),(R Z5184 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2055 u36 36),Z6702,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2939 57),(R Z4222 u22 22)⟩⟩,⟨⟨⟨Z141,Z4583,Z141,Z141⟩,⟨(R u88 Z1217 88),(R (R Z5496 u91 91) u114 114),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2334,Z7039,Z2334,Z2334⟩,Z3380⟩,⟨⟨(R u88 (R u71 Z366 71) 88),(R (R Z4955 u14 14) u91 91),(R u88 (R u71 Z366 71) 88),(R u88 (R u71 Z366 71) 88)⟩,⟨Z1730,(R Z5635 u32 32),Z1730,Z1730⟩,⟨(R u57 Z2515 57),(R Z7529 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3713⟩,⟨⟨Z680,(R (R Z5068 u22 22) u84 84),Z680,Z680⟩,⟨Z1928,(R Z5860 u114 114),Z1928,Z1928⟩,(R (R u117 Z2766 117) u125 125),(R (R Z4055 u14 14) u22 22)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R (R Z5228 u22 22) u29 29),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z2076,Z6749,Z2076,Z2076⟩,(R u121 Z2963 121),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4399 u29 29) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5269 u22 22),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2175,(R Z6846 u28 28),Z2175,Z2175⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z285,Z4666,Z285,Z285⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5541 u29 29),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨Z2409,Z7102,Z2409,Z2409⟩,Z3506⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R (R Z4984 u14 14) u32 32),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R u107 (R u100 Z1799 100) 107),(R Z5738 u114 114),(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2638,Z7663,Z2638,Z2638⟩,Z3782⟩,⟨⟨(R u7 Z722 7),(R (R Z5120 u32 32) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1977,Z6258,Z1977,Z1977⟩,(R u117 Z2853 117),(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4446 u32 32) u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1103 88),(R (R Z5300 u22 22) u114 114),(R u88 Z1103 88),(R u88 Z1103 88)⟩,⟨(R u107 Z2236 107),Z6892,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3254⟩,⟨⟨(R u7 Z317 7),Z4724,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5574 u29 29) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨(R u107 Z2440 107),(R Z7250 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3577⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5019 u14 14),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u100 Z1861 100),Z5773,(R u100 Z1861 100),(R u100 Z1861 100)⟩,Z2662,Z3828⟩,⟨⟨Z788,(R Z5156 u84 84),Z788,Z788⟩,⟨(R u71 Z2018 71),(R Z6538 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2884,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4535,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R (R Z5458 u91 91) u114 114),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6942,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3335⟩,⟨⟨Z334,(R (R (R Z4924 u14 14) u22 22) u32 32),Z334,Z334⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5611 u32 32) u114 114),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2487,Z7417,Z2487,Z2487⟩,Z3670⟩,⟨⟨Z631,(R Z5048 u14 14),Z631,Z631⟩,⟨(R Z1897 u53 53),Z5837,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R Z2689 u36 36),Z3868⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5209 u22 22) u32 32) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z2061 100),Z6718,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u57 Z2946 57),(R (R Z4230 u22 22) u114 114)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4626 u114 114),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1228 88),(R Z5501 u91 91),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2344 u125 125),(R Z7058 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3386⟩,⟨⟨(R u88 (R u71 Z370 71) 88),(R (R Z4961 u14 14) u91 91),(R u88 (R u71 Z370 71) 88),(R u88 (R u71 Z370 71) 88)⟩,⟨(R Z1738 u36 36),(R (R Z5640 u32 32) u114 114),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2548 121),(R Z7568 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3737⟩,⟨⟨Z689,(R (R Z5091 u84 84) u91 91),Z689,Z689⟩,⟨(R (R Z1948 u46 46) u54 54),Z5867,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4071 u14 14) u32 32)⟩,⟨⟨Z922,(R (R Z5236 u22 22) u32 32),Z922,Z922⟩,⟨(R u57 Z2093 57),Z6779,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3018,(R (R Z4347 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4412 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1023,(R Z5274 u22 22),Z1023,Z1023⟩,⟨Z2186,Z6864,Z2186,Z2186⟩,(R Z3119 u128 128)⟩,⟨⟨Z289,(R Z4675 u114 114),Z289,Z289⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5548 u29 29),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R Z2427 u43 43),(R Z7133 u28 28),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3519⟩,⟨⟨Z473,(R (R Z4989 u14 14) u32 32),Z473,Z473⟩,⟨(R u100 Z1849 100),Z5744,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2644,(R Z7757 u28 28),Z2644,Z2644⟩,Z3787⟩,⟨⟨(R u71 Z736 71),(R Z5138 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1987 7),Z6342,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2858,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4451 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1114 88),(R Z5306 u22 22),(R u88 Z1114 88),(R u88 Z1114 88)⟩,⟨(R u107 Z2240 107),Z6896,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4907 u14 14) u29 29) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1583,(R Z5580 u29 29),Z1583,Z1583⟩,⟨(R u107 Z2446 107),Z7295,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3632⟩,⟨⟨(R u12 Z551 12),(R Z5033 u14 14),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u100 Z1865 100),Z5780,(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2666,Z3833⟩,⟨⟨Z800,(R (R Z5172 u84 84) u114 114),Z800,Z800⟩,⟨(R u71 Z2023 71),(R Z6554 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u88 Z2908 88),(R (R Z4199 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4566 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5467 u91 91) u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,Z3352⟩,⟨⟨(R u7 Z339 7),(R (R Z4930 u14 14) u22 22),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),(R Z5616 u32 32),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z7449 u28 28),Z2498,Z2498⟩,Z3675⟩,⟨⟨Z641,(R Z5056 u14 14),Z641,Z641⟩,⟨(R u117 Z1903 117),Z5844,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R (R Z2714 u84 84) u114 114),Z3882⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5216 u22 22) u91 91) u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z2068 100),Z6727,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R u121 Z2951 121),(R Z4243 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4631,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u88 Z1232 88),(R (R Z5511 u29 29) u32 32),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u126 Z2377 126),Z7078,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R (R Z4968 u14 14) u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u100 Z1751 100),(R Z5646 u32 32),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7591 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R Z701 u94 94),(R (R Z5097 u84 84) u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1957,(R Z5990 u28 28),Z1957,Z1957⟩,(R u126 Z2812 126),(R (R Z4098 u14 14) u114 114)⟩,⟨⟨Z941,(R (R (R Z5241 u22 22) u32 32) u114 114),Z941,Z941⟩,⟨(R u121 Z2119 121),Z6789,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3029 57),(R Z4352 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25314 ok25314)
