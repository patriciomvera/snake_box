import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s14902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7231799291609604079624) (lf 155653) (lf 155653)) (lf 98531217785703672605851654) (lf 3440961) (lf 1008908577555300406)) (node (node (lf 1433735) (lf 828759099599880230) (lf 1433735) (lf 1433735)) (lf 13893198023) (lf 94567328563244) (lf 8412697184591615311930)) (node (lf 1318945) (lf 6510321749) (lf 981901276328181844) (lf 954873080219074632)) (node (lf 1080969475564880044) (lf 202317723713616) (lf 131948912230440) (lf 119853613269078))) (node (node (node (lf 7158066364012550996100) (lf 6124985642184786214924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 128106595147913) (lf 3375461) (lf 112158239719478)) (node (node (lf 11879456905) (lf 127555698245674) (lf 11879456905) (lf 11879456905)) (lf 114912724066449) (lf 119855827861558) (lf 8043681241621995257920)) (node (lf 1876101) (lf 1794255) (lf 1053962168901124186) (lf 109959216676936)) (node (lf 1532074) (lf 25233924212) (lf 981879282806997036) (lf 1080983764853375066))) (node (node (node (lf 581639) (lf 1044942875085275148) (lf 581639) (lf 581639)) (lf 129206509461699) (lf 3457393) (lf 123152148201526)) (node (node (lf 10671546515) (lf 1044943978355015748) (lf 10671546515) (lf 10671546515)) (lf 102762974726246480931749908) (lf 1053944576715079738) (lf 8634031095177303195712)) (node (lf 129205167055019) (lf 15906709733) (lf 131950456012912) (lf 1008918473562914892)) (node (lf 12953518256) (lf 3227913) (lf 8633941012189639344172) (lf 1080992561483350122))) (node (node (node (lf 81000834017446539126980612) (lf 891795194289569814) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 121510062301325) (lf 3219847) (lf 8043681238323460374586)) (node (lf 981871590588432522) (lf 6510256201) (lf 1026930675263766600) (lf 1008911877701107776)) (node (lf 15906218155) (lf 15839617194) (lf 105558888153128) (lf 8412697198885266473044)) (node (lf 117111747289283) (lf 3522857) (lf 8412697176895033917484) (lf 127554489901094)))) (node (node (node (node (lf 1138821) (lf 6125039683181291503624) (lf 1138821) (lf 1138821)) (lf 113263053914246) (lf 3162439) (lf 1008911876090232886)) (node (node (lf 1695919) (lf 882806693175001126) (lf 1695919) (lf 1695919)) (lf 53331750395977) (lf 954857688331354156) (lf 981886981401952314)) (node (lf 12953329809) (lf 761941) (lf 116557293076564) (lf 109958008586312)) (node (lf 3959873587) (lf 132507057856689) (lf 119854821228584) (lf 1080987063388209238))) (node (node (node (lf 9463472261) (lf 6125039685380314759180) (lf 9463472261) (lf 9463472261)) (lf 1044949476249747652) (lf 3539301) (lf 1026937269984591926)) (node (node (lf 1543675923) (lf 1044942877501194288) (lf 1543675923) (lf 1543675923)) (lf 132506252353681) (lf 128652189450294) (lf 8633977051981774651456)) (node (lf 95668720124038) (lf 1585320401323032608) (lf 1026943869671735392) (lf 8265096220299510841420)) (node (lf 4094124077) (lf 1007709) (lf 94566053494828) (lf 1026943867188707424))) (node (node (node (lf 1630343) (lf 1044926382947483668) (lf 1630343) (lf 1630343)) (lf 8634004080183119200394) (lf 3391859) (lf 125352379449398)) (node (node (lf 10805747849) (lf 1044946177512521798) (lf 10805747849) (lf 10805747849)) (lf 14295793812) (lf 900825487650652224) (lf 1008911876090413120)) (node (lf 8633913991695816810634) (lf 61029808136231) (lf 94563771711528) (lf 8634103159368411021388)) (node (lf 4765294659) (lf 3244301) (lf 8043681230626878980140) (lf 765696606900404250))) (node (node (node (lf 918828891648401546) (lf 1044943975268007958) (lf 918828891648401546) (lf 918828891648401546)) (lf 8117504253868195217548) (lf 3441021) (lf 918836586618650682)) (node (lf 2214813709) (lf 12765696388745191374922) (lf 109960491892808) (lf 1053947873974894656)) (node (lf 11879702695) (lf 15906726117) (lf 109959216431144) (lf 8412724220483030745172)) (node (lf 125907840344261) (lf 3522861) (lf 981879284820557868) (lf 891809491497566256)))) (node (node (node (node (lf 1335431) (lf 891813890416492552) (lf 1335431) (lf 1335431)) (lf 40136939708425) (lf 3359067) (lf 981894675969933366)) (node (node (lf 5435957261) (lf 127554489401382) (lf 5435957261) (lf 5435957261)) (lf 101553310987325458780586000) (lf 94567060668460) (lf 1008908579166224442)) (node (lf 1008911880453079184) (lf 14832853197) (lf 116557561659476) (lf 8412697192288196706376)) (node (lf 34638307581975) (lf 132506990739632) (lf 123153356161064) (lf 8053899350))) (node (node (node (lf 13221601413) (lf 1044926382410612748) (lf 13221601413) (lf 13221601413)) (lf 1044949476249747592) (lf 3457383) (lf 123151745466422)) (node (node (lf 1220629) (lf 127555160883248) (lf 1220629) (lf 1220629)) (lf 8855446076609906966672) (lf 918836587893719098) (lf 8412634137495366893632)) (node (lf 26940786663433) (lf 123709890896033) (lf 1080987064931844192) (lf 1008918473160179788)) (node (lf 499757) (lf 1933532) (lf 8855274919476792344620) (lf 123153356210272))) (node (node (node (lf 13490069641) (lf 7674737328758622568468) (lf 13490069641) (lf 13490069641)) (lf 1679437) (lf 3252619) (lf 128650914381878)) (node (lf 101165137297544) (lf 5839052823) (lf 1026926277217255488) (lf 105561170034752)) (node (lf 26941055131661) (lf 16108036324) (lf 8053506088) (lf 1053954471044661324)) (node (lf 111063963566275) (lf 3195157) (lf 918828890037256236) (lf 127554087198752))) (node (node (node (lf 1187975) (lf 828759098794573850) (lf 1187975) (lf 1187975)) (lf 8707854109071898083468) (lf 3383707) (lf 8634031091878768312378)) (node (lf 6241394701) (lf 14832853147) (lf 1008918475777507404) (lf 8043699260418551283784)) (node (lf 62125695672361) (lf 16175177933) (lf 112158239719464) (lf 8634103163766457532500)) (node (lf 117111747289221) (lf 3359035) (lf 1026915281094344748) (lf 7305541231908302716936)))) (node (node (node (node (lf 1597579) (lf 1044942874816839688) (lf 1597579) (lf 1597579)) (lf 5436416069) (lf 3490139) (lf 954875276826345526)) (node (node (lf 9731940489) (lf 1044943976341749798) (lf 9731940489) (lf 9731940489)) (lf 123709085573321) (lf 112159514787894) (lf 1053944575440011322)) (node (lf 1417379) (lf 1008927827197329612) (lf 9060679766) (lf 981894677983346760)) (node (lf 34638576115755) (lf 13651140117477859147826) (lf 128650914381864) (lf 8634085152666482901082))) (node (node (node (lf 1105927) (lf 1044931879968833548) (lf 1105927) (lf 1105927)) (lf 129206509478091) (lf 3441003) (lf 1008926169741606966)) (node (node (lf 1220741) (lf 891820483057057854) (lf 1220741) (lf 1220741)) (lf 6107603027) (lf 981886982677020730) (lf 8043735284817523802176)) (node (lf 58827831877675) (lf 7181492323) (lf 125353654681700) (lf 8634058123372137234508)) (node (lf 1441187619047702560) (lf 3547567) (lf 864785692227010604) (lf 1053967665184194660))) (node (node (node (lf 1269899) (lf 7305658333195195957270) (lf 1269899) (lf 1269899)) (lf 130306155323595) (lf 3449251) (lf 8043645209526441345082)) (node (lf 102815008776339) (lf 8120885333) (lf 981894675969933319) (lf 981890279936835648)) (node (lf 1351112876580225036) (lf 13355992209000575549514) (lf 1008908577555300392) (lf 1053958868151484500)) (node (lf 55531042054213) (lf 3391773) (lf 8634031084182186917932) (lf 91267720003622))) (node (node (node (lf 1302667) (lf 1044931881311010848) (lf 1302667) (lf 1302667)) (lf 7449731143) (lf 116557292929064) (lf 1008908577555529786)) (node (lf 10805829787) (lf 6510321755) (lf 112159246712908) (lf 8043735289215570313288)) (node (lf 132504104607917) (lf 15906480301) (lf 1080980466318344232) (lf 8855491114249139077204)) (node (lf 8412670170696942895236) (lf 3522875) (lf 1080958476622889004) (lf 5903624711100845686792))))) (node (node (node (node (node (lf 286725) (lf 7674521149379438624776) (lf 286725) (lf 286725)) (lf 927851487757353094) (lf 3473729) (lf 102262634922038)) (node (node (lf 1695879) (lf 7305703377987562766374) (lf 1695879) (lf 1695879)) (lf 1695947) (lf 837764098019508268) (lf 981886980193992762)) (node (lf 4362346527) (lf 6510321741) (lf 1008922873824018516) (lf 981894675970048072)) (node (lf 1080961229026328720) (lf 202317723713584) (lf 8053768232) (lf 1053962166686400598))) (node (node (node (lf 872488965) (lf 7305586270103599759372) (lf 872488965) (lf 872488965)) (lf 128107132035269) (lf 3391845) (lf 116554004594742)) (node (node (lf 11879587985) (lf 7305793452179133595690) (lf 11879587985) (lf 11879587985)) (lf 132506252353741) (lf 119856096297014) (lf 8265042170506912530496)) (node (lf 125355869618308) (lf 123159933730974) (lf 119855828107354) (lf 1053952272021405768)) (node (lf 1532058) (lf 1007723) (lf 1008900880973873196) (lf 119854821326938))) (node (node (node (lf 1122439) (lf 6125012668180596998164) (lf 1122439) (lf 1122439)) (lf 129207314800843) (lf 3482023) (lf 1053965465221333046)) (node (node (lf 86871553228934) (lf 891820485741428804) (lf 86871553228934) (lf 86871553228934)) (lf 121510330671253) (lf 1080966174479351866) (lf 8855392024062220468288)) (node (lf 129205167022243) (lf 15638241477) (lf 131950724448368) (lf 8634085144969901506636)) (node (lf 12953518240) (lf 3293449) (lf 8855301941074556616748) (lf 747674512212148236))) (node (node (node (lf 774698310208405636) (lf 7305793441184017317910) (lf 774698310208405636) (lf 774698310208405636)) (lf 130306155323533) (lf 3375485) (lf 8265042167208377647162)) (node (lf 981886983952621706) (lf 8120967253) (lf 109960223309896) (lf 8634103152771341254720)) (node (lf 3288719399) (lf 129758144315562) (lf 981890277923356712) (lf 8634058127770183745620)) (node (lf 125907840311491) (lf 3375405) (lf 981879283612598316) (lf 91267720396838)))) (node (node (node (node (lf 1204357) (lf 1044923083607244808) (lf 1204357) (lf 1204357)) (lf 1646665) (lf 3457357) (lf 1053947873035026486)) (node (node (lf 7600842271574581133446) (lf 891813892429758502) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 62127843418185) (lf 94567328825388) (lf 8412724206189379584058)) (node (lf 15100813457) (lf 761933) (lf 1053958870366240852) (lf 1053952271081717832)) (node (lf 1515669) (lf 132507057660081) (lf 1026943867054456872) (lf 123153356161110))) (node (node (node (lf 1122437) (lf 6494001588452941152268) (lf 1122437) (lf 1122437)) (lf 936859236700815496) (lf 3359079) (lf 1053958868151468086)) (node (node (lf 10403094675) (lf 7674737344151785357360) (lf 10403094675) (lf 10403094675)) (lf 8855446076609906966728) (lf 9060679734) (lf 900825486644019264)) (node (lf 11208507526) (lf 15101305041) (lf 123154362843232) (lf 8634031101774372962380)) (node (lf 499771) (lf 1007677) (lf 7084387488397454164012) (lf 8634103170363527299168))) (node (node (node (lf 1122313) (lf 7305703368091958116372) (lf 1122313) (lf 1122313)) (lf 8634058124478226456714) (lf 3424627) (lf 128649974825014)) (node (node (lf 12416458901) (lf 1044949476047454278) (lf 12416458901) (lf 12416458901)) (lf 120960574849172) (lf 954868683179196480) (lf 1026926274868330560)) (node (lf 8633913990596238000266) (lf 1612349146651181094) (lf 981879282806915112) (lf 1026932873280389196)) (node (lf 13356277955) (lf 3162383) (lf 900814490319781932) (lf 747685507328426016))) (node (node (node (lf 918828891447050372) (lf 6125039693076896153626) (lf 918828891447050372) (lf 918828891447050372)) (lf 8707800064226900869260) (lf 3473789) (lf 954865381355978810)) (node (lf 6241394715) (lf 12765696388745191374874) (lf 954875280248963148) (lf 1080969471739166784)) (node (lf 11745452199) (lf 15906726093) (lf 981896874993221672) (lf 8634085149367948017748)) (node (lf 125908377215173) (lf 3359031) (lf 8634085127377715462188) (lf 127555160940592)))) (node (node (node (node (lf 1597575) (lf 936849886690279432) (lf 1597575) (lf 1597575)) (lf 5436416071) (lf 3391835) (lf 1008916274136809526)) (node (node (lf 2214731785) (lf 7305793449980110340134) (lf 2214731785) (lf 2214731785)) (lf 101553901350691461298487312) (lf 94567329103916) (lf 8634103149472806371386)) (node (lf 1368227) (lf 15101305045) (lf 123154362794070) (lf 981894676775387208)) (node (lf 1396149973036711974) (lf 132506990543024) (lf 1053967664244621352) (lf 128650914381910))) (node (node (node (lf 1220741) (lf 828755799320117260) (lf 1220741) (lf 1220741)) (lf 1044949476249731208) (lf 3539303) (lf 125351037157430)) (node (node (lf 1243039678052057092) (lf 108863999754302) (lf 1243039678052057092) (lf 1243039678052057092)) (lf 8855446076609906933904) (lf 954865384644313146) (lf 8633995066380284166208)) (node (lf 162730942472230) (lf 123709823778976) (lf 123154362990688) (lf 112158239801420)) (node (lf 35738356244535) (lf 3350935) (lf 837764096744439852) (lf 1053965466160939104))) (node (node (node (lf 900799099506311300) (lf 1044943975133790228) (lf 900799099506311300) (lf 900799099506311300)) (lf 44535388921925) (lf 3375481) (lf 131949449314358)) (node (lf 101165808402568) (lf 47834326425623) (lf 105562176946240) (lf 8265123235300205346880)) (node (lf 33538124898317) (lf 15638233288) (lf 954865381221548072) (lf 1080976068808933452)) (node (lf 1613893) (lf 3162391) (lf 954857684774584364) (lf 87969185513504))) (node (node (node (lf 1302673) (lf 1044942876024799258) (lf 1302673) (lf 1302673)) (lf 5436465223) (lf 109960223064075) (lf 8855392020763685584954)) (node (lf 10478164998020239933452) (lf 14698504347) (lf 1008918476045942860) (lf 8265060189303468556360)) (node (lf 62126769446957) (lf 16175177901) (lf 116554004594728) (lf 1026937271326900308)) (node (lf 8412670172896167502018) (lf 3391803) (lf 1080958476085936172) (lf 7674476113383164837896)))) (node (node (node (node (lf 1335443) (lf 7674737322161552801800) (lf 1335443) (lf 1335443)) (lf 44535120437257) (lf 3318163) (lf 981896874993221686)) (node (node (lf 10805715085) (lf 1044946175365038118) (lf 10805715085) (lf 10805715085)) (lf 132505178595529) (lf 116557292929078) (lf 1080966173204283450)) (node (lf 1876131) (lf 1843419) (lf 9329115222) (lf 8634085142770878251080)) (node (lf 94905178124558541550665770) (lf 991349) (lf 131949449314344) (lf 1008926171352268890))) (node (node (node (lf 73735) (lf 882806691430170636) (lf 73735) (lf 73735)) (lf 120410282221763) (lf 3457387) (lf 1080983764853276726)) (node (node (lf 14295408773) (lf 127556636950590) (lf 14295408773) (lf 14295408773)) (lf 6107619411) (lf 1008908580172857402) (lf 8265096213702441074752)) (node (lf 102816082665643) (lf 1603345245797105732) (lf 9060679782) (lf 8855419052257054507084)) (node (lf 11806208975238779502624) (lf 3383707) (lf 8043645201829859950636) (lf 1080989262948466788))) (node (node (node (lf 1400971) (lf 828759098526138390) (lf 1400971) (lf 1400971)) (lf 121509793849541) (lf 3473785) (lf 8265006138411358617658)) (node (lf 120409073901723) (lf 6510272585) (lf 981894675969933323) (lf 8412724209487914467392)) (node (lf 1351112876781576204) (lf 13355992209000575549482) (lf 1053944574500093992) (lf 1080980466318360660)) (node (lf 55531042086981) (lf 3309863) (lf 954857687056285740) (lf 891803993939427366))) (node (node (node (lf 1433739) (lf 7305793446681575456800) (lf 1433739) (lf 1433739)) (lf 14027448523) (lf 9060401192) (lf 1026922976333447226)) (node (lf 1319071) (lf 6241869909) (lf 112159515148364) (lf 8265096218100487585864)) (node (lf 132503030833297) (lf 62129856929895) (lf 116556286296104) (lf 1053958869091172436)) (node (lf 8412670172895966150788) (lf 3350935) (lf 864793387331960886) (lf 7305577260705321746440))))) (node (node (node (node (node (lf 286739) (lf 7305604282303086018568) (lf 286739) (lf 286739)) (lf 109964519030918) (lf 3522881) (lf 918839882200645686)) (node (node (lf 1433759) (lf 7453277330577507614758) (lf 1433759) (lf 1433759)) (lf 1695943) (lf 900814492534374444) (lf 8634058113476532584506)) (node (lf 6510092321) (lf 794717) (lf 1008922874092453972) (lf 1008916274136924232)) (node (lf 1080969475564880016) (lf 202317723467824) (lf 1008926169741606952) (lf 119854821228630))) (node (node (node (lf 1409359877) (lf 6125012663782550487052) (lf 1409359877) (lf 1409359877)) (lf 128106595131529) (lf 3424613) (lf 981901273039798326)) (node (node (lf 14027071633) (lf 101166881423408) (lf 14027071633) (lf 14027071633)) (lf 132506252353737) (lf 123154362794038) (lf 8412616123096857378880)) (node (lf 56628540153895) (lf 1843297) (lf 119856096542810) (lf 1080973869785677896)) (node (lf 12550750362) (lf 1007707) (lf 1053936877918666796) (lf 1053962167626055770))) (node (node (node (lf 1237127) (lf 6125039689778361270292) (lf 1237127) (lf 1237127)) (lf 129207314768067) (lf 3539313) (lf 123153356161078)) (node (node (lf 12416458903) (lf 1044946177378304068) (lf 12416458903) (lf 12416458903)) (lf 14765695172) (lf 102263642062906) (lf 954868682172563520)) (node (lf 6862972516324592599178) (lf 129757943210180) (lf 864785690750451752) (lf 8855446073854818779212)) (node (lf 12953452704) (lf 3178765) (lf 864785694508711980) (lf 127552745070604))) (node (node (node (lf 918813498284261508) (lf 1044942875756363798) (lf 918813498284261508) (lf 918813498284261508)) (lf 121509793800333) (lf 3391869) (lf 900822188109135930)) (node (lf 981886983751221386) (lf 8120868937) (lf 1080973870792310856) (lf 1026926276210622528)) (node (lf 7449600047) (lf 129758144315562) (lf 105561169854504) (lf 8855419056655101018196)) (node (lf 125908377182403) (lf 3391789) (lf 8634058105779951190060) (lf 101166881873968)))) (node (node (node (node (lf 1597573) (lf 7305658325498614562824) (lf 1597573) (lf 1597573)) (lf 44535120453701) (lf 3342673) (lf 105561169854518)) (node (node (lf 1187857) (lf 909828290939273254) (lf 1187857) (lf 1187857)) (lf 62128917192781) (lf 981879286095626284) (lf 8634085135074296856634)) (node (lf 15101075617) (lf 15101305051) (lf 1080980467862077524) (lf 109959216545864)) (node (lf 1507476) (lf 132506789224625) (lf 123152148201512) (lf 125351171489878))) (node (node (node (lf 10000375941) (lf 828753600296828940) (lf 10000375941) (lf 10000375941)) (lf 8560226109437932765320) (lf 3408231) (lf 116556286296118)) (node (node (lf 10403111059) (lf 1044943977012838448) (lf 10403111059) (lf 10403111059)) (lf 8265082710607389065360) (lf 9329115190) (lf 8043699256020504772672)) (node (lf 11678310534) (lf 15101304993) (lf 1053965467167572064) (lf 954875279242330188)) (node (lf 4362575917) (lf 1711434936395464764) (lf 8043618180232095678508) (lf 1026943868396666976))) (node (node (node (lf 9740061023700435124228) (lf 1044931880505704468) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 8634058123378647646346) (lf 3473779) (lf 8053899318)) (node (node (lf 12416458889) (lf 127556905713738) (lf 12416458889) (lf 12416458889)) (lf 120960574849172) (lf 105562176667712) (lf 1053947873035206720)) (node (lf 1417261) (lf 132506789388489) (lf 94566053412904) (lf 1053954470105104460)) (node (lf 13624713411) (lf 3244303) (lf 900814491527741484) (lf 792721503602212896))) (node (node (node (lf 81605370723245044590002182) (lf 828753601236353050) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 8707854109071898132620) (lf 3506557) (lf 8043735281518988918842)) (node (lf 1812111373) (lf 104576584816600607743361050) (lf 954875280517398604) (lf 7822338331533634011208)) (node (lf 1450033) (lf 15906726061) (lf 1008918473160097832) (lf 8855446078252865290324)) (node (lf 125907571875973) (lf 3408183) (lf 1008900882584829996) (lf 127555160989744)))) (node (node (node (node (lf 1204363) (lf 7305793433487435923464) (lf 1204363) (lf 1204363)) (lf 44535120453641) (lf 3440987) (lf 1053952271081603126)) (node (node (lf 3288473609) (lf 1044942876830105638) (lf 3288473609) (lf 3288473609)) (lf 114912858317001) (lf 102263909990454) (lf 1026922977675739194)) (node (lf 1400995) (lf 15101305037) (lf 123154631229526) (lf 8634058121173113978952)) (node (lf 1396146124410372118) (lf 1085497268139327664) (lf 125352379449384) (lf 131949449314390))) (node (node (node (lf 13221666949) (lf 828759097855049740) (lf 13221666949) (lf 13221666949)) (lf 1663051) (lf 3359083) (lf 128649974693942)) (node (node (lf 1220755) (lf 936856486981271620) (lf 1220755) (lf 1220755)) (lf 8855446076609772716176) (lf 954865384912748602) (lf 918839885153534016)) (node (lf 162730942472200) (lf 6913040483) (lf 123154631426144) (lf 8412697194487219961932)) (node (lf 35738356211743) (lf 3449251) (lf 7527136367765052981292) (lf 1080987063925211232))) (node (node (node (lf 106507) (lf 828747003898052630) (lf 106507) (lf 106507)) (lf 12249052440094493458500) (lf 3408249) (lf 7822284280641524072506)) (node (lf 1269787) (lf 6510272597) (lf 954873081225707592) (lf 8412697187890150195264)) (node (lf 1351112876781576234) (lf 16108036296) (lf 102260353220648) (lf 1008922871206690900)) (node (lf 46734412161093) (lf 3293463) (lf 8043735273822407524396) (lf 792724801734443046))) (node (node (node (lf 1433745) (lf 1044926383752790048) (lf 1433745) (lf 1433745)) (lf 7449747535) (lf 102263909990440) (lf 954865383637680186)) (node (lf 2214846487) (lf 120960977551514) (lf 1026932874287022156) (lf 918844283200045128)) (node (lf 62126769446953) (lf 15906676941) (lf 1008922871206674472) (lf 1053958868151615572)) (node (lf 7822338331541218279556) (lf 3440955) (lf 94566053888044) (lf 1044912088490803208)))) (node (node (node (node (lf 1597587) (lf 1044943974328483848) (lf 1597587) (lf 1597587)) (lf 4899512329) (lf 3408225) (lf 1008918473160097846)) (node (node (lf 11879456909) (lf 127554489794598) (lf 11879456909) (lf 11879456909)) (lf 123709085556937) (lf 116557561364534) (lf 7822320312737077985344)) (node (lf 1417349) (lf 1843407) (lf 1008926172627337306) (lf 1008916275747618888)) (node (lf 94905178124558541550665754) (lf 958565) (lf 864785690750533676) (lf 8634103167064992415834))) (node (node (node (lf 188423) (lf 127555697999884) (lf 188423) (lf 188423)) (lf 129206375243971) (lf 3408241) (lf 119854821228598)) (node (node (lf 1745045) (lf 7453376426261984362564) (lf 1745045) (lf 1745045)) (lf 1744981) (lf 1008908580441292858) (lf 8412670166292385923136)) (node (lf 102815948431523) (lf 195720855199842) (lf 9329115238) (lf 981896877006602316)) (node (lf 1441187618913386528) (lf 3178761) (lf 8412580083304722071596) (lf 128650914381926))) (node (node (node (lf 1663115) (lf 1044931880639922198) (lf 1663115) (lf 1663115)) (lf 121510062301381) (lf 3539321) (lf 864793391090106426)) (node (lf 120409073868947) (lf 8120967255) (lf 981894679258415176) (lf 1008911876493148224)) (node (lf 11879686315) (lf 13355992207350703931434) (lf 102262634922024) (lf 116556286312532)) (node (lf 117111478853827) (lf 3408169) (lf 1008900880974135340) (lf 936839989810561062))) (node (node (node (lf 1695883) (lf 1044942876427452448) (lf 1695883) (lf 1695883)) (lf 14027448519) (lf 123154362794024) (lf 102262635151418)) (node (lf 10671579287) (lf 6241869901) (lf 116557292945492) (lf 8412670170690432434248)) (node (lf 132504104607889) (lf 62129856897103) (lf 123151745466408) (lf 1080980466855444564)) (node (lf 8412670172896167501956) (lf 3375425) (lf 102260353220662) (lf 7674512142180183867400))))) (node (node (node (node (node (lf 1106053) (lf 7674539163777948139528) (lf 1106053) (lf 1106053)) (lf 113263121064070) (lf 3547567) (lf 954868679756480566)) (node (node (lf 1695903) (lf 1044931881713664038) (lf 1695903) (lf 1695903)) (lf 1712209) (lf 954857688062918700) (lf 8855419042361449857082)) (node (lf 12953329823) (lf 6241820749) (lf 1026937272333533268) (lf 1026930672914841672)) (node (lf 1080969475564863632) (lf 132507057856721) (lf 1026940568519524392) (lf 1026943867054456918))) (node (node (node (lf 4630585349) (lf 828747003226963980) (lf 4630585349) (lf 4630585349)) (lf 128107132035209) (lf 3457381) (lf 1008922871206674486)) (node (node (lf 14027202705) (lf 7305793455477668479024) (lf 14027202705) (lf 14027202705)) (lf 123709085524113) (lf 123154631229494) (lf 900825485436059712)) (node (lf 88858040197222780681601030) (lf 53332555735073) (lf 1026943869403299936) (lf 8043735291414593568844)) (node (lf 4362575931) (lf 1007675) (lf 1080958476085542956) (lf 1080983765390327898))) (node (node (node (lf 1368199) (lf 7305658332095684329492) (lf 1368199) (lf 1368199)) (lf 8043708269824413548682) (lf 3359091) (lf 1053967664244621366)) (node (node (lf 12416376969) (lf 1044949475913236548) (lf 12416376969) (lf 12416376969)) (lf 14765695124) (lf 102263910498362) (lf 981890277923536960)) (node (lf 8633859947400709554314) (lf 61029808365639) (lf 954857684640038952) (lf 1008918474770874444)) (node (lf 106115221553312) (lf 3195149) (lf 900814489246040108) (lf 792716006044074006))) (node (node (node (lf 7527046280383705464964) (lf 7674737329858134196246) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8707854109071898132676) (lf 3416479) (lf 8043699252721969889338)) (node (lf 2214813717) (lf 8120967241) (lf 109960223457352) (lf 105561170165824)) (node (lf 11879702699) (lf 16175177963) (lf 981894675969933352) (lf 981901275053113428)) (node (lf 117111747322053) (lf 3457325) (lf 8855419034664868462636) (lf 101166881923120)))) (node (node (node (node (lf 1204359) (lf 1044931879700398088) (lf 1204359) (lf 1204359)) (lf 4899528773) (lf 3391829) (lf 109956934729782)) (node (node (lf 1140957193) (lf 936849888703545382) (lf 1140957193) (lf 1140957193)) (lf 62128917192777) (lf 1008900883591462956) (lf 8855446063959214129210)) (node (lf 123708011454609) (lf 14832853205) (lf 116557293224020) (lf 8265123239698251857992)) (node (lf 34638307680279) (lf 132506990739664) (lf 1053965465221333032) (lf 125352379449430))) (node (node (node (lf 1155205) (lf 7453232280287582666764) (lf 1155205) (lf 1155205)) (lf 1044945627757707400) (lf 3424615) (lf 119852807929910)) (node (node (lf 84672462880915) (lf 1044949474571059248) (lf 84672462880915) (lf 84672462880915)) (lf 8855378520966094717072) (lf 900822189115768890) (lf 8265060184905422045248)) (node (lf 95668720124038) (lf 15101206689) (lf 1053965467436007520) (lf 981896874993303628)) (node (lf 532541) (lf 1941725) (lf 8633913990591875072044) (lf 1053965465221382240))) (node (node (node (lf 9740205138888510980100) (lf 1044942875622146068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8634058124478159274122) (lf 3539315) (lf 1080992560946430006)) (node (lf 87970997764232) (lf 5839151127) (lf 1008911878707740736) (lf 1080969471202082880)) (node (lf 33538393350187) (lf 131957033566408) (lf 128649974431784) (lf 112158239932492)) (node (lf 13624729795) (lf 3326223) (lf 8043699245025388494892) (lf 936836691678330912))) (node (node (node (lf 1187979) (lf 828755800259641370) (lf 1187979) (lf 1187979)) (lf 8707854107422429315212) (lf 3539325) (lf 8265096210403906191418)) (node (lf 2214764557) (lf 14832853195) (lf 981896878281670732) (lf 918844280918343752)) (node (lf 35737416605737) (lf 16175177957) (lf 1053954470104891432) (lf 1008922872817385556)) (node (lf 125908377247941) (lf 3522871) (lf 8634103141776224976940) (lf 15570763899)))) (node (node (node (node (lf 1335435) (lf 7674728314962298044424) (lf 1335435) (lf 1335435)) (lf 4899528713) (lf 3473755) (lf 109959216431158)) (node (node (lf 5435957257) (lf 7674737338654227218470) (lf 5435957257) (lf 5435957257)) (lf 132505178595533) (lf 109960223064118) (lf 102262635282490)) (node (lf 11476983971) (lf 14832804045) (lf 131950455947350) (lf 8855419050058031251528)) (node (lf 1581241) (lf 1007715) (lf 8053899304) (lf 1008926170144309338))) (node (node (node (lf 1613957) (lf 7453277316283856453644) (lf 1613957) (lf 1613957)) (lf 58829979623499) (lf 3391851) (lf 8053768246)) (node (node (lf 14295408787) (lf 936857586492899398) (lf 14295408787) (lf 14295408787)) (lf 5839167571) (lf 102263641784378) (lf 954868679890862144)) (node (lf 1400875) (lf 7181475939) (lf 125353386246244) (lf 981896875798642764)) (node (lf 1441187619047702576) (lf 3482023) (lf 7822284272944942678060) (lf 125352379465828))) (node (node (node (lf 1155211) (lf 6494001593950499291158) (lf 1155211) (lf 1155211)) (lf 121510062301387) (lf 3424633) (lf 864793388808405050)) (node (lf 6107389979) (lf 5839167561) (lf 109960223178824) (lf 8634058116775067467840)) (node (lf 11068316686594672508940) (lf 131957033566408) (lf 981886979388424232) (lf 1026937269984608340)) (node (lf 55530505183301) (lf 3375389) (lf 8265096202707324796972) (lf 792724802137096230))) (node (node (node (lf 1695889) (lf 828755800662294560) (lf 1695889) (lf 1695889)) (lf 7449731147) (lf 109960223064104) (lf 981886979388653626)) (node (lf 4228112407) (lf 1810525) (lf 1053954472319729740) (lf 954873077937373256)) (node (lf 132504104607919) (lf 15906676909) (lf 1053958868151468072) (lf 116556286443604)) (node (lf 8412634141899923931268) (lf 3506491) (lf 1053936878858616876) (lf 5534689829625983565832)))) (node (node (node (node (lf 1597603) (lf 1044949471886704648) (lf 1597603) (lf 1597603)) (lf 5436416009) (lf 3514795) (lf 1053954470104891446)) (node (node (lf 14026940557) (lf 936849888971980842) (lf 14026940557) (lf 14026940557)) (lf 132505178579145) (lf 9060401206) (lf 900825484362317888)) (node (lf 1876141) (lf 1843359) (lf 1026940570868416602) (lf 1026930674257133640)) (node (lf 94905178115550791936065562) (lf 958549) (lf 900814488306368556) (lf 1026940569861783642))) (node (node (node (lf 319495) (lf 7305793435686459179020) (lf 319495) (lf 319495)) (lf 129207314784459) (lf 3441009) (lf 1026943867054456886)) (node (node (lf 10256632915856606773254) (lf 7674737355146901635140) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 5704818709) (lf 102263910350906) (lf 954868680964603968)) (node (lf 129205167038635) (lf 195720855199812) (lf 128652189565034) (lf 8412724216084984234060)) (node (lf 106115288670369) (lf 3211529) (lf 864785693300752428) (lf 131949449314406))) (node (node (node (lf 5167751181) (lf 101165136592918) (lf 5167751181) (lf 5167751181)) (lf 130306155323589) (lf 3187075) (lf 7822320309438543102010)) (node (lf 837756402512576650) (lf 8120885321) (lf 1008916276754251848) (lf 8634085138372831739968)) (node (lf 11611234445) (lf 15839617226) (lf 954868679756480552) (lf 8265123246295321624660)) (node (lf 125907571876035) (lf 3457321) (lf 94566053756972) (lf 936839990213214246))) (node (node (node (lf 1302663) (lf 828755801064947750) (lf 1302663) (lf 1302663)) (lf 1712335) (lf 9060679720) (lf 8265123232001670463546)) (node (lf 1302683) (lf 761947) (lf 116557561380948) (lf 8634031099575349706824)) (node (lf 864788446912544912) (lf 62129856716849) (lf 125351037157416) (lf 1026940568519524438)) (node (lf 56630687899719) (lf 3408193) (lf 981886979388424246) (lf 1044916486537379848))))))
set_option maxRecDepth 524288 in
private def p14902 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x4e445044818902122c2444481832e01ec00b82f5091a04a42408189128a01640d580d710aa21b40c8895a92c70bfc4ae448b85b2122a4afc37112bd09b6137826d053a07e24adc95b0339251e290830f061a251a277c0d709dd258609c87c892bf017402b82a304d925761cd845692b70fd44acc4510741255e11b80be85eb017402c830f05e90d6619b8139046e0d623e4c3a700b601640cf87c908dd25561b683b092a7113c213833a926b24d41d0495187360e9c0d48456929f11541d0492192420ba2290c0d70a41253602e805b06c5252e19b833c83370e9c0cd494987e60fb21e4c3b908b90136011804f079201324a3c50b05c614ba4a2c079002a030a0b4c423080e0e5c19e412d82d204b20cdc13908c611840cd40a7814e0ac24a1c0a3037e05fa4a0c0a301f6022a49fc115028924f619b88de92770cfc46ec8dd074124e619b833a926f06b40b988e6926b0e0c499c3b708b524c61b58360925f03f405680c2830f0a141034181830e01d40c04655835e1952496c335067924ae18983b092530c4c162443986ce0ec21cac41f087107f61b7839483e707cc00681fc924f113c1db8384924b0d341a2492383d60b32490c42b08c5247e18683b0923b0c54221491b88be06e248cc13f06c1245e17b83b08817102c20b4915822a051a489c1af01e70414079446784fe0aa4045444986220bd21e7c34b08621122052c03100c901060528466804f009c1088041079e013a453c217043a229a488c02900c9243e02c831d0636022c486c00f01c1037e07e80ad01bd242e178832b064500f607b8191007924261a181fb120f0c3c163490586d20d92001c0a70005240e142820892030dac1b248f781460ab4157838b066123be18b83b0824f0dc41d8409b91a2026c09348d1870e0ec2238c26100c911be230846288db0fe41cc446b83960822233c32f0221119613e820888b310141d64447854a0e52221c36b076110261a181f8878b0ad405f435d875a10140dc435b862a0442093c2b308120aba02ac0550789013602a8126807700ec026404f8076013a1acc3a306b90ba61d1835a84030e8c1ac40bf874a0ba2030c05500c101060208200807b00f405f42c1873e0b021d0c39b0741066e1d3819a85db0e9417642eb874a0baa0cfc3a7033d06761d3819c885f06b4468433f873a0cfa19dc39d06750cf61ce833c88231164208442588b210ba20fc4590849101e233846487cb119c1f243d988ce0f62202c40708090fe620383f887d3101c1f443e1880e0f8220cc41f083110ee221843a8863110c218440b8886102a213c443084d10d62388446885711c421a440d88e210aa1fdc3fb08190eb623783ac88d311b41d6446588ca0eb2231c4630759113e23583ac889b11a41d64399889e0e62224c44d0731111e2238398888b0e94480424780ba091a035c05700d5019e02b806684930174124424d80ba0932095c047025504a60238128825b011c096414580b605120a3c05b028d052602d81488297016c0a540c3808a030a032c05700c9018e02b806280d3015c03440538086014a070c05901c1037e02c80de81cb0164072420580920812103c049040d080e02482028883073c47b441b805623ba08bc047022d0f9e22183e6807f025401f440984c60cc21edc37507610826024820887ab010c0158052878b0f1403043cf88120ef21e1c445080e10140de424b80ba092a127c05d049d00060c88000824f008c030406d879e01b2002c46708920e62001c38d0309000601d800108360f6c093800500061102000c03b07860f5400043c5878a01b21e4c3c10791240617c82bb05d504ce09983df08b523860d6816f03790fce23383f288bf114420043b38766103222bc3a108270eb422a846708c90f7e22183de87fb119c20943f187e211c41fe445188b2115a207c467081d0eee0db83bb07e10f0622883c0807f00fc098845e88c311c41f8445f804a01321e3c461078d10de1cc83ad11c2111a1e5c399086e10821e2c3cb08be0f121d9c06d07660f3a1e6c3cd00d900060268001017d0f4e22f83d28813117c20440e380b2038a039c07302fd110605f804d07a6117c1de43d188c20f4221bc471088d10762338436876f0edc22043ef862e0b121dcc3b907dd0ff61fe81b8876b115c1da8401036d0ca61d68329083a11921ddc3bb07f923fe1fe83eb88e20faa20ec467083923f60cb80bd0319112e18883b08823112c1cc43f78832107c1fb42b588e210420bec2eb0732105422c844a82ef05f40bb808a85570aac03b82b491d7073c47548fb873a0cfc47cc3ad084a116423448f780920a0410148f580e201fc08848f386f20ec2478c085022123be02180a100a523b605181bf030923ae02e8281048d0cc619883b091d30cac1d848e7875a06dc232846707fd2396090811b0041238e17483ad08222386238846291bf0e6c1d0833d11bb1154211c4670845236e0aa88d9875a0f9c221846a91af0de43c4c31507611db61d282fd046e0bb2153c299054e022a3adc75b0eda0b643c4475b85ba0b8c3ad48d5835e06c42e1416b82e60e12097c3a7031206cc0d3819a822f045c0b5812e91a70be41d282bb05d11a8e46982dd05be1a8a469c69f05ce1b22307c8d30c1e0b9c31848d385ba0b7c30948d182e60552467c12502650a2e145828f0e8d) (q (ReplayFast.packedGroup 6 0x1fc038835a84c30a4c02a41f580aa09dc02180490416004c0038261057a0b8415f82e5102a07d41ed83150a650a4e021804505250986021804901620abc16187f100e2001c032806306f20ec4024804304c2099440d821910290b0e0218049082e03b440242af920e13f213bc05500860124105826304ee206c10c8815055e0ace00980070626128a157c0b107620b1c24142938162033a13bc05504c602c41978043008a033a131c2db05be14ca12fc38911d909661a1812282a30ecc14940f7827204ba07ac51305ce1462065c21d118101560a88217056612040a8820b0092015410e821f117e032c45b405582a20874240832b0416012402a88c10762024e041807104be1194157405589020cac4688151043a1204197832b0416020c040807100920abc07b887b00aa229c479818280ab0124022886301ea024c02480471126058c0388083055e094404080390022230c1d8825906f20dac13188bd028e20fc13b88a30046015207bc0710416020c15784810656097c1d8400181ee00020a8c4810566082c024804302a21274161881b0432032c40a42c3893a010c1058213041e205c065c2c301960cca161c013000e0b0c251c31503e9127602480431022084c409415189020114021832f02a2034a24ac81d041e20621c3c373076105460c582b280ab054402a4259810601c41c38259055d120e009800703f20dd40fa43db8026001c0fc83db03e91206240853309060b942814483817a0aca17ac049008e0bd444b438d843e232a159c4950092010c3fd82b3043e2142159c043008a0acc19780ce8567120424a8483008601243fd8047108e082c041807105660e3424e884a892b085c24a449d826211f224cc43508a5125602180450fee120424a87f904260b443fe832f0a25125602180450202033a249c8d10565122619a833a89070124429448185ce0b6c28c44098026001c2044475847e0d7a232c013000e0dc41b781f6882f01fc4864365861e0ec2136c26d08f1072647a80d2804f07240134301899a05d428b42f58092011c0218213043e2032136c509024a126a129c4a50a56049423e41df83be202a0f6c15d02fd077e43c813110e9071e0e6824682fb0bfc184876482b310ec20b415388aa108c19d407b85fe0e940c480d702f9015e1178465046500c61bd8339040100660ef81ed0041005e018806a8013006400484c3032e1254241894500f601bc00b8056825307ac117405788ea05c4094818310b622040c888a48013065c00c84c70736120c00481c7097a0e840ac845504a6101c02b805b1142054c41e42538746122c26041c7803200240cb848300ae0d94258805f1079056618082f9096a0bd425c4009832e006424a807b002e04a423a8009024a12fa004c48300ba015c004805b002e21fc416888d02a222041c4838d02460d0c135888f1112094c258407d821a070a00cc01904da071c0cb849300fa056418d852482b3124c0d4818901ae0bfc48e89610a7d01f602b805909f6017c18d81590a4900660e3819704da062400c807d05ea149424984fb00ae016402f815981ae209a03ec535062e01f4221853e80fb0bd429282f9092604e417a85250352035c3e44019838e124c0d4853504da06241d38511073e0c0400c807d02b214fc29e8449867210da0acc05d00b6240203ec05d00b20ae422485248033071c249801900fa01bc158848b0a7e13ec29a8511027206a41d3849d00be056200cc197038e124c240853500ba016c00c8543093224141a684890a7d1276180839f11b1126600480170245006627d851100ba0064004805b051a126429f89050a7207ec0ed88b4893304e444f448189f6144429a807d00de0064004848109d1123619a839d086d120615681f50512075445a426d895a071e0cb848112b6071c253826d091a0c6c251448d893a0c240d4839b074e035c15c838b88c60ad41754365862a257a136c2f50626128c06b805700b6016443788270272017c25484430931071e4a281970902256c13682f5038e0d94495851c86cb0e6c03d801700b20bfc06b818903520e9c42a83ad07f206740c8812910d9071e2408945032e06240d4839b074e015c02c81c705fe035c1d687c9104e21541fc8151033a21c40c8812d10d9071e4ad826d05ea147408683af032e01ec03781c706660e2c0c1426d8902256c0cb826d06ca141424682ff09ed123609c8189035214043e44365827206240d4805700b60c243e48365106603a4086887686cb0b6428a426d8902256c0cb836504da14bc246844309e51236282805d00b614bc482852900ae0064004825100be20ea136c481032e0d9402b8059091a142c13684ed00be209c280c0d709ef0c6c28044ef853a0cca246c48106122542136c05d00b6241402b801900120dac136448b86ce25321b2c1970902256c1b2830d062a122c0c4839b02720bdc0d483a7075a1f241f4848d09dd122e240895b032e0d9418a830d075e015c02c894d09ee1484245494783b60cea1b2c2f7075e017402d89470622147406b896706ca14ba4b3c189035225824a3c19709e6017c282805d00ae0064004805b00b220cc4138139128e2414294883b83f6076c41d496586de0ec2469c23711a5256e171895b05ba13fa4adc2f5064a01f403c8322891b070402f816d02ad122e02f88268913) (ReplayFast.packedGroup 6 0x12ec0d1832311220bcc1058350830714c41bd852d094a020c03f83230a26060c1b6818f87620bbc1af41838a6202040388049008e01140c1848f02e2220c42b87d7068e0b4c0c780048697094c295808300fe011c44e834b06a20ce4296820b06d20c8c17783b08c170db448c413382ea04cc1d045a58092011c45888ad0692221a13fc03b0a1e0b54299412b84fe04aa2a7c36706c113be18a84ee88bf0c2422f4449861e0b12135c3a3089109a613583af04d105a61ce816886ef0bf422640558ca2153c02a837689f713ec1d0438582ea239a02ac19700aa070c328854f06ef0ddc152861505be18d21bbc65106ee256421f43778c16153c143864f06ee0e122a7c05506660c4c3e4865086ef05d42a74055821a182c196865100aa193c1c385a502020e8422e840511c2153a02ac651021a182c325832d02020e8422e840502c616941d8837706f2191c30f862b00a91fc648d83a08c57074c0ed89290c551f2631582d90c69026604c80668f3307941a247658ebe0e4a0aac13902a91d363a682d905ca1a7a3b1c1e5059510d608a84348eaf02243ab475f82ce0d823acc167028901ce04280728eaf01dc0bf470d855a0e4a32fc7850e1a1e4a2e9c5d30cc60b9433745d385c6197a21ac0890289098e0d6826286b7174c21a876684970d6c12542e988560ba232fc2e70cbd1d56344812f0c79004e0038013008601240fd822a850b0a1411846ff8dfe0b9416c870a8dff1bfc16f87588e9b1a7416f86b68e7f0ae417d838a890b00042424729866e0802386c2370e651c1615c82b70d8d1b5e0ed86d68a7f14fc0ad46f7879624b236bc1d90de91abe49686e688cb0ae423245d385720aec3ae414f86f6053a0acc1590ed9161e0b785868817007c091440985ba0b8c2e943c5881210821dac2dd0ead0cbe0b983b4856b0ad4210414f873a0cbc0a7843d0846252a030c0610da10956205825484b30f14210414f866e0e0c0a782590cab0cdc1744543874623e449c453f87d210a229ec3a5074617921e1c3c3070914760d6817302d614740db4539874a0e8c3ce452f86720dec294c12506950abe1418322852b0a54157452582b20802290c39d065d14761db84028a2f14040aa450b82de233a281c0890645140609b81a089f724cc1c244e984f6092a15ac2b509d113de11b803089e705cc1c144ed86de249214dc29b071d13a615c876c89930e941d18798898f0e941d18762898705c449344c182e20552131c16f036d085e261821704c61302261c4c9098e130a264c7550ede0b7c37d44c785b20b9438244c38e3a0b5c3c544c18eba0b6c38041a586720dec174405980b2016c0d244bf811201dc0c144bd874a0e8c3d244b9874a0e8c36b44b5846e1d3a258c40707fe06f20e6c1cd049912b616e82e70e1512a618282ff0f35129e1b888ee8947074c165449d83a61162249c05f01e5120e18583050e8d11c6182847089030c1418586ae88e30c2c39f446d861e00dc01982ca88cb0aec2e9445f85fe0c143af43b5876a0e8222cc8dd1271115e15c8435856e1e121dfc3bf0495105e13d84168803107c20044178546092a204c2b708690f6e19a88de87a70a8c1c743d1873a115a124c3bf049100be017806a878f0b641718786877f022403b817f06b50ef6184830506161ca21d9c02f00c90e36185872c871304141ae435b84f60e4a197c3a305eb0cdc170c8f906790b0e00084e685670004264419f87ee067a157c2a1011503f607e80ad01c10a4e07081a284ef0cd44a9426385ba0b9c37b4261880a06da12fc45f074106ee22c81ba84bb0ce4236422d853e0d340f4822c84b30e5419e421b820a1baa10bc2e105c60b54386421381f20442107c037121104ae07f890a81f703fc48740a3814604aa059c2870165032e10b80ca808303ec020420b86d20d7a0dfc8d902ad04ae0df81108227044c09541f7813e01a20fac1ab0ca9054e18982c681eb24b419e83370e9902ce10a821a81531ddc0ed874e813702644884095822a048a049c36b047a0d7a030c0610d760b64370406185aa0b743624055866a054c1d0403b8006140c16e84fc80070b8c16c85128003000401d8217008a010c1058213041e200c40080930006098c07a403f862e0b2a01ec3750f1100ee000821700020b4407a800105a2146400082130076015416880b105ca0abc03f80710086003c00380e1100e03b43f9806311ae019201dc05500020b44149832f01e90096022804301a1000e15983b0800301540228001008602c4068400184c207d410580490026001c0018001004a087c455809511590096000826100aa07d401d80a90092011c0128899007e0ef41e9803d1175009601d80a9004a082c04d82f5007e0efc1e880608137004c003809583ee024c041807104ba0cc4249406188120af4059403b812a0094024820b008e0114003801110b204c410f8867007621a41df83c70136208c12f825100c2053412c425f8026001c0fb409b810601c4003847101350006130800103e9058e0b981ad037900060018049008e01144538095043a218c44988b90262058c00040038006020412f82768437230410d88ca84ef082c024838d0126032a001c0490416020c13b800311ee0e32001c1bf0102000c10580490026001c16181f7868607da161c21f043a22fa13bc1bf0762))) (q (q (ReplayFast.packedGroup 6 0x4c001853a80270134001c013054a000a009c2bd00260b8c25d8182809b07240688001056601c40248047008613e4116829f06e214dc23f81250456044425d8183020a1004404804d07620294414411180fe01c425d81108393009412882bd008a010c00982a511ea03ee0c580ce802701240218231069a004a068c0fb09560acc0d780d08373010c02280bd019d03ee24f818305ba12aa058c1a7100500960e48025017a03ec05884fc81f7009405e80b105660204038849b041206cc26884b281a30e6c18d84a107420e9417f8412816303441598045008612dc07d81c9004a034c0588101035e0c240dc82b70a3106e60dc804900860ffc201840f076e0b040e9822b050e0a9414e854109f205ac0ed8491023e14da0e4c0450086072207dc4ab036613140d1851901f60b540c140fb810201c407d44b785c6060c16c8043008a034c26684cb05660204038849f036612dc268c0fb034513360d782b289970acc08087f085cb142424383db023e141a161c0bd00490346022804301a202f417282c28413011410482d110bd0b9626582e505be13f2265c4d705b21352104c049008e011410488608567134c26683a108aa108c15985dd05b2132c26884d3099a0b6405e84ca8e530bfc12744d186260f8c0e9833f09a117760c184d305ba13322ebc0bd120d08461ce8276816702cc40f8211119508362c885990b0615a42c482550ae102ce059820d10391026220820a879306cc16983c907410fa620485dd05b2175a1cac939072a1ca20aac3e902a920ce36882d70d8920b60b781750bf1209e1ce839f0ee5111e1b9844686270c4c166482585761ae2315c1ab0c55208e32986eb03661a6a410c2d905c615f240dc59b0a9a05cc2b240bf85fa0ce41bd80be84cb0e9417e8276814b099405242a985520e4a3dac79503fe1efa3a2c75b0f6a1e5416a877c8c830c2c18287448c27184c32081ff0c610e36184838c867b06b40b7833c84030aec06b82008327064c0dc481781ae0fc240ac0d71005204e1ce824e9023200c406c94904a5202e1ce85428c57035c31543f183660fc4401480783660d2a402c1b30fe10d2e18480d7057206761a5819c87130c141c4480383660672144c3f30339086e10d87b484ab0a2412a40bb851a095205bc0b701760082400c0850a051ffe1828912811f0de42254023811e008a3b2c3690689124e0d6849285e70d9c3b240ff85e603fa3fec31506651fee1ce84b083770e9c0dd446b846611ac1184401925a100447047f9836211321c2c1af07091fde0d7844c8feb049444c47f38642022a3ebc1b100be0c2c46c815a8dfb0e741cf86fc8f9307a42764201846e0564100473f81ae06720c9c8ff032509ee13d82e305aa177a342c3a7031200121ebc43f084a14a213dc4090bb509c619a839884d306c40d585b2849f0e9c1eb424784e20c441278268814302840f68197031901e613d824680df01bc03c81108c9f04e40d2433b889a0e5c19d43b985a60ee4294464b8156038229fc0ab01f203820a5c36b08e9006e00f80930295002e00d800b02450cf629f833c87030a341c044bb86e21e220f8c1f1007d0abe1cb88de81ff03fc157417982f2070212ac2fd046e095425d41e783ce00fa323c1eb059108fe11f890084df0c24182876e84cf099c137809f00c518ae1d2839f0e7d0ba61bd833905d10f3616e82e30d6d09d613a816507990eee0d383ba83db059c0f6461f87460e941d38684815302a43db4615806e07ea026c08f0099030606080ae81b7036c0d1404f9072013c3fa40e381fe0bc40714131909a1ffc09888488b4b0d9c3af8390841b085410688188a2b08dc282c05f106d066e0d381890366066a27fc4ff05b20b8c28a44ff89fe0b74282452586de24aa1f1c313124506ee0d381ba817f08dc29280be85d3055409c82e907c51186230812e89630c140d583a7020a12c2299c0ed105114c61ba83448a5b0e8c18584068a570c14184866e8a4f0bfc182867e8a270c1417f86d289e3008406e81a289bf00cc0a1443383b624e21dcc3b908650f2e1e5833a807700ec28c44cf82160cca0a1c13f0286048a096c12d072105560d48154805b00b403542fb81fe068a169c12505a5026618680e0805300a404c425985f60ae419b81db067608dc12c44bb8576255a073c0ef01ce2092129c12504a509f613e8206877704bc0d983ba894b0e7c18484068693226c464834911990a06140882080a700340294281908603a4422404f826220c2011c023009d06760c4819c8413222c0c888b2839f0a040e78208891f0da41b0447d804202d40c64445817a0b221fbc283048d0f5e0d5840681e7062418281ab01e606cc1eb846103390d2e1fb82ea815b01140d180ad004105261af8148868f035c22242d38312064a108c211118d060e23e81830a65094e0c481b3032506de211892c830714ac00084df030606dc1a683db0a4d06de4a78183036e0b4c0c184230002137c29580710092011c0218007091e24b4293822d09e2019c129805f106106de295808100e2133c0db817f091e05bc2d241b783060dcc1d0845d080a133c1c8838f02da12941d881b7036612ec09581a2836f06bc0db42d386e605e41c841838a6614c4041807f008e0e6c29583a108aa116c229843107d61294129834b06f614b40c181930312) (ReplayFast.packedGroup 6 0xc2c17f861a818303640604245836216f2119c2ff0e6908b61ba844a841306c40d7854483c306240bf41df874e0e8c2d741c9863a022a0e2c57905b216020e0c07501120ac2094c821025106f633582dd0cdd00a61e686c905b21aea00bc017005208ca0dcc1af035606c42d54123803e0034091414982920d8a0dac3b50ed104a62b982dd0ae903961b883d2815702ac072407f863e04a403f419f848a0d7a0c2c24f08a905fe09c817e809f0d9c0274183857601ea033c0d70576019a0bfc2370576035c0cf82ec82b302f40a9406782b20d62021c06711fa010a0bbc42108561952021c0430d4a1aac1ed86a680ff133c045404380ce02f4483807f00860bdc17f82cd0e32074c49d4043835e010c47d81d3059101fe03380bd035e241c03f4107817a041a03fc71f0e220bfc03f416d81ae1db20b3c2ff06161bc20b2c2ff0c21042603a88f0820f128c19f40d180160382033c067042d027602c81a10346065c0e081c3031a059c083810902ca14fa033c02300ce034410b869d0e02010c25d86ed061603ea034c09d00d102de02f833c8003000405b416580021fca0aac00109e10546000847c829f000414a4019800200620a6c00111c9022e000808a82530004153402180020082033c067042d043e21685288107107421640678106019c06884bb03e6043c02285690c2e1c841a98113024a2252087c4bb0612010c0d782d90dde076c47d40d1821e1a7409486fb035e0c140684129821e1a74380812905fe0c6c37c4129835e01fa087c217021e0bdc37e8043062a019c094869f0dde06bc0ed82770e1104a6087831505ee019c02182d90d5601140d782110e41043e10b8067021e110c094869f0e1606bc184852082530c2422188f305b21c9439185cd029e1c82087c0670dfa04a40a683090d3e1bbc38581af021d053618482d90dfa1aac0228723035e150a094c31b00ce053416c87030d3e1bbc0ed8128829b1bf438c86ab0dea011439081af04c904a61d886fd06da1c242e381ad04c9043e0ed8542821b0cd437b410386e2112a07fc1af094903be0928192812f025c4a540d383660e22068c07f0e010296496816f012f05542144091831209aa046c2370729020e35582d90d3d02061b3835e80ff010c4ae407d83562572038c1a7042101b60d4895c80cf1c1c16c871e8093076c13b40458e021b5c38f40438086011410b40438636010a022c5d700870e941d18715008a1c5c1b380490086013e0d180ff06bd01161d280490e1e011435083a30e2a010c38c83a108ba101430585c9009b04140b14049874a0e8c38a8043009200041d283a30e2a010c30585c9008a1a8438c86110e260c9426d84d909ba0eac18e831f011602340338173009e01341d084fb02ca06d41be845508ba0a1c03683e5080a0fec0de8291020201c41d7833280e30eac1b0813700be055a033c001063a0e9426e831f0116023410383a30e2a010c30585c90e26184419280450d42136c26c871706ce153c23382a9022e250404e8567024a1f8c3ed87cb0fb21f0c3ef82790206059402f8150809f0eac197404d874a0114350893502ea159a022c001008a0c6c1d283a30e2a0c7418f804300b2068430887130282045c045810f038a05dc2b38355024a1f82022c3a5008a1c6438782dd0e0501160218321008a065c00080590382070c4a0804982820682022c3a3008a1c6a023c36707210116256872280870e9c1d2866100860c6c3314043874e0c9433283a50cc2175c2e9403b835e0bfc1c54039874a238a013c1e107dd008e0cb807c800300040cb82c3004609fc01d402583560d2a011c001032e00040228043021a034a007c3190761001e18782ca8007077c077804e8003000400184e70006001c00084970742116c1ef816d000211dc46784e2800f00040018477000e125c1598023090a06b40b7800f0566011c02283a1110e217422e819104c1003e000847705661214041807f001e0e8422e840504c606cc25781a306a6259404c82f10645008e00180070026047c1a9401386e60e42003c0030002139424b82b3010201c402480470086001c270847706ae06140ba88ad110e203c27d8273024a025c013893a800f000c000800709c900461d28376800f0004001849708ee0e8422a845b08ba0f941ef83b7080a0acc0ba800108e600e408f8135090a06b40ad84f302d6098c0488023036a0f0413a4003804a000c00880130316047c003804d03d602940dc404d856611e4286826d0265001e038808102fe01240238043000e08b41a6864709d6019c23c848700be013a009c0110006004c1a6804d0a1d004e06880130a75004600180250566062c008850f0a6e06e40f38907014a13e429181d3074a0bf4088c1af11f50046012818b002206e40f38907014a074c159893b09ea147c1d282fd01f706bc4ae40a5862623d2008c0070022048c0a6800305c9013602480430251004e05282b3009a1502001c01300060acc0d780fb04be06f207dc025008a010c08080fa8007004c00182d9060211ea052c519010201c40248047008a11fc0c2812510ae0b44441401380060acc2a08013009b05d423f4013800600940c5808100e206141598309035e0e7c0228043019e04040de83ff0a32004c3e3840680270acc08081bd07fe0204038818500920b443f484068007)) (q (ReplayFast.packedGroup 6 0x1c32182dd0c6900fe0ad803f01b2001c0b2803d03ed05960ad83a3000e05a20adc007007e056c0b2831b05d905962eb80bd04a2079c0b282df05fe18ba0adc0d9000e056c29082a682b7059c01f800711ae056a0b3c3a312ba036400382a701b2001c1d08455084606bc30284330c0d03660ac803f81b2001c01f816704e5036600383a301b205a608f815b12b9059e05e81e70c1d00fe0038275007e059c003811f02b5059e003827501b1041e0d7831281b30e8c4ae8007020e03620adc1af064103660d780d8820f06bc1ab86a2807f0e8c4ae4007820e00fc01e8006807f056c01f82a90bae0b120adc107000e00f40038167007e05a41d081fb0736114422681df02b211541f2815b074a0c6c16c878282b71cac2bb877900be05c40ad41df863614f20b4c03f020e001c0ac838b0dfd001e083803f000e0b0c0f78358800f059c01f8107000e05a41d0845b07be077c2f5858f0a161eba0efc1ef0742117420282e30bb209ac2bb4169820e001c01f86df03de0af2003c167007e07ec0b4800712ba0e8422e8405074e077c346810511c2156a003c03f02d20e8422a83e502ce07ec4ae8007060e07942c7874302de017c15941e587421174202845507b2068c06a820e800f041c01f83a108ba101422a83d902ce068c06a81e5041e13243a1805f000d083e08287ff11c20a020f2c5d70a7905a601f81670b821acc02f86df03f6041c4ae84b9057a001e05e846d000e01ac0f2820f0f89041e0b3803f02d207ec083826306120bfc3b885d70f39098e4ae831b0a71041e0b3803f059a0e8422a8423064e0bf417b81070612098a17ec03f02ce0bf2193c1fb074211541f2842305ce0bdc193810706ee05bc28b4377861215da193c30905fe17642eb85e482d30b341d0845d080a059c01f81690bde1eac08288e10b250c36082880485fb07ec173416983f60e8422a842302d20ea417b810701fe0bf2131c3a108ba10141318576860f17ac17185d885cf0e840b48454859b00fc37182cd05ce1b0416c86cc85cf02f40f386cd05be1aa2166c03f0d66059c16686c1060e076c0fd83a108aa11442118326859b00fc35981670bae12e418581fb12b9059e08f816706f21e24166803f061a0b9c1acc30905f90b9e0d782e6861b059c18b80bd058d0b3601f81670dbe0af405e81e70d45059e08f8167007e0e8422a82cd035e0aa418681690e910c360b3803f0742115416681af055225741cb839b049e108c1bb835906fa0c341d8816103410df61cb83a5098e251c3ce43778ce2251c3494359807e059c16681af05520b9e4ae82af0f560b8c3b842cd82b2047c0d783a108aa0b343a18749060a05a2166c1af017a0e8422a845107360c2c008890702d21e7215ec2e30d81059e0b3803f0d9a05641664167807e059c366423383a611120b3c03f05ba1b7a075c1b3016203ac3f840f1824a20c201fc35902ce03c401e8359074211541d180ff06b2059c078803f035e0e8c4ae893d05fe0e4201fc3a3017a00fc0e98459035e2574483837c81e30e8422e840508aa0fcc1f283a30466047c0f783e9035a03dc094895d02de238429580f1056507be05e81ee846708cc49e81b4846702f40f3803f093a0dda0b3c359057a08cc1d580bd120e0f8c0d783a108aa0e8c1cd895d02ce0b7c29682ff0e5d0af61d9835907460af41f481ad077a257215ec23306b20e8c0d7839505ce07ac15e895c8767047c119c359076608cc1d5c1af075508ce1d1893d04650ece1d982f708e20ef422c80bd09450ece1ac83a301f50ebe06b80b08467175c11980fa87570e8c4ae831b05610e561d08455073614b2173c39505ce0b7c39843958dde0b74379439186361d821bec23303ce010c16f82ff0efd0dde1bb878705ce1c1a1bbc2df00850d661ac837706fa05641d0845b0862115408f83a30722129446a82090a5e09e21c8c6c30d7e14bc2af437d86fa0d641bb874d07170dbc152834d071d0df61bb836f12560d621bbc93d0d960ddc16c86bc85971c14165437782b20d661ac86a283df07bc01f435980520d641b1c0bd0c8d0d660148357874211541fe8423017a175c0f3894b06ad04f609e81a086af1ac436d86cb11a61b52046c1db01190d2e186838684c7176413181b30ce10cfe08b81a081b318241718606802b005406c433d834e204219dc39b104d0cce1d18920864f0e7419d4271873a09c20aac05902a902b602c80ac864b0c142494303835e0c0a190c1b10b390c7e0d885b8862706ac2fd43038356195a180c1b10b6d07ee0d781b10b8100d601a81fa85fb0c143b542ed86120bfc31242e5860a168a168c16b064e058a166c2d90d810b2e41286b6858b0bfc185873885870c141858742858313a411442bd85ee0b1215cc2ff0c750ace280815684670c2c119429585660a5431342b385c60b7431142b186120c2c17f872685530c24185872a854f18a416c8632852b0b64318429182ba068206cc1a1034604ec06c808a8503017c2b740e78502039c299886a84ff0e9c1d1855a836b0f1c0da4019803213b2122c1af048909e60d781b10b7d05b615c816c84ef180416e85fc84eb0c14185861c84e70c24182862684db0c2c182856c837704140dd41f786120c2c30c401783ee005a135c10511c1099617e83030f2d098618582ff0e75027e04f83b284a3) (ReplayFast.packedGroup 6 0x251c3334039832e00e40e381ef009b013414242e98b5217d42d983ef0bd109d62c8857b0aba206c1cf84b084e318ec2f3850b0f41013622f804c838f065c0c081b907c6071c06c826105d209c41808363055609d420142e98b32165c2a6855d10360ba2201c175115d071e1f18197038e0a16142827187f60e7c13843e3832e001c0e383bd009b06e41d0845d080a01344ae41c786d20d7c1808765038e10d424743018686111201cc197037200f401c80070c3e0364130830102a607dc162839f089e0eb421d83f9043e0d3c27b805580aa1a6201cc19706d20f8c01c87a70dd6166c3df869b07de194a01cc03d005e044c0c081b9007215942e2860d0dce1ad41ffc171046b049402f882a80730af41b4835f12560ec417b8235091e04dc1fd839f08ae0eb401c83f90ea90fee3b3862d0eee15ec33a83ef81ae0cf21f1c19707620bdc0dc83a112ba116c1d283a707660f7c2ab86830bfe142c2d643dd8d860b6436740cd819a0cc411543db820a1eca1abc3570bd90f361bd833902d10ed62d081250bc50ebe02f874e80cf17b43c586910f361ecc033874686af16443d8869102e20ba218fc2bd0f161e6c15d831e82cf120c0b38470863f19143d886910f5a062424640e78b22191407387b0852f200449f419f8236123c14b819f06ad0a5e18f82970a9e0bcc49f405580aa0ebc3d2437d835e06ac32e43078be209f4183434783460bec32543338eee1dec19c87770efa1dec0d7837b06650c063d186890bd21e940b982e883ef19d431686c50bb61df40fb830085170cec1c8826f0cea18b436281f706b9097615e833b0dca1a543db87730c920ed43dc84570312097213ec27d0dc909c613881af050b0df432e4271857a09bc138846883770af422783ad084e0fe41e6412f867606e4227842707b60cec0dc844f084e0a141d683f9025e06ec49687be837724b432685f50f6206cc0b981ba825f1924097819a850b1a5c496869484e310641e082710c561e1416a879a84e31d743b383470edd084615e87bf0f2a1a6c3be87bb0ca60f5c15b827083b30d3c16282bd00860a1410881d90cea0a2c31643cd879a0f6e35786e487af1a6c41186530e7e1e9a012c6e504fa00921e9c043058a0cec15e844f075a109c1fc8833079b0d3c49682858d2a19241d7879e83ab0a14235404583aa01120bfc17f0d2d0f1e34b87910f4619343a781e10be90f0633e869105aa19d21dcc78f0ee60b543d642198086075410c434f8d2e1e8c40a864c821b0624086427d8d2a06cc3244219869e210443980e910fa032413e821885db1ee43dd87b705da06920cdc6e50f721a54324819b0be10bb617687b887530ea416b8793077218da1dac3b50c910ee62ef80f70cf905fe3c887a30e9e05fc2fa43b58f721a5407b85f081db07cc021834f03aa213c43980ed10810ece1d283a70cb10eae3c8877705aa1ec2079c74b0d2a19243d6879f0be2017c079435d835e1184231407183b601c2166c2cd06ba009c411427183120fe413843a98c5a1dec2ed80f70ce909f613e80ca81b306c42e2860d0d6a1b4432e80d90db2078437442618f821d4c32987950bf209843d381e10d3508061bd8200872b062421b437f87461f4c3e787cd06fe1f021c8c3a707461a621c0c79f0d2a205c324437d8db218ac36242418d2206cc3224027875a0d7420281630b6606cc2d4400d801a009a0cfc24106bd009e1fb835e8003009c000405b86c2016c0cf8020863f0d9c18f83930eb2153a14bc2a3052e153c1abc93f010a0c8a18fc079010103d647c80f485870b0c0d782d9063d0cbe2068462864f0e9c1ab430986120bfc2ea42e3877a101a12fc45f12b9094612f804c837b06e401482950eb60fa41978164825f0c9c0974165837a0b641718678809b0e9c1d282a90b5a1964026867e82b712040b2826102b60cbc128437783120cd424c432f83660cba1abc68f05c619ca193c137047d06c60d881af0b890c860d1864b0627021413cc1470341059e1ed8166848b0e844ae8455048a06dc13c41bf80be06fa183c7bb126e1b92180c17307750b860d786e8859b0b8416642fd84fa0e3a176c695027217c210fc21f0cd10b860d481ad0cb90b7e0d688da859b16cc0d385c4843f1ad431085d101ee1d420fbc77b03ee19d200dc01b043d07d63b7877d051a1cb2079c0d701e5075e0fa82d9060507560eb81d50ee50b1618482ff0ecd00fe184803e851702c406b876683ab07540ec874a83af075c0ec872c84eb0a2c13a42c3835e0c02101c39d05c10526101844101120522160c94b125a1ef2012c0250ee50af61d283a70d110ace1d283a70d010aa61d283a70d0d0a9e3e085210f7503d629088fb01ea24b40ed8774850313fc288853505aa146a10fc23d120108760e782c0841f172c092859e8263083c2cc4003800604c210cc21f043a086440f421f9032087c46342758e4a1bd4146871c83f723f40fd42738882105c0594265822e123a131c09506c1091e1cf87d681cf049407341f9868607e2031c063048d07e620581f88197032c24a420f8ae208dc2c441fb8046085a0fbc1390bb5009634a8649004a1e7a0f2c33906f60ee20efc3dd026905a61eb838082cf099439b82f90e81059618582ff0b9d056e18582ff0ccd036618582ff0d5900fe17f86b8800f001c01f8055007e)))) (q (q (ReplayFast.packedGroup 6 0x9209cc7ad020a1b92097c42d0a5d04b62d485f50bda0f342e84129890609a413080e701d70ce41bd80e50b5217b40b485d081cf09a41e340e582e20dec1c1843d087e1074212864f0a5e180a057c3b7015e0e0c09c837b0d2d02be1f3843b02ae06941d7401784d2005a006c00d031901be0038391015e01ba012c33b000e0092071c33b06a2038c0de826f03761fbc09740e386a2044c01780e300c201fc00f40e3877a1fbc12240df8fca067a069c2d50c89031e3c882d50eed01fe0c080e4807305d43f3401780fe1532006c00d0072040c00b40c58c1a1b9c368865d03120cd41e2892c815f05bc06281050962100434b405d8b3216442ca83051015005e00b800d0636065c2eb83bd0676010402e800707220a2c037833b000e066c03080af018b1a440b187b2815f041416a84010f2101be0dc85a90b66171406985ec80bb003401c808105de10e2020c129003f16442c182d50af5005e01c800d06de112c006831b0072078407581d906de065c030801700ba092400f801d0032085a00bc00d063600e40f080eb03b20e44241836f032e06e41408217069a0a6c00b812d0236259400c804100de031c07180ae80df11ac067828701be039c08287d10651010601c8965001a0c6c075819700de0314084894301c6048408d80af029a00640c3804103a207e40fe420d8c8a1ec419e86908203001c13f85650a9a09bc08041e1832e001c0ecc48f0416090c49f807505e616941a682ac81d70dbc1b24039801a0c6c01c81d906a2065c0c081b901d60784483826f041a1b94362860d0dce1b4432e82b703120e9c246420d84de087c09740eb832e083448383a108aa11441a8802907e60e6c0c081b9043e0a541f4816501d61fe210fc3a70fda05d410dc16f0b610836483812883b3065c0dc81d90906241c19d83c1074e1134183841f03cf24b41d541e18b2216542b2855d10361fea0ecc351074211540ec839b032e06040dc8907077a0b8c12783270fda05d40b885aa83b30e8422a839b120e0ef412785590aa60b542aa4039832e003418d81b90072001c1c881e103de07dc13781d883c3065c00383910372120c2eb81f703b300fc1cf8407085a067c003860d0dce1bac29786e8833f001c1c882cd04360414120838482fb16442c182db0ad100e6006836908ea003418d8197037200bc2eb803902fa00fa0ccc6c50b8a197435a86eb073e05c41d387d682fb0604132806101cb1d140ba80e5020a0f0c0fa828d028b0b5439940e58bda19143d882350e8d00fe13a85648073003418d81970bae0e84228839b077a00a40b283a70fed006e1f582d2801b065c00d8039001a019c1b880b7000e03940f3833b004b00941458457007e1b6430686e70cba03ce19a807a807f001c25481b9007e14840ad40e5800e06e40218353025a0bf407285650c1a1b9c07986d081cb0524072816f02b605140b184b1020a0e741c041638f6202943d641458d2e180c33e80f383fe1fd2072c59105b6160a05bc371012e0d4c14f80850725025e02380858eae01cc191406783720214003861f01b212a40798149073a019c03f83ad080a09aa042c3670a9e0d7c14183f70646007c0428144801b006c25d8197003600e40068007037203640a4807f02a609740ad833702de025c05b866880ff162417f817c801b122c1b3800d062a0a8c072839306a61d5c3af807e801b0d9c00680950a9d00e600d803902c607bc0b5c7c9042d056e0ad869882c700e400d816302d605fe18c896482d7065c323816b059105f62c485990b0615442ae81e10ae105ae00380d90292074c106817d000e05aa0bec6890cd219f434c869104aa19920b5c16f02b604e41dd86450c2e188431b82550c79056e0ad865082c70dbc0cf4039807a00e202ac15b0d3100fe2c4857b0aa2201c2ae4039803600fc0cb803901b214940a4838b058a015207bc113029205bc1fd806902c606240ad80f7101a05fa0b1c61705ae18da0adc7a507de1ef2034c6970c061a243348699024a08dc02f888500d220ba0a4c2e90a99015606c82bd020205bc0dc83fb073e115c22783ad11ce0f9c1fc8055069e087c19c83a900be10dc332819902ad04062cc857b0aa2157409c839f06b900fe0cb80070073123c1b78027927e23a4179401b832e06e401c801b057a009c254831f0202043401f804303ce0cec0dd410d857a1b64372860d0dce1b4432e82bb073a043201fc03f0b361efc2fc821b08021eea01fc28f007e09f428e85f082030af408086e50aca171435a839d0fae05c4375410189520af4079803f873a0414166402780360af401c81970372054c19d8211007e0b141838149058a0cec15e8027075a04041fc84ef03b1052630686e70cba0b2c086403f832e006c01c815306760ac40dc81ba803700e40cb81b9007e09440ad801b03ce097a00dc1b904a205ac003815b00360dac1d0845507e60d440c0814902c6257429380eb057105ae289895c82c70e8422e840508b60edc22a83f312ba149c07582e505a205cc30988ac82b706e40ad895c807f065c0dc828502a600fc154817d12b900fe1cd81b9074211540b183b3007e101a0b1c3a108ba101422d83b70372058c184895d074a0e9c2d6416382c605ac08082870ff90a160cb80390372054c0e3c2b10742257422a83a5072e0e9c15984230cda) (q (ReplayFast.packedGroup 6 0x34023800902b223f4014407d8f721eec3d687b70c920f343a54029823e00a4024837d072201ec2eb84a880f70e74226841f058101e634d832f0a5d0126024869480530df408f805d0aba165401481d3089101b60928191070a1b9a024c7b90f761edc324827d03c9011e00688fd000d00ee19b81b7021d006e1d3833b031200ec02080470092076c1d5848900361082024c1450e8d011e3b783890d8900ee2ca87b7027203bc372400d80120db401d891f001a047c19d804700920ee4036807180de18b2036c36d123e0104047805383120e9c137806d0356014a036c189074e09bc3bb875d066a04940d58813086e0fb4167819480a7113c21383ab066a12344a3806c809300241b6803b123e00341e08047801a002401d836d123e047c19d81650742115448b824e80770034004803b023e011c19d82bd07820ee4024806f03120d6c22f81ab00a601c424680c680e303cc3d8406f81a618da029c48d0f4501261ad87770c5a03cc3b34047801a00ec22f8047074e01f2023c03b001a059201dc023008e00d4004836d07620bdc48e800d009200ec026802506fa0d6c15e833b0422014c326860d00e21882029c37d057a062402981db07960cd4034c6e708de0d3a029c6b50ae206cc1c2404d87f61b12024c04706fa003415e8035067600241b683b105ee247434b86950cea01243344047804600d448e800d00a500ee01a800906da2474006803b00860d4c0f982fd0102011c1c7804d0195014e0eb81c6809b05ec029807880770db4152839302ba153a01ac11f0011009e254802701ae00d402686d0806b035c1ce82bb00f6067419a81b30dcd00a62a880350b1100963cf85950f6e19241f786e4802f0094348400d80120db41b28009023e0db4495800d002e23f400cc39d057a12a400c80290c6e18f430682bb01ae00ea014c37d004a009c1ce80d7009a1b9c01486d0809b04141f84035873a165c0148582804f06243d186d90b1204940d9810503250096370879b0b22035c106401986fa1a5c19a8202802f1e7c2ca86950f6e192406b88fd067a1b92006c009001a23f41cd836d1256005c083801905ba09dc1d0862f0e52115200cc639074a258a00bc01700320b741818025074e009c17c895c804f1e041e486c6804b0c0c2938677074a0f4200cc39b0032009401386dd0d9200a619a8182804f069c0d983a108aa035c14440258da60f243cb40198a4e19fc32d83a501f5005e00b82dd0ac20c0c1868554802f0e6c2c285590afa16341d083a505760dda006c009023e0db449588fd001a006400b863e8033006416e86cb0cf60f243c640198db61ea41e4868a802f0b74319400d8afe0b742c54005800a04ba004c027004a07ec00b8009094e049c08182f7052e1f2419d854f0c3e003413483b905ea1e4c328877b0f7a1a643d282b701e5003630f80288013005c012800d006600240138069077a006404a854f006a09a41c8804c80db0adc399404d8676113c21381e7077100d61de83e912a2059200cc1fb016a006200bc00d004a00cc0138069002e013419d8095006a09a4137806d047e0e4403384630a4210ac176406d86760af418f844d018e107c49683b8806b00cc1a88095006a08fc0da83e902ca24f41d381a906b2257201ac1fb006a110c480825b039e095c114404d802e01a4013822d052e123c01a80410e8a019c1ab80c701ca09ea01ac61f08be00a61f4806d02c9005e03480b7004a07ec006801702460d4401a80570192070a00bc069004e013400b802900821d14033835701d6031a00bc31907620da400b812900cf1e4c3d982d50ef501360348027077a00fe1cd8165030a0e82014c369031d00960348029001a009c012803f009a01fc137833b0082019c037819a80ff0cec372865d0d8a0e9c062406786ce02e4131404d800e052c1de81b902ca0e9c4ae403f805201a40dc8027016e038a014c069004a009c05b800d005202d414082170033046c00c4029805200fc026810100ce1b9c2e286eb01ca1ba2033c26f03ee0e7c0cf404d86ea11d201fc02900c200a4016826f030206e401f874500fe05d413280de8053001c1b4847503720ef40148181008225741d387e70072086a012c027009a01a4052802500cd0296034804d004e05ac0524055800e194402a86e8814b009c034817f009b009c0268069817a0032013c0230636009c00680b9017a044c0918095015612ec2a78007049a097400b838d01b205240b7806902b6029407340ab801a02f401380b706a202bc0ab80ab005a03dc086838d01d20522057c0bd037202bc1e9891d000d055e277829d0192075207bc1b9038d02be05581b9005a07cc0e38218804f008c01e800d017a009c18d8007071a0e440dc80d9002e05241fd839f02b602bc130836f07160efc07b40af82de02bc227402786d2247c1b48157004e153a0abc369001a02dc1d882f7015600b405e8157057a05a407482e90b8903a615e8169030206640b7883510e21f9407482cc82d315ec2b8881b048e15320abc00d016e0da40c083b105ee02f40dc815702d20e8422983eb030e257401c83b2830f170c2d885f304a6169a0b4c1b9091e0e8422a83e5026e1304154895c82af055c0b1c54705b215220abc3690762123c1d0845507ca0bdc0dc8137038a10bc1d9895c816f062c0064025816e) (ReplayFast.packedGroup 6 0xa440094015800a046408e8059070e0c6408f818d06a611140ee8225044600840608015014600a200ac373072500462b281af00b90026002800f000600240038373023e054c0088015008607cc17e80451182005c462824b083609ca00bc65f03fe1e8c25a87bc802b0a442234011800a000c007811f06a60a941b982910725002609f854e8007003c08f80110562000c18c8955000e12f40048061003e02a403e8335035e080a001c011000a003c08f83510232044c08e860b000e000c00c8027002e087400a8903003a0bec1494015823a0164117822900a20a6400a81d10041005e0228895002e081c1028077010e007403280e101d9005e1588043035e011425e833b002e230407687b501fa03d41c288650322192200cc5990032166c1bd85968007047c0e6861503e6072c00d81a100b204ec0b0815d02be000c02882fb0391000e11883310005006e09883490b2d005e04d809f01650046002800f023e054c30582330013001c00484bd002e009c088807c801f00140078011017a006c18c80468037004400281a100360454190401b800a00440078439003601cc32581a28023003c0028047005a004418c404792ca10e40d080398346045401ac31301a100b60078005005a06840f680a1021600a2016c02d0342068c08a81470626034403a836f07160f541c98331005100b600d84388023054c0428005034200140078153022a00440d181470626034403a808906de191c386401180220012014c1a301fa033a00dc36706560e4a008c153009d003e0028181001e068405e802d026e045c008801b0062062c01440318d6a1b9c375860d07fe1712014c1b1001220b43f287e7075a236c1f085f5119e16a200dc1b1001215342bd85890ae2206c1cf83a5037d00460d08137017a006c0c582b1030200441cd83a108aa116c22883df0052235413883a5080d00a61cd80390fed006e09b8034801f06040028113005e006c014811b001e0c4c0d1800701fa0384004801d049a00c401fc5010099009e00386e7004e1baa018c181026215342b8881b0a0900a600d8005005e044c0c08029001200c40d08137007e0132018c1810a9a15c440d805f107100a60c0802902a6059c12283a50fda0abc2f085870da900a60c082b1005209141d287ed055e17840b786d4805306041588047038a09140b181730fd9003e018802906d2003a018c02900360da41a28005023604840f587990812123c09b802f022606040d180ad01aa00c4004804d02f900c6155818107360e8422a845b07ca0f7c01886a3009219041d0845b07be11541f282ab0302012c024c175026610bc20188ad026a0854107403184da00c2014c00506d224ac158801b005e044c0c081a30342012407e81370052013602686b50dce18342e2805f01e1013602685f90ca61efc0b78125110d01360d8817510ba1fb444387eb11b601b42d440498346068406a8137006a0124008c3dd07360e8422a845107ca0b0c26085bb002216d2024c0350742116c1ef80490097235413883a512b901261d0845507fa0f94099842f076a11941754035806a011e2b082d90abd00d61d081c508aa0f94217816280630f641048407074a158c2b5854b064a161200dc35106820c040078005031a0d44180811b06860d041aa802f030201641d880310626068c00380fd01320d6c014801d049a011c067804b003600d42fc87c10dd61d4c3d3816f0a2900d60038029097a00d40ba80ff03bd011e19683b0806b1b9c013c6e90c1a009c35a86e9046e1b62018c031006a033c01fc92f034500d602882fb063a123c0a0808a80630334475820a805316241d28168804b17e409685f6804707d43be8777004605c409287d50fba12fc053402383ea130c3be401b8ece1df43bb872d017e1dea00bc59b0ae216442c4858301761662006c0510455002618582ff0e7900160048017001a001200cc5710b1216542cc808d0af500360cb8178800b0064012801b00e2002400c8025003600d41e0800d00520cec1c88023031200c41bc844b06b60ee43a28337000a0eaa018c33b00a601f2014c33b04de0e443bd87b90d321e4c32887bd066a06ac15b8394804f00c4041852e804b0064004801b004a0bdc47983bc804b006c00c803e80470064020801b8046005e00c800d0012001c014802500e20024006801900520094003837d0036023c0268017008e0ee401382d50cf9011e004800d003200a4012816b0037001c1be811f0782006c0d98060804b001c1c888d7069601341ad839f008e015408f80250092180c310863d01ae0ad42194049866e0e7c1be804900f2062403484110dce0fd41a7407984b21a22034c189073e0ce4342841107da1054129816d0db10126334874f0d6a0fbc39e4047800e0e442cc85970aa215742b285890672062406b839907f202c2014c00d000e0df400c8009005209bc023811f0092001c137839106fa01ea023c3910b32165c2a8855d0b0615ec19c8189056e0e7c21b40298032003400488d70636001c1c6839106fa01341ad839f005201540348339008e18dc30186530c42080431e404786fa011c0c4807880d30df4034407986fa049419c83cf08220dec1fa83d6808f01e434b4029800e16642cb85510122157200cc8fd001200a41c3830f06e624ac023811f0032009601286948053))) (q (q (ReplayFast.packedGroup 4 0xc02c801106f204f409f8789000e0004007c3ab0e8a019c1bd800e802300340028009034200e426f8004801b00140048003023e068408a8321031600cc02c809302a1002600281a1000a00240ae8003001a0dc41d881a302560e4a007c06700260ee2004c003000a003400784bb034204540278008801f0014001800d0976047c08d800f062606842818914801f129c04b834d042d00360028003001a047c1bc8789002a005c0d0833b000e12a41a8813702ba0084007804100221b9c37580190dd10046254801100360afc426401b82ea06bc1534011915205d43a2400f800e12a425e81d3001e006c00840198c1a0064372402186661b1200dc3ab0e8a0ee4037801986f600ea00bc003062e0b1a00ac0050c1600360028003002a00340d083510246045404a8009006e00ac48e8057042d003600a8005000600f41ba800d002e085c1a2803d0236068c00b831301c2007407e83750242006413c80750112018a00cc2a1044e084c067400d800600642988355000a016449881410346006c060814f041608e40e7800d0115006e07e8531029a038411e80f903a208840674019800600f400a801783d2085a00ac005000607bc0d081f10129004e0bb894a801f0b8447d87b8801300d40d1400380060d1c0024003800a003c0018009002a) (ReplayFast.packedGroup 3 0xbc19f8181077a0d44026801e8027000c000891f06ca003e1de82c305ce06d2006c00502860d82001c001000a016408f8121034603740a6800306220dd411d81e304cd000e00280010346000c17889648007047c0068007000200140d1805901ba05340088013001e0604090806b067e00c40d08007001e00940c08483026e245400181c102120e8c1ed837e80270c3c05e876280230c6c000400f8b320e8c0b4400d800a0004090811b001a00740aa400d8242046c1b4805a801304dc0074003835a20b416f839f004618b2000c005000600040d0801102ba12ec2538371042e0a7c1c94001801a001400481a1026e)) (q (ReplayFast.packedGroup 2 0xc6c06d800b0186062c0d08915012a042401580ce801f0bc40d1400d8006003c1b6811d0019003e000814b0006001400080db067e002c01780c300260d9c00a8011001e0ef40c08351007e007a007c0030022003c00ac5d70001004e0028001123e013c00285010002001448f800306ca002c00980db0186) (ReplayFast.packedGroup 1 0x5013a002c0018387000a003c00040038022000c0068015000a001c00481a08017000c002800b031a00cc04a81a08017000c00680050002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14902 : (runProg 6 (evenMask 217) (s14902,get4 s14902 0) p14902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6507 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h52 h54 h64 h76 h82 h84 h90 h94 h95 h108 h119 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u78 := (R u14 Z652 14)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u123 := (R (R u127 (R (R (R Z3259 u95 95) u119 119) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3261 u95 95) u119 119) u125 125) 127) u128 128)
  have u47 := (R u111 Z2401 111)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have good : Claims4 f s14902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6756,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1788,Z3616,(R Z5424 u91 91)⟩,⟨⟨(R u71 Z328 71),(R Z7578 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z2016 71),(R Z4196 u91 91),Z5560⟩,⟨Z758,(R u62 Z2360 62),Z4560,(R Z5670 u124 124)⟩,⟨(R Z1230 u84 84),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5162 u84 84) u107 107),(R (R Z5791 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6888,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1854,Z3775,(R (R Z5462 u91 91) u124 124)⟩,⟨⟨(R u71 Z366 71),(R (R Z7650 u28 28) u52 52),(R u71 Z366 71),(R u71 Z366 71)⟩,Z2069,(R Z4338 u91 91),Z5590⟩,⟨(R u90 (R u82 Z910 82) 90),(R u127 (R u111 Z2441 111) 127),Z4636,(R (R Z5700 u115 115) u124 124)⟩,⟨(R (R (R (R Z1495 u89 89) u94 94) u95 95) u125 125),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z5214 u91 91),(R Z5829 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7014 u52 52),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1909,Z3829,(R (R Z5489 u91 91) u115 115)⟩,⟨⟨(R u76 Z520 76),(R Z7801 u52 52),(R u76 Z520 76),(R u76 Z520 76)⟩,Z2161,Z4408,Z5613⟩,⟨Z1064,(R u82 Z2599 82),(R Z4722 u124 124),(R Z5733 u115 115)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3353,Z5243,(R Z5869 u124 124)⟩⟩,⟨⟨⟨Z270,(R Z7258 u95 95),Z270,Z270⟩,Z1965,Z3868,Z5524⟩,⟨(R Z647 u78 78),(R u44 Z2253 44),Z4490,(R Z5636 u124 124)⟩,⟨(R u82 Z1109 82),(R (R (R Z2767 u113 113) u119 119) u125 125),(R (R Z5118 u84 84) u107 107),Z5762⟩,⟨Z1743,Z3515,Z5286,(R Z6443 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6780,(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1817 u107 107) u115 115),Z3642,(R Z5436 u91 91)⟩,⟨⟨(R u71 Z332 71),(R Z7589 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,Z2041,Z4216,(R Z5564 u124 124)⟩,⟨(R u76 Z801 76),(R u62 (R u14 Z2367 14) 62),(R Z4570 u115 115),(R (R Z5675 u107 107) u115 115)⟩,⟨(R u57 Z1248 57),Z2917,(R (R Z5170 u84 84) u124 124),(R Z5799 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6933,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1865 u108 108),Z3783,(R Z5467 u91 91)⟩,⟨⟨(R u1 Z389 1),(R Z7710 u52 52),(R u1 Z389 1),(R u1 Z389 1)⟩,Z2076,(R Z4356 u91 91),Z5594⟩,⟨(R (R Z966 u84 84) u115 115),(R (R Z2478 u47 47) u64 64),Z4652,Z5710⟩,⟨(R u62 Z1509 62),(R u62 Z3182 62),(R (R Z5220 u91 91) u124 124),(R Z5838 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z7105 u52 52),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1920,Z3835,(R (R Z5497 u91 91) u124 124)⟩,⟨⟨(R u76 Z583 76),(R Z7821 u52 52),(R u76 Z583 76),(R u76 Z583 76)⟩,(R (R (R Z2186 u105 105) u108 108) u122 122),Z4422,(R Z5618 u107 107)⟩,⟨Z1073,Z2632,(R (R Z5064 u84 84) u107 107),Z5739⟩,⟨(R u1 Z1663 1),Z3375,Z5250,Z6245⟩⟩,⟨⟨⟨(R Z297 u78 78),(R Z7276 u52 52),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1972,Z3876,(R Z5540 u124 124)⟩,⟨(R u14 Z654 14),(R Z2316 u47 47),(R Z4508 u124 124),(R Z5648 u124 124)⟩,⟨(R u71 Z1161 71),(R u126 Z2803 126),(R (R Z5136 u84 84) u124 124),Z5768⟩,⟨Z1750,Z3534,(R Z5290 u124 124),Z6507⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6841 u28 28),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1822,Z3733,(R Z5446 u91 91)⟩,⟨⟨(R u7 Z338 7),(R (R Z7603 u52 52) u95 95),(R u7 Z338 7),(R u7 Z338 7)⟩,Z2052,(R Z4246 u124 124),(R Z5570 u124 124)⟩,⟨(R Z808 u78 78),(R u126 Z2382 126),(R Z4584 u124 124),Z5681⟩,⟨Z1358,(R (R Z2926 u119 119) u128 128),(R (R Z5176 u84 84) u124 124),(R (R (R Z5809 u107 107) u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6969 u52 52),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1869 u108 108),Z3789,(R (R Z5474 u91 91) u107 107)⟩,⟨⟨Z440,(R (R Z7732 u52 52) u119 119),Z440,Z440⟩,Z2080,Z4380,Z5602⟩,⟨Z976,Z2495,Z4662,(R Z5718 u107 107)⟩,⟨(R u62 (R u14 Z1520 14) 62),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z5232,(R (R Z5845 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z7153,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1924,Z3854,(R (R Z5504 u91 91) u124 124)⟩,⟨(R (R u76 Z596 76) u108 108),(R u44 Z2198 44),Z4446,(R (R Z5623 u107 107) u124 124)⟩,⟨Z1079,(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z5100 u84 84) u91 91) u124 124),(R Z5748 u124 124)⟩,⟨(R (R Z1706 u105 105) u113 113),Z3413,(R Z5266 u124 124),(R Z6341 u52 52)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z7343 u28 28),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1976,Z3881,Z5547⟩,⟨(R u14 Z667 14),(R u111 Z2325 111),Z4526,Z5655⟩,⟨Z1195,(R u126 Z2812 126),(R (R Z5146 u84 84) u124 124),Z5775⟩,⟨Z1756,Z3589,(R Z5301 u124 124),Z6724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z6861 u52 52),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u44 Z1829 44),Z3739,(R Z5454 u91 91)⟩,⟨⟨(R u71 Z361 71),(R Z7616 u52 52),(R u71 Z361 71),(R u71 Z361 71)⟩,Z2061,(R Z4328 u91 91),(R Z5582 u124 124)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z2396 u78 78),(R (R Z4614 u107 107) u124 124),(R Z5685 u124 124)⟩,⟨Z1458,(R (R u57 Z2948 57) u59 59),(R (R Z5188 u84 84) u124 124),Z5819⟩⟩,⟨⟨⟨Z88,(R Z6990 u52 52),Z88,Z88⟩,Z1900,Z3805,(R Z5481 u91 91)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z7769 u95 95),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,(R u57 Z2089 57),Z4392,Z5609⟩,⟨Z1032,(R u57 Z2518 57),(R Z4688 u124 124),Z5728⟩,⟨(R (R Z1629 u28 28) u64 64),Z3339,(R Z5238 u107 107),(R Z5858 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7220,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1953,Z3861,Z5513⟩,⟨Z637,(R u44 Z2245 44),Z4481,(R Z5630 u124 124)⟩,⟨(R (R Z1101 u18 18) u54 54),(R Z2740 u54 54),(R Z5108 u84 84),(R Z5757 u107 107)⟩,⟨Z1726,Z3452,Z5273,(R Z6415 u95 95)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z7442 u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u7 Z1996 7),(R Z4150 u84 84),(R Z5552 u107 107)⟩,⟨(R u71 Z733 71),(R u62 Z2351 62),(R Z4546 u124 124),Z5664⟩,⟨Z1223,(R u126 Z2818 126),(R Z5154 u84 84),Z5783⟩,⟨Z1762,Z3596,(R Z5310 u124 124),Z6733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6759,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1813 u107 107),Z3617,(R (R Z5429 u91 91) u124 124)⟩,⟨⟨(R u71 Z329 71),Z7581,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u111 (R u71 Z2018 71) 111),Z4200,(R Z5561 u115 115)⟩,⟨(R u14 Z761 14),(R u62 Z2362 62),Z4562,(R Z5672 u107 107)⟩,⟨(R Z1231 u84 84),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z5792 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6910,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1856,Z3776,(R (R Z5464 u91 91) u107 107)⟩,⟨⟨(R u71 Z368 71),Z7660,(R u71 Z368 71),(R u71 Z368 71)⟩,Z2070,(R Z4340 u91 91),Z5591⟩,⟨(R (R u82 Z913 82) u84 84),(R u111 (R Z2449 u107 107) 111),(R Z4642 u124 124),(R Z5703 u124 124)⟩,⟨(R (R (R (R Z1496 u89 89) u94 94) u95 95) u125 125),(R u62 (R u57 Z3129 57) 62),(R Z5215 u91 91),(R (R Z5830 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z7055,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1911,Z3830,(R Z5490 u91 91)⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z7802 u119 119),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,Z2180,Z4412,Z5614⟩,⟨Z1067,(R u82 Z2602 82),(R Z4724 u124 124),Z5734⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z3357,Z5244,Z6051⟩⟩,⟨⟨⟨(R Z294 u78 78),Z7265,(R Z294 u78 78),(R Z294 u78 78)⟩,Z1966,Z3873,Z5525⟩,⟨(R Z649 u78 78),(R u44 Z2254 44),(R Z4494 u115 115),Z5639⟩,⟨(R u7 Z1135 7),(R (R Z2769 u119 119) u125 125),(R Z5119 u84 84),Z5764⟩,⟨Z1744,Z3527,(R Z5287 u115 115),(R Z6447 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6791 u52 52),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1818,Z3675,(R Z5439 u91 91)⟩,⟨⟨(R u71 Z333 71),(R Z7590 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,Z2042,(R Z4220 u107 107),Z5566⟩,⟨(R u76 Z802 76),(R u62 (R u14 Z2368 14) 62),Z4576,(R Z5676 u107 107)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2920,(R Z5172 u84 84),(R (R Z5800 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z6960,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R Z1866 u108 108),Z3784,(R Z5469 u91 91)⟩,⟨⟨(R u65 Z418 65),Z7713,(R u65 Z418 65),(R u65 Z418 65)⟩,Z2077,(R (R Z4362 u91 91) u124 124),(R Z5596 u124 124)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R u111 Z2482 111),(R Z4654 u115 115),Z5713⟩,⟨(R u62 (R u14 Z1510 14) 62),(R u62 Z3183 62),Z5222,Z5839⟩⟩,⟨⟨⟨Z141,Z7121,Z141,Z141⟩,Z1921,Z3837,(R (R Z5499 u91 91) u115 115)⟩,⟨⟨(R u76 Z584 76),(R Z7825 u52 52),(R u76 Z584 76),(R u76 Z584 76)⟩,(R (R Z2187 u105 105) u122 122),Z4430,(R Z5619 u107 107)⟩,⟨Z1074,(R (R Z2635 u52 52) u59 59),(R Z5065 u84 84),(R Z5741 u124 124)⟩,⟨(R u65 Z1689 65),Z3382,(R Z5253 u115 115),Z6299⟩⟩,⟨⟨⟨(R Z298 u78 78),Z7294,(R Z298 u78 78),(R Z298 u78 78)⟩,Z1973,Z3877,(R Z5542 u107 107)⟩,⟨(R u14 Z656 14),(R Z2318 u47 47),Z4514,(R Z5650 u124 124)⟩,⟨(R u71 Z1167 71),(R u126 Z2806 126),(R Z5140 u84 84),Z5770⟩,⟨Z1752,Z3572,Z5294,(R Z6525 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6843 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u44 Z1823 44),Z3735,(R Z5447 u91 91)⟩,⟨⟨(R u7 Z339 7),Z7605,(R u7 Z339 7),(R u7 Z339 7)⟩,Z2054,(R Z4248 u124 124),Z5573⟩,⟨(R u82 (R u65 Z840 65) 82),(R u126 Z2386 126),(R Z4594 u107 107),(R Z5682 u115 115)⟩,⟨(R (R Z1363 u28 28) u59 59),(R (R Z2928 u119 119) u128 128),(R Z5179 u84 84),(R (R Z5812 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z6972 u28 28),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R Z1870 u108 108),Z3792,(R (R Z5475 u91 91) u107 107)⟩,⟨⟨(R (R Z464 u12 12) u26 26),(R (R Z7734 u28 28) u95 95),(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,Z2081,Z4382,Z5604⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z2506 u108 108) u128 128),(R Z4666 u124 124),(R (R Z5723 u107 107) u124 124)⟩,⟨Z1554,Z3328,(R Z5233 u124 124),(R Z5848 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z7156 u52 52),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1925,Z3858,(R (R Z5506 u91 91) u124 124)⟩,⟨(R (R u76 Z597 76) u108 108),Z2204,(R Z4462 u124 124),Z5625⟩,⟨Z1084,(R (R (R Z2716 u84 84) u115 115) u124 124),(R Z5105 u84 84),(R Z5750 u124 124)⟩,⟨Z1712,Z3422,(R Z5268 u107 107),(R Z6347 u119 119)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7375 u52 52),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1984 7),Z3927,Z5548⟩,⟨(R u14 Z676 14),(R u111 Z2336 111),Z4528,Z5656⟩,⟨Z1197,(R u126 Z2813 126),(R (R Z5148 u84 84) u107 107),(R Z5777 u124 124)⟩,⟨Z1759,Z3591,(R Z5304 u115 115),Z6726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6864,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1831,Z3756,(R Z5456 u91 91)⟩,⟨⟨(R u71 Z362 71),(R Z7621 u52 52),(R u71 Z362 71),(R u71 Z362 71)⟩,Z2062,(R Z4330 u91 91),(R Z5584 u124 124)⟩,⟨(R u90 (R u82 Z899 82) 90),(R u127 (R u111 Z2430 111) 127),(R (R Z4616 u107 107) u124 124),Z5689⟩,⟨Z1469,(R u62 (R u57 Z2966 57) 62),(R (R Z5190 u84 84) u124 124),(R Z5821 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6993 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1902,Z3806,(R Z5485 u91 91)⟩,⟨⟨(R u76 Z481 76),(R (R Z7780 u52 52) u95 95),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u57 Z2095 57),Z4394,Z5610⟩,⟨Z1051,(R (R Z2581 u52 52) u54 54),(R (R Z4702 u115 115) u124 124),Z5729⟩,⟨(R Z1630 u64 64),Z3341,Z5239,(R Z5860 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7238 u28 28),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1955,Z3862,Z5514⟩,⟨Z641,(R u44 Z2247 44),Z4483,Z5632⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z2741 u54 54),(R Z5111 u84 84),(R Z5758 u107 107)⟩,⟨Z1729,Z3505,(R Z5275 u124 124),Z6423⟩⟩,⟨⟨⟨(R u71 Z325 71),Z7461,(R u71 Z325 71),(R u71 Z325 71)⟩,(R u71 Z2007 71),(R (R Z4154 u84 84) u107 107),(R Z5553 u107 107)⟩,⟨(R u111 (R u71 Z740 71) 111),(R u62 Z2354 62),(R Z4548 u124 124),Z5665⟩,⟨Z1224,Z2826,(R (R Z5155 u84 84) u124 124),(R Z5784 u124 124)⟩,⟨Z1763,Z3613,(R Z5418 u91 91),Z6741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6772,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1815 u107 107) u115 115),Z3619,(R Z5432 u91 91)⟩,⟨⟨(R u71 Z330 71),Z7582,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u111 (R u71 Z2021 71) 111),Z4206,Z5562⟩,⟨(R u14 Z774 14),(R u62 (R u14 Z2364 14) 62),Z4564,(R Z5673 u107 107)⟩,⟨(R Z1233 u84 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5165 u84 84),(R (R Z5794 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6919,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1860,Z3778,(R Z5465 u91 91)⟩,⟨⟨(R u71 Z369 71),(R (R Z7688 u28 28) u95 95),(R u71 Z369 71),(R u71 Z369 71)⟩,Z2073,(R Z4342 u91 91),Z5592⟩,⟨Z926,Z2454,(R Z4644 u124 124),(R Z5705 u124 124)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R u62 (R u57 Z3130 57) 62),(R Z5218 u91 91),(R Z5833 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1914,Z3832,(R (R Z5492 u91 91) u124 124)⟩,⟨⟨(R u76 Z578 76),(R Z7806 u52 52),(R u76 Z578 76),(R u76 Z578 76)⟩,(R (R (R Z2183 u105 105) u108 108) u122 122),(R Z4414 u124 124),(R Z5615 u124 124)⟩,⟨Z1070,(R (R Z2607 u113 113) u122 122),(R Z5060 u84 84),Z5735⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z3372,(R Z5245 u124 124),(R Z6095 u52 52)⟩⟩,⟨⟨⟨(R Z295 u78 78),(R Z7270 u52 52),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1968,Z3874,(R Z5530 u124 124)⟩,⟨(R Z650 u78 78),(R u44 Z2256 44),Z4502,(R Z5641 u124 124)⟩,⟨(R u7 Z1149 7),(R (R Z2770 u113 113) u125 125),(R (R Z5125 u84 84) u124 124),Z5765⟩,⟨Z1746,Z3528,Z5288,(R Z6493 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6811,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1819,Z3696,(R (R Z5441 u91 91) u124 124)⟩,⟨⟨Z334,(R Z7591 u28 28),Z334,Z334⟩,Z2044,Z4224,Z5568⟩,⟨(R u76 Z803 76),(R u126 Z2377 126),Z4578,(R (R Z5678 u107 107) u124 124)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2923,(R (R Z5173 u84 84) u115 115),(R (R Z5802 u107 107) u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6961 u28 28),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1867,Z3786,(R (R Z5471 u91 91) u124 124)⟩,⟨⟨(R u65 Z424 65),(R Z7716 u52 52),(R u65 Z424 65),(R u65 Z424 65)⟩,Z2078,(R (R Z4364 u91 91) u124 124),Z5600⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R u111 Z2484 111),Z4658,(R Z5715 u124 124)⟩,⟨(R u62 Z1515 62),(R (R u62 (R Z3194 u54 54) 62) u64 64),Z5227,(R Z5841 u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z7126 u52 52),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1922,Z3839,(R (R (R Z5501 u91 91) u115 115) u124 124)⟩,⟨⟨(R u76 Z589 76),(R (R Z7842 u52 52) u119 119),(R u76 Z589 76),(R u76 Z589 76)⟩,(R (R Z2188 u108 108) u122 122),(R Z4434 u107 107),(R Z5621 u107 107)⟩,⟨Z1076,Z2704,(R (R Z5071 u84 84) u124 124),(R Z5743 u115 115)⟩,⟨(R u65 Z1692 65),Z3385,(R Z5256 u124 124),Z6307⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z7322 u28 28),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1974,Z3878,Z5543⟩,⟨(R u14 Z657 14),Z2320,Z4516,Z5653⟩,⟨Z1182,(R u126 Z2807 126),(R Z5141 u84 84),Z5771⟩,⟨Z1754,Z3574,(R Z5296 u124 124),(R Z6527 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6856,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1825,Z3737,(R Z5450 u91 91)⟩,⟨⟨(R u7 Z340 7),(R Z7610 u52 52),(R u7 Z340 7),(R u7 Z340 7)⟩,Z2057,(R Z4316 u91 91),(R Z5575 u124 124)⟩,⟨(R u82 (R u65 Z843 65) 82),(R u126 Z2388 126),(R Z4596 u107 107),Z5683⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2930 u128 128),(R (R Z5181 u84 84) u124 124),(R (R Z5814 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6982 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1871,Z3801,(R (R Z5477 u91 91) u107 107)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z7743 u28 28),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,Z2082,Z4384,(R Z5606 u124 124)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R u57 Z2509 57),(R Z4668 u124 124),Z5726⟩,⟨Z1559,Z3333,Z5236,(R Z5850 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7178 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1945 u54 54),Z3859,Z5511⟩,⟨Z599,(R u44 Z2243 44),Z4474,Z5626⟩,⟨(R (R Z1098 u18 18) u54 54),(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R Z5106 u84 84) u107 107),(R Z5754 u107 107)⟩,⟨Z1723,Z3428,Z5269,Z6405⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7421 u52 52),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1987 7),(R Z4136 u84 84),(R Z5549 u124 124)⟩,⟨(R u7 Z710 7),(R (R Z2346 u105 105) u125 125),Z4530,(R Z5661 u124 124)⟩,⟨Z1200,(R u126 Z2815 126),(R Z5150 u84 84),(R Z5779 u115 115)⟩,⟨Z1760,Z3593,(R (R Z5305 u115 115) u124 124),(R Z6729 u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6867 u52 52),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u44 Z1833 44),Z3759,(R Z5457 u91 91)⟩,⟨⟨(R u71 Z363 71),(R (R Z7632 u52 52) u119 119),(R u71 Z363 71),(R u71 Z363 71)⟩,Z2067,(R Z4332 u91 91),Z5588⟩,⟨(R u90 (R u82 Z907 82) 90),(R u127 (R u111 Z2435 111) 127),Z4624,(R Z5691 u124 124)⟩,⟨Z1470,(R u62 (R u57 Z2970 57) 62),(R Z5209 u91 91),Z5824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6999 u28 28) u52 52),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1903,Z3827,(R (R Z5486 u91 91) u124 124)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z7797,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,Z2136,Z4396,Z5611⟩,⟨Z1054,(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R Z4704 u115 115) u124 124),(R Z5730 u124 124)⟩,⟨(R (R Z1632 u28 28) u64 64),Z3351,Z5241,(R (R Z5864 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7246 u52 52),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1961,Z3864,(R Z5519 u124 124)⟩,⟨Z644,(R u44 Z2248 44),Z4484,(R Z5633 u115 115)⟩,⟨(R u82 Z1103 82),(R Z2744 u54 54),(R (R Z5113 u84 84) u124 124),(R (R Z5759 u107 107) u124 124)⟩,⟨Z1740,Z3509,(R Z5278 u107 107),Z6429⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z7466 u52 52),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u71 Z2010 71),(R Z4162 u84 84),(R (R Z5557 u107 107) u124 124)⟩,⟨(R u71 Z742 71),(R u62 Z2356 62),(R Z4554 u107 107),Z5666⟩,⟨Z1228,Z2831,(R (R Z5158 u84 84) u107 107),(R Z5786 u124 124)⟩,⟨Z1764,Z3614,(R (R Z5422 u91 91) u107 107),Z6743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6774,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1816 u107 107) u115 115),Z3620,(R Z5433 u91 91)⟩,⟨⟨(R u71 Z331 71),(R Z7586 u52 52),(R u71 Z331 71),(R u71 Z331 71)⟩,Z2030,Z4214,Z5563⟩,⟨(R u76 Z790 76),(R u62 Z2365 62),Z4566,(R Z5674 u107 107)⟩,⟨(R Z1234 u84 84),Z2916,(R Z5166 u84 84),(R Z5796 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6922 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1863,Z3780,(R Z5466 u91 91)⟩,⟨⟨(R u71 Z370 71),Z7705,(R u71 Z370 71),(R u71 Z370 71)⟩,Z2074,(R Z4344 u91 91),(R Z5593 u115 115)⟩,⟨Z938,Z2469,Z4650,Z5709⟩,⟨(R u62 Z1504 62),(R u62 (R u57 Z3131 57) 62),(R Z5219 u91 91),(R Z5835 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7100,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1919,Z3833,(R Z5495 u91 91)⟩,⟨⟨(R u76 Z580 76),(R Z7810 u52 52),(R u76 Z580 76),(R u76 Z580 76)⟩,(R (R (R Z2185 u105 105) u108 108) u122 122),(R Z4416 u124 124),(R Z5617 u107 107)⟩,⟨Z1072,Z2625,(R Z5063 u84 84),(R Z5736 u124 124)⟩,⟨(R (R Z1658 u94 94) u128 128),Z3373,(R Z5249 u107 107),Z6191⟩⟩,⟨⟨⟨Z296,Z7273,Z296,Z296⟩,Z1971,Z3875,Z5534⟩,⟨(R u14 Z653 14),(R u44 Z2259 44),(R Z4506 u124 124),(R (R Z5645 u115 115) u124 124)⟩,⟨(R u71 Z1158 71),(R u126 Z2800 126),(R Z5130 u84 84),(R Z5766 u124 124)⟩,⟨Z1749,Z3531,Z5289,(R Z6495 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6837 u52 52),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u44 Z1820 44),Z3708,(R (R Z5445 u91 91) u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z7592 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,Z2047,Z4226,Z5569⟩,⟨Z804,(R u126 Z2380 126),(R Z4582 u124 124),Z5680⟩,⟨Z1353,(R (R Z2925 u119 119) u128 128),(R Z5174 u84 84),(R (R Z5805 u107 107) u124 124)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z6965,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R Z1868 u108 108),Z3787,(R (R Z5473 u91 91) u107 107)⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z7725 u52 52),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z2079,Z4374,Z5601⟩,⟨(R (R Z969 u91 91) u115 115),(R u111 Z2489 111),Z4660,(R Z5717 u107 107)⟩,⟨(R u62 (R u14 Z1516 14) 62),(R u126 Z3207 126),Z5231,(R Z5843 u115 115)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7150 u52 52),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1923,Z3841,(R Z5503 u91 91)⟩,⟨(R (R u76 Z594 76) u108 108),(R u44 Z2193 44),Z4442,(R Z5622 u107 107)⟩,⟨Z1078,(R (R Z2713 u115 115) u124 124),(R (R Z5098 u84 84) u91 91),(R (R Z5745 u115 115) u124 124)⟩,⟨(R u65 Z1698 65),Z3390,Z5260,Z6331⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z7333 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1975,Z3879,Z5544⟩,⟨(R u14 Z663 14),(R u111 Z2323 111),Z4524,(R Z5654 u107 107)⟩,⟨Z1193,(R u126 Z2809 126),(R Z5144 u84 84),(R Z5772 u124 124)⟩,⟨Z1755,Z3579,Z5299,(R (R Z6563 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6858,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u44 Z1827 44),Z3738,(R (R Z5452 u91 91) u124 124)⟩,⟨⟨(R u7 Z341 7),Z7613,(R u7 Z341 7),(R u7 Z341 7)⟩,Z2059,(R Z4322 u91 91),(R (R Z5579 u115 115) u124 124)⟩,⟨(R u65 Z849 65),(R u126 Z2391 126),(R Z4610 u107 107),Z5684⟩,⟨(R u90 (R u76 Z1432 76) 90),(R u57 Z2942 57),(R (R (R Z5185 u84 84) u115 115) u124 124),(R Z5818 u115 115)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z6986,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,Z1879,Z3803,(R (R (R Z5479 u91 91) u107 107) u124 124)⟩,⟨⟨(R u76 Z470 76),(R Z7749 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u57 Z2086 57),(R Z4386 u107 107),(R Z5608 u107 107)⟩,⟨Z1023,(R u57 Z2512 57),(R Z4686 u124 124),(R Z5727 u115 115)⟩,⟨(R (R Z1628 u28 28) u64 64),Z3335,Z5237,(R (R Z5855 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7216,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1952,Z3860,(R Z5512 u107 107)⟩,⟨(R u14 Z609 14),(R u44 Z2244 44),(R Z4478 u107 107),Z5628⟩,⟨(R Z1100 u54 54),(R (R Z2718 u84 84) u124 124),(R Z5107 u84 84),(R Z5755 u107 107)⟩,⟨Z1724,Z3451,Z5270,Z6407⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7424 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1993 7),(R Z4142 u84 84),(R Z5551 u107 107)⟩,⟨(R u7 Z722 7),Z2348,Z4540,(R Z5663 u107 107)⟩,⟨Z1217,(R u126 Z2816 126),(R Z5153 u84 84),(R (R Z5781 u115 115) u124 124)⟩,⟨Z1761,Z3595,(R Z5308 u124 124),Z6731⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6876 u52 52),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u44 Z1836 44),Z3763,(R Z5460 u91 91)⟩,⟨⟨(R u71 Z364 71),(R Z7647 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z2068,(R (R Z4334 u91 91) u107 107),(R Z5589 u107 107)⟩,⟨(R u90 (R u82 Z908 82) 90),(R u127 (R u111 Z2437 111) 127),Z4626,(R Z5696 u124 124)⟩,⟨Z1472,(R u62 (R u57 Z2971 57) 62),(R Z5210 u91 91),(R Z5826 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7009,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1905,Z3828,(R Z5488 u91 91)⟩,⟨⟨(R Z514 u12 12),Z7798,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u44 Z2151 44),(R Z4404 u115 115),(R Z5612 u115 115)⟩,⟨Z1058,(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z4716 u124 124),Z5732⟩,⟨Z1649,Z3352,(R Z5242 u115 115),(R (R Z5866 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u14 Z267 14),(R (R Z7248 u28 28) u95 95),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1962,Z3866,Z5522⟩,⟨(R Z646 u78 78),(R u44 Z2250 44),Z4486,Z5634⟩,⟨(R u82 Z1108 82),(R (R (R Z2766 u113 113) u119 119) u125 125),(R Z5117 u84 84),Z5761⟩,⟨Z1741,Z3512,(R (R Z5283 u107 107) u124 124),Z6431⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z7568 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u111 (R u71 Z2012 71) 111),(R (R Z4182 u84 84) u124 124),Z5559⟩,⟨(R u111 (R u71 Z746 71) 111),(R u62 (R u14 Z2358 14) 62),(R Z4556 u107 107),Z5668⟩,⟨(R Z1229 u84 84),Z2888,(R (R Z5159 u84 84) u107 107),(R Z5790 u107 107)⟩,⟨Z1773,Z3615,(R Z5423 u91 91),(R Z6746 u52 52)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14902 ok14902)
