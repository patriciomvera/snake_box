import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s34968 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 7674755353052736733222) (lf 90117)) (node (lf 8191210140627843104918) (lf 139650056912948) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047604256) (lf 114359142055956) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16175128805) (lf 7305703363693911605260) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187977) (lf 589831) (lf 1187977) (lf 1187977)) (node (lf 10847144907794593103878) (lf 15705210964) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113263053914246) (lf 134703329247300) (lf 113263053914246) (lf 113263053914246)) (node (lf 1859795) (lf 828759098391920660) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1026943869671735392) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 17046356040) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7305586267904576503816) (lf 16040730831) (lf 16040730831)) (node (lf 3211529) (lf 7674638250666331865110) (lf 3211529) (lf 3211529))) (node (node (lf 1237129) (lf 1144046257217339420) (lf 1237129) (lf 1237129)) (node (lf 105015777091735) (lf 1144039664710877280) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410617757850) (lf 7674755336560062316552) (lf 120410617757850) (lf 120410617757850)) (node (lf 3359031) (lf 7305658338692754096160) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597573) (lf 112159246352395) (lf 1071957878195994672) (lf 1597573)) (node (lf 12953329821) (lf 139652607934516) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545776) (lf 1103478676466827296) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 130857655943338) (lf 7674737324360576057356) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 95118293082253) (lf 1917067) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 125359358771296) (lf 11879620745) (lf 11879620745)) (node (lf 1486230763019452426) (lf 114362363281476) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 3080313) (lf 7453367392674450538516) (lf 3080313) (lf 3080313))) (node (node (lf 12013707411) (lf 1117024658043895920) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 1008926176989413452) (lf 62125695672337) (lf 62125695672337)) (node (lf 101553310987325458780586000) (lf 6493974564656153624584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178773) (lf 7674737329858134196246) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 136350985551916) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639157) (lf 1103463281693196296) (lf 12416639157) (lf 12416639157)) (node (lf 1144037465621381278) (lf 8781316788803793485836) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3342663) (lf 7674701306558673305632) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 128653330571292) (lf 909834889216999492) (lf 1409392645)) (node (lf 15235063971) (lf 123158187999296) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 1103486373316771876) (lf 14161633475) (lf 14161633475)) (node (lf 140203773485263) (lf 6493947549655459119124) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 385035) (lf 125353386082376) (lf 385035) (lf 385035)) (node (lf 129204361715875) (lf 2081002) (lf 129204361715875) (lf 129204361715875)) (node (lf 1679437) (lf 5682227753418909384712) (lf 1679437) (lf 1679437)) (node (lf 140204310257855) (lf 7010456384819777716246) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10182981046450943836164) (lf 125354795368476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12953460881) (lf 1026940576035799124) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 7010510420318724866056) (lf 14295916739) (lf 14295916739)) (node (lf 3490077) (lf 7674593216869081333786) (lf 3490077) (lf 3490077))) (node (node (lf 88521223397517) (lf 9150539918246993887276) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711688377) (lf 1103489669972656136) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564843680) (lf 6125012663782550487052) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3391829) (lf 7010555471708161441828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1105927) (lf 918833285130780683) (lf 8781560015069509140550) (lf 1105927)) (node (lf 125905692565667) (lf 2080840) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1103512761730449446) (lf 125908377182341) (lf 125908377182341)) (node (lf 202317723467824) (lf 6272631656766815633428) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695879) (lf 1080980466318344203) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 8412724209487914467392) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713499443340) (lf 6493920521460625080328) (lf 112713499443340) (lf 112713499443340)) (node (lf 9482770504547611443392) (lf 6272631657866327261206) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 117110136348821) (lf 1053958871506911260) (lf 117110136348821) (lf 117110136348821)) (node (lf 103915996995749) (lf 125358956118102) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232641372183) (lf 8191147077034557440008) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 1071957876719599642) (lf 3309863) (lf 3309863))) (node (node (lf 6375612447) (lf 112162266251316) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372703) (lf 1103486371706159116) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789637) (lf 8781370831999322030092) (lf 15369789637) (lf 15369789637)) (node (lf 3424613) (lf 7305703377987562766374) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3408249) (lf 882806693443436586) (lf 548871)) (node (lf 53330676293649) (lf 1144026467618357300) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115691421857) (lf 1103478675795738646) (lf 106115691421857) (lf 106115691421857)) (node (lf 2040039) (lf 855785093665898508) (lf 2040039) (lf 2040039))) (node (node (lf 352267) (lf 13690830859) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 15033172054) (lf 15503515811) (lf 15503515811)) (node (lf 1035941177349128326) (lf 134703731900490) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2040053) (lf 7674638249566820237332) (lf 2040053) (lf 2040053))) (node (node (lf 10805715081) (lf 1117015861950873696) (lf 10805715081) (lf 10805715081)) (node (lf 7449600047) (lf 131957099724872) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 8781325793804024987656) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 936849887629803542) (lf 3326217) (lf 3326217))) (node (node (lf 1319061) (lf 8486313016404165951532) (lf 1319061) (lf 1319061)) (node (lf 105015642841239) (lf 1144046262049177700) (lf 105015642841239) (lf 105015642841239)) (node (lf 12913153249393488019486) (lf 8781650052977196253192) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3408193) (lf 828759099197227040) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 126452897726475) (lf 7674728336952530599984) (lf 1204363)) (node (lf 123708011454621) (lf 8855473082258443518004) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 1103489671583268896) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13503521126143398363182) (lf 8781587004781436207116) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112710479093893) (lf 16643981323) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515697) (lf 136354475212896) (lf 1515697) (lf 1515697)) (node (lf 120410282221763) (lf 1103492972668338246) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040055) (lf 7453376399873705295892) (lf 2040055) (lf 2040055))) (node (node (lf 14161207443) (lf 1053936881274028060) (lf 14161207443) (lf 14161207443)) (node (lf 11879702701) (lf 1080983771027472460) (lf 11879702701) (lf 11879702701)) (node (lf 132506252353743) (lf 7305631303900850290696) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293461) (lf 6125039693076896153626) (lf 3293461) (lf 3293461))) (node (node (lf 981871590655615114) (lf 128654403764268) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 136902151184567) (lf 1103469878763061256) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818512) (lf 6272568601973985820684) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162443) (lf 7674728328156437577760) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 909835988728627270) (lf 4630683653)) (node (lf 12013887651) (lf 136352327729216) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 108862657576996) (lf 46734412161093) (lf 46734412161093)) (node (lf 9372026984762366017742) (lf 8191048004439824875540) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 647215) (lf 1008918475777507404) (lf 647215) (lf 647215)) (node (lf 1053936882281627786) (lf 128655745941568) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 44535388872717) (lf 6272523563778688778248) (lf 44535388872717) (lf 44535388872717)) (node (lf 1153061708849987774) (lf 7674539171474529533974) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 14295408787) (lf 136349911810076) (lf 14295408787) (lf 14295408787)) (node (lf 8855301943827497320592) (lf 139652608196692) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 981901281160872082) (lf 8191102041038283653128) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3244321) (lf 7305676349792728727578) (lf 3244321) (lf 3244321))) (node (node (lf 103914386186381) (lf 1008926174841929772) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559197) (lf 111059801817096) (lf 12953559197) (lf 12953559197)) (node (lf 15369789603) (lf 7305604284502109274124) (lf 15369789603) (lf 15369789603)) (node (lf 3539285) (lf 891813892295540772) (lf 3539285) (lf 3539285)))) (node (node (node (lf 581639) (lf 119858848161844) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 123158993305676) (lf 15369347237) (lf 15369347237)) (node (lf 1026937276495052932) (lf 107763548586026) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507191877809) (lf 7674584206371291693076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7600842271574581133446) (lf 125353654517846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 103915728511117) (lf 1053967670015983680) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 7453151213295266594824) (lf 5436465223) (lf 5436465223)) (node (lf 3219847) (lf 7674584207470803320854) (lf 3219847) (lf 3219847))) (node (node (lf 47832446984211) (lf 1080949679992782876) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759972) (lf 139653278367830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 891813890416492552) (lf 16711950549) (lf 16711950549)) (node (lf 3244331) (lf 8191246166121964421146) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 125356405981236) (lf 6375596055) (lf 6375596055)) (node (lf 140200551833775) (lf 114358605185036) (lf 140200551833775) (lf 140200551833775)) (node (lf 1892455) (lf 6494001588452941152268) (lf 1892455) (lf 1892455)) (node (lf 3359079) (lf 909828290939273254) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 1071957877793341482) (lf 286739)) (node (lf 10625756967207516225552) (lf 1144030865664933940) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197744817) (lf 1103490770423824406) (lf 141300197744817) (lf 141300197744817)) (node (lf 2040049) (lf 936849886958714892) (lf 2040049) (lf 2040049))) (node (node (lf 1400971) (lf 1785995) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 16643981398) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120437257) (lf 134706147819630) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114800375) (lf 891813891221798932) (lf 17114800375) (lf 17114800375))) (node (node (lf 14027202705) (lf 1080989262411497483) (lf 14027202705) (lf 14027202705)) (node (lf 11745452199) (lf 8265096220299510841420) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 828747002958528520) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293453) (lf 7453340372176197894166) (lf 3293453) (lf 3293453))) (node (node (lf 1515681) (lf 981884785868062764) (lf 1515681) (lf 1515681)) (node (lf 135802505322647) (lf 139654621642872) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202833862863) (lf 6124985642184786214924) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522881) (lf 882806692772347936) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 10469212171) (lf 7674737344151785357360) (lf 1597587)) (node (lf 123708011454609) (lf 12214403126) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033746499) (lf 1103496268653133856) (lf 5033746499) (lf 5033746499)) (node (lf 132507192090831) (lf 6493929535256949604372) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7526974222789667537028) (lf 2080907) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 131956697071716) (lf 1400875) (lf 1400875)) (node (lf 129206509461699) (lf 1103512763877933126) (lf 129206509461699) (lf 129206509461699)) (node (lf 2105533) (lf 7674755343157132083220) (lf 2105533) (lf 2105533))) (node (node (lf 1220629) (lf 981883685282676764) (lf 1220629) (lf 1220629)) (node (lf 16174686383) (lf 1144037464345411660) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353681) (lf 8781370829800298774536) (lf 132506252353681) (lf 132506252353681)) (node (lf 3277079) (lf 7231844337501482516506) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 981896880496148524) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526453) (lf 1103473177297993736) (lf 12953526453) (lf 12953526453)) (node (lf 15101321425) (lf 7231799293808627335180) (lf 15101321425) (lf 15101321425)) (node (lf 3293515) (lf 8191246169420499304480) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13221568645) (lf 1008900880973791243) (lf 936859785516154954) (lf 13221568645)) (node (lf 55528894275619) (lf 704584) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 1103503965503078436) (lf 55531042086981) (lf 55531042086981)) (node (lf 9372026984762097385646) (lf 828750302298767380) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302673) (lf 1026932874555457612) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 9150539929242110165056) (lf 26941055131661) (lf 26941055131661)) (node (lf 1495239061920055308) (lf 7453115184498247565320) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 17249067249) (lf 7010483406417541988374) (lf 17249067249) (lf 17249067249))) (node (node (lf 10537312389) (lf 1144019868937879580) (lf 10537312389) (lf 10537312389)) (node (lf 12282388643) (lf 1144039663905570900) (lf 12282388643) (lf 12282388643)) (node (lf 186922681532436) (lf 7231889363602151653384) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195173) (lf 828759098794573850) (lf 3195173) (lf 3195173))) (node (node (lf 846764701413228692) (lf 8412724198492798189612) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 864795044384964764) (lf 1103512759717183496) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15772442819) (lf 6125039685380314759180) (lf 15772442819) (lf 15772442819)) (node (lf 3375457) (lf 7674701308757696561188) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 1116991672695062580) (lf 1630343) (lf 1630343)) (node (lf 125906229502117) (lf 131955086458956) (lf 125906229502117) (lf 125906229502117)) (node (lf 47833655337027) (lf 107763951239216) (lf 47833655337027) (lf 47833655337027)) (node (lf 1153054011731607728) (lf 828753600833699860) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 3288473613) (lf 17046757462) (lf 3288473613) (lf 3288473613)) (node (lf 846773498580123788) (lf 8855473088855513284672) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6375989323) (lf 5682272789415183171592) (lf 6375989323) (lf 6375989323)) (node (lf 3318163) (lf 7305658333195195957270) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044239291965446) (lf 1035947771532460060) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9002857885867424645268) (lf 139653279334500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16644833492) (lf 1071957875511640072) (lf 16644833492) (lf 16644833492)) (node (lf 3178801) (lf 7010501426313609642016) (lf 3178801) (lf 3178801))) (node (node (lf 12819112095) (lf 17047126068) (lf 12819112095) (lf 12819112095)) (node (lf 1144019871287656606) (lf 1103478675661520916) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 196819494158374) (lf 7453232280287582666764) (lf 196819494158374) (lf 196819494158374)) (node (lf 3244399) (lf 7453367402570055188518) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 891813893100847152) (lf 1106053)) (node (lf 123705863954589) (lf 1008926175378800692) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115557105825) (lf 1103490770692259866) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411765419) (lf 7453340366678639755276) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 80999653353768227677749252) (lf 15301640203) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 1917146) (lf 1450151) (lf 1450151)) (node (lf 1477224663142137864) (lf 1103490773510832196) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 17114783927) (lf 1071957876316946452) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 1117019160485757030) (lf 1812111379) (lf 1812111379)) (node (lf 16040452263) (lf 1144030867275546700) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192781) (lf 8191047997842755108872) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 7674728322658879438870) (lf 3244303) (lf 3244303))) (node (node (lf 10404098780955983101962) (lf 14631141420) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076626847213796245654) (lf 16443375696) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479630) (lf 7305577262904345001996) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3211591) (lf 999900283084193824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 872488965) (lf 1008892087498440732) (lf 891817192172601406) (lf 872488965)) (node (lf 2885984291) (lf 112163071557696) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 130852622024736) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735727) (lf 7674521155976508391444) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 139275) (lf 128655745875975) (lf 139275) (lf 139275)) (node (lf 1342097980609806346) (lf 136354877866086) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 8634004080183119200394) (lf 122059750096976) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 141304358887647) (lf 8781587009179482718228) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 29139004465157) (lf 112160655638556) (lf 29139004465157) (lf 29139004465157)) (node (lf 16174686381) (lf 1144046260438564940) (lf 16174686381) (lf 16174686381)) (node (lf 8855446076609906966672) (lf 7010501413119470108680) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195163) (lf 7305649328194964455450) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635340) (lf 981901278542725164) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 16711622837) (lf 96766150443016) (lf 16711622837) (lf 16711622837)) (node (lf 17248821457) (lf 8191029985643268849676) (lf 17248821457) (lf 17248821457)) (node (lf 3178833) (lf 7305658340891777351716) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074183301) (lf 128654404280364) (lf 1071978769453793374) (lf 11074183301)) (node (lf 10773348927598900822020) (lf 15435874376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182403) (lf 1103486373450989606) (lf 125908377182403) (lf 125908377182403)) (node (lf 202317723713616) (lf 7674566191972782178324) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433739) (lf 116557292945492) (lf 1433739) (lf 1433739)) (node (lf 1351106279510458380) (lf 139650862334016) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912724033677) (lf 5534689829625983565832) (lf 114912724033677) (lf 114912724033677)) (node (lf 17249018049) (lf 7674566193072293806102) (lf 17249018049) (lf 17249018049))) (node (node (lf 14295408773) (lf 8855355975473992138780) (lf 14295408773) (lf 14295408773)) (node (lf 20669964324) (lf 1080992567657365588) (lf 20669964324) (lf 20669964324)) (node (lf 14295916693) (lf 7010555456314998652936) (lf 14295916693) (lf 14295916693)) (node (lf 3162407) (lf 891813891624452122) (lf 3162407) (lf 3162407))) (node (node (lf 1302559) (lf 1144046258291081260) (lf 1302559) (lf 1302559)) (node (lf 11732417495893667069982) (lf 1103473177566429196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 23891583044) (lf 7231844329804901122060) (lf 23891583044) (lf 23891583044)) (node (lf 3514795) (lf 8781541981979301953572) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 1008906381149601846) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 14631469140) (lf 1368103) (lf 1368103)) (node (lf 56630687899719) (lf 1103503966308384816) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 7674593213570546450452) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 15705260171) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 119860458258504) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 6272568599774962565128) (lf 7449862223) (lf 7449862223)) (node (lf 3482023) (lf 7231889371298733047830) (lf 3482023) (lf 3482023))) (node (node (lf 10134659209) (lf 1053967667600064540) (lf 10134659209) (lf 10134659209)) (node (lf 170428463505430) (lf 139654621511800) (lf 170428463505430) (lf 170428463505430)) (node (lf 120410684874907) (lf 8191210127429340741640) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309873) (lf 6494001599448057430048) (lf 3309873) (lf 3309873))) (node (node (lf 14966579355) (lf 1144019870548492340) (lf 14966579355) (lf 14966579355)) (node (lf 1581121) (lf 107762072190996) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 7453250294686092181516) (lf 16040911047) (lf 16040911047)) (node (lf 3375473) (lf 7453376409769309945894) (lf 3375473) (lf 3375473)))))) (node (node (node (node (node (lf 155653) (lf 3506545) (lf 8781559997477323096102) (lf 155653)) (node (lf 1318945) (lf 981896881033019444) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 1103469879702585366) (lf 175926222913568) (lf 175926222913568)) (node (lf 16711999717) (lf 7453277316283856453644) (lf 16711999717) (lf 16711999717))) (node (node (lf 1138699) (lf 1105992) (lf 1138699) (lf 1138699)) (node (lf 10847144912193109417990) (lf 131955623329876) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177349128326) (lf 13154844740) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 7231916391796985692180) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1035951068658057312) (lf 10805715085) (lf 10805715085)) (node (lf 7449468971) (lf 131956025983048) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 7453160220494521352200) (lf 13893198023) (lf 13893198023)) (node (lf 3227913) (lf 882806692101259286) (lf 3227913) (lf 3227913))) (node (node (lf 1515671) (lf 98967589650476) (lf 1515671) (lf 1515671)) (node (lf 135802505339063) (lf 1144050659827318880) (lf 135802505339063) (lf 135802505339063)) (node (lf 999919527894007962) (lf 8191264170624869285896) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3522871) (lf 7674593220167616217120) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204359) (lf 116557292929035) (lf 7305766433879904206896) (lf 1204359)) (node (lf 15100813469) (lf 1144037462734798900) (lf 15100813469) (lf 15100813469)) (node (lf 9445602264933595545760) (lf 96767761055776) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 129207784521898) (lf 8191246158425383026700) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 112710479126669) (lf 16107044875) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450149) (lf 126458870415456) (lf 1450149) (lf 1450149)) (node (lf 113813212455107) (lf 1103503967650562116) (lf 113813212455107) (lf 113813212455107)) (node (lf 3080313) (lf 7674728321559367811092) (lf 3080313) (lf 3080313))) (node (node (lf 14161191059) (lf 94568469331996) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1026940575498928204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 101553901350691461298487312) (lf 828750301493461000) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3195157) (lf 8191246163922941165590) (lf 3195157) (lf 3195157))) (node (node (lf 120407194820755) (lf 17047060524) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614297269) (lf 81372987424776) (lf 136901614297269) (lf 136901614297269)) (node (lf 1144036915530023070) (lf 5903633720499123699724) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408201) (lf 8781505950983259668512) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483134469) (lf 1080949681536499740) (lf 936856486981271620) (lf 2483134469)) (node (lf 11476983971) (lf 125357211287616) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 1103489671851704356) (lf 15235375299) (lf 15235375299)) (node (lf 140203773485231) (lf 828747003763834900) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 647179) (lf 17046757448) (lf 647179) (lf 647179)) (node (lf 783720904639398026) (lf 136355548954736) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 5903588682303826657288) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203773386943) (lf 7231817313704694988822) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10182981059645083369476) (lf 126454307012636) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 16174817457) (lf 1035947775290556500) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 7231871349203642138632) (lf 14295916691) (lf 14295916691)) (node (lf 3522845) (lf 6494019610548032061466) (lf 3522845) (lf 3522845))) (node (node (lf 103914654638235) (lf 1144030865128063020) (lf 103914654638235) (lf 103914654638235)) (node (lf 2039993) (lf 1103490769484300296) (lf 2039993) (lf 2039993)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (node (lf 3424597) (lf 7305703376888051138596) (lf 3424597) (lf 3424597)))) (node (node (node (lf 73735) (lf 954862086109429812) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 116561923440716) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026937276964839618) (lf 1103478677137915946) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 17248952559) (lf 6493992585651732906004) (lf 17248952559) (lf 17248952559))) (node (node (lf 1433759) (lf 1117009264881107028) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 8486511185782886891584) (lf 95119232770189) (lf 95119232770189)) (node (lf 114362968211596) (lf 828743704423596040) (lf 114362968211596) (lf 114362968211596)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 117110136283269) (lf 8855392004271011168284) (lf 117110136283269) (lf 117110136283269)) (node (lf 103915996995733) (lf 1026943867054456918) (lf 103915996995733) (lf 103915996995733)) (node (lf 188022797295686) (lf 8781442887394336833544) (lf 188022797295686) (lf 188022797295686)) (node (lf 3326247) (lf 7305793443383040573466) (lf 3326247) (lf 3326247))) (node (node (lf 2080595991) (lf 116560312827956) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117047) (lf 107761535320076) (lf 140200686117047) (lf 140200686117047)) (node (lf 125909316706469) (lf 828752500785184780) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457381) (lf 7674638259462424887334) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 891813892698193962) (lf 155659)) (node (lf 10625612834976808796176) (lf 981901279079596084) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691389089) (lf 12349259798) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712081637) (lf 882806691430170636) (lf 16712081637) (lf 16712081637))) (node (node (lf 614411) (lf 14227767307) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 15301640278) (lf 12282355879) (lf 12282355879)) (node (lf 44535120453701) (lf 134704134553680) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007269) (lf 8781442893991406600212) (lf 2007269) (lf 2007269))) (node (node (lf 14026940553) (lf 139653010219104) (lf 14026940553) (lf 14026940553)) (node (lf 11879702699) (lf 17047568456) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 5903651732698609958920) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 999900282413105174) (lf 3178765) (lf 3178765))) (node (node (lf 1220745) (lf 8855247897879028072492) (lf 1220745) (lf 1220745)) (node (lf 100617327796375) (lf 139653682085990) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 5534689831825006821388) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440961) (lf 7231916398394055458848) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 131950455947275) (lf 8191237171017337569328) (lf 1335435)) (node (lf 12953329809) (lf 139653681676340) (lf 12953329809) (lf 12953329809)) (node (lf 1597507) (lf 107762877497376) (lf 1597507) (lf 1597507)) (node (lf 13503521126143398363182) (lf 5903633724897170210836) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 112711552835717) (lf 16644137080) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450121) (lf 17047486560) (lf 1450121) (lf 1450121)) (node (lf 129206375243971) (lf 1103496271203270726) (lf 129206375243971) (lf 129206375243971)) (node (lf 2105593) (lf 7674737328758622568468) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 9150359765465805717532) (lf 12013756563) (lf 12013756563)) (node (lf 106114751783085) (lf 8412724216084984234060) (lf 106114751783085) (lf 106114751783085)) (node (lf 132506252353741) (lf 7453205256490795139080) (lf 132506252353741) (lf 132506252353741)) (node (lf 3162391) (lf 6272613645666841002010) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 1116987273641525292) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1515703) (lf 87970057289736) (lf 1515703) (lf 1515703)) (node (lf 193520556818464) (lf 6493929530858903093260) (lf 193520556818464) (lf 193520556818464)) (node (lf 3195211) (lf 8191237162221244547104) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 94567060389932) (lf 936857586492899398) (lf 4630814725)) (node (lf 15235113123) (lf 17047224384) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 1103492970386636836) (lf 55530505183301) (lf 55530505183301)) (node (lf 9372026984762366017710) (lf 6051252713483388846100) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81605370723245044590002182) (lf 1008918476045942860) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1053937981793255562) (lf 1053954475876253760) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1495239061920104516) (lf 6493884492663606050824) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1153061708313116862) (lf 6051252714582900473878) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 99516339626131) (lf 17046929436) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282405043) (lf 8412724220483030745172) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 8781397851398063046664) (lf 1744981) (lf 1744981)) (node (lf 3277089) (lf 7674611231267590848538) (lf 3277089) (lf 3277089))) (node (node (lf 103914654638221) (lf 1026940573351444524) (lf 103914654638221) (lf 103914654638221)) (node (lf 12685058221) (lf 1103496267042521096) (lf 12685058221) (lf 12685058221)) (node (lf 15772475619) (lf 7453178237092054122508) (lf 15772475619) (lf 15772475619)) (node (lf 3359063) (lf 936849888569327652) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 1008905281637974068) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 125358016593996) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 134702523875376) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248952529) (lf 8191093040436098662420) (lf 17248952529) (lf 17248952529))) (node (node (lf 1187857) (lf 131950455947350) (lf 1187857) (lf 1187857)) (node (lf 103915460010125) (lf 8855464081656258527296) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005711) (lf 7674512142180183867400) (lf 6376005711) (lf 6376005711)) (node (lf 3227907) (lf 8191093041535610290198) (lf 3227907) (lf 3227907))) (node (node (lf 47832447049751) (lf 1116978477548617756) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 17047568470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843413) (lf 909828288926007304) (lf 1843413) (lf 1843413)) (node (lf 3260715) (lf 6125057710773940551712) (lf 3260715) (lf 3260715))) (node (node (lf 6375858207) (lf 15704948788) (lf 6375858207) (lf 6375858207)) (node (lf 140200551833759) (lf 1103503963892465676) (lf 140200551833759) (lf 140200551833759)) (node (lf 61029808136231) (lf 828753600296828940) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457383) (lf 936849888703545382) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 7305766430581369323562) (lf 548883)) (node (lf 10625756967207516209168) (lf 1008905279020646452) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 141300197744801) (lf 114359276273686) (lf 141300197744801) (lf 141300197744801)) (node (lf 136355549855972) (lf 999900281742016524) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1663115) (lf 15033491552) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 2080854) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1477224663142154308) (lf 1103489673596534846) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 16712130791) (lf 909828289731313684) (lf 16712130791) (lf 16712130791))) (node (node (lf 7674638256168252833928) (lf 1080989264223535204) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819226795) (lf 1053958874728136780) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 7231817306008113594376) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326221) (lf 7674701301061115166742) (lf 3326221) (lf 3326221))) (node (node (lf 1515657) (lf 11543314476) (lf 1515657) (lf 1515657)) (node (lf 7010591510958326464662) (lf 16442785800) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862815) (lf 6493920523659648335884) (lf 140202833862815) (lf 140202833862815)) (node (lf 3547567) (lf 891813892027105312) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 10470121500) (lf 8191246178216592326704) (lf 1597603)) (node (lf 8265006124671624773776) (lf 125356540198966) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 13356277955) (lf 114359947362336) (lf 13356277955) (lf 13356277955)) (node (lf 132507192090799) (lf 828744804740546580) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046280383705464964) (lf 1008911878707740736) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10994466657705893576714) (lf 136354743648356) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314800843) (lf 1103496271471706186) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007229) (lf 8191264177221939052564) (lf 2007229) (lf 2007229))) (node (node (lf 29139004465171) (lf 8412526031313100505116) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 1053967670821290060) (lf 132504104607919) (lf 132504104607919)) (node (lf 1080987069898670284) (lf 6272631650169745866760) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3293463) (lf 7305631313796454940698) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 1053954474534076460) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526453) (lf 1103475376321282056) (lf 12953526453) (lf 12953526453)) (node (lf 17248821471) (lf 7305586270103599759372) (lf 17248821471) (lf 17248821471)) (node (lf 3342667) (lf 7674755349754201849888) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000375941) (lf 1026915282100977708) (lf 1071967774337515594) (lf 10000375941)) (node (lf 55528894341157) (lf 1785928) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1103512761596231716) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9372022478413690945710) (lf 7231844334202947633172) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1433745) (lf 1080976069815566412) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 1144030866470240320) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082885) (lf 7674476113383164837896) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249067233) (lf 7231844335302459260950) (lf 17249067233) (lf 17249067233))) (node (node (lf 12147990677) (lf 954848888547246108) (lf 12147990677) (lf 12147990677)) (node (lf 12282388627) (lf 8855473099850629562452) (lf 12282388627) (lf 12282388627)) (node (lf 186922681532436) (lf 7453250292487068925960) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227941) (lf 7231916395095520575514) (lf 3227941) (lf 3227941))) (node (node (lf 846764701413228684) (lf 9150611975841031946284) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1564735) (lf 81373255860236) (lf 1564735) (lf 1564735)) (node (lf 15772442787) (lf 6493974566855176880140) (lf 15772442787) (lf 15772442787)) (node (lf 3408225) (lf 7674728330355460833316) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 139650056749067) (lf 1122313) (lf 1122313)) (node (lf 125905692565637) (lf 136353133035596) (lf 125905692565637) (lf 125905692565637)) (node (lf 56629748359235) (lf 1103490772168654896) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023669) (lf 7231871355800711905300) (lf 2023669) (lf 2023669))) (node (node (lf 5435957261) (lf 125358956118027) (lf 5435957261) (lf 5435957261)) (node (lf 846771849111306380) (lf 1080992566315188288) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449731147) (lf 5903633718300100444168) (lf 7449731147) (lf 7449731147)) (node (lf 3326211) (lf 7674593214670058078230) (lf 3326211) (lf 3326211))) (node (node (lf 12282159251) (lf 128657491460124) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 136355147104376) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 7231979435594699227144) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 7231862355198526914592) (lf 3211569) (lf 3211569))) (node (node (lf 14966595743) (lf 981890283963154484) (lf 14966595743) (lf 14966595743)) (node (lf 1144019871287591070) (lf 12349243412) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 16040911075) (lf 7674593209172499939340) (lf 16040911075) (lf 16040911075)) (node (lf 3285391) (lf 7674728331454972461094) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 909828291610361904) (lf 1138821)) (node (lf 12953329823) (lf 1026940573888315444) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695665) (lf 1103472079396962336) (lf 141300197695665) (lf 141300197695665)) (node (lf 129207851638955) (lf 7674701295563557027852) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000833945388945089052676) (lf 15435874315) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1515687) (lf 16107913328) (lf 1515687) (lf 1515687)) (node (lf 1663051) (lf 108864805060676) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 7305766418486741418004) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 131957099724811) (lf 1812127763) (lf 1812127763)) (node (lf 16040583343) (lf 119860458340428) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192777) (lf 6051252706886319079432) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 8191237156723686408214) (lf 3260687) (lf 3260687))) (node (node (lf 10404098780955983101962) (lf 123156845821996) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076653869361651826838) (lf 16443490398) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 7453151215494289850380) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227975) (lf 1071957877122252832) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409359877) (lf 1026906486007955484) (lf 909831590682116158) (lf 1409359877)) (node (lf 2886000675) (lf 116561118134336) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 1103473179177041956) (lf 13624729795) (lf 13624729795)) (node (lf 140203773485287) (lf 8781325800401094754324) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 253969) (lf 128655745875979) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 17047535718) (lf 96218878664867) (lf 96218878664867)) (node (lf 8634058124478226456714) (lf 1103512765488545886) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 141304358756543) (lf 5903651740395191353366) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 46731190509573) (lf 116558702215196) (lf 46731190509573) (lf 46731190509573)) (node (lf 106114751766673) (lf 1080980466318360660) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069898670224) (lf 7453223270889304653832) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3277083) (lf 6272640667264605274138) (lf 3277083) (lf 3277083))) (node (node (lf 1279038238836817932) (lf 8486457131592242069548) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622837) (lf 134702523547656) (lf 16711622837) (lf 16711622837)) (node (lf 15101206689) (lf 8781325796003048243212) (lf 15101206689) (lf 15101206689)) (node (lf 3211601) (lf 828755800930730020) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221666949) (lf 1116987274648551468) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 11611185315) (lf 1917000) (lf 11611185315) (lf 11611185315)) (node (lf 125908377247941) (lf 1103489671985922086) (lf 125908377247941) (lf 125908377247941)) (node (lf 202317723713584) (lf 8191075026037589147668) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695883) (lf 1026937272333533268) (lf 1695883) (lf 1695883)) (node (lf 1351104630041640972) (lf 1026940574693621824) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114362968260804) (lf 5682263782215928414216) (lf 114362968260804) (lf 114362968260804)) (node (lf 17248952545) (lf 8191075027137100775446) (lf 17248952545) (lf 17248952545))) (node (node (lf 14295670933) (lf 9150503880653881835548) (lf 14295670933) (lf 14295670933)) (node (lf 20669964308) (lf 139653681938516) (lf 20669964308) (lf 20669964308)) (node (lf 117112149942421) (lf 7231916385199915925512) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211559) (lf 909828290133966874) (lf 3211559) (lf 3211559))) (node (node (lf 2214846491) (lf 981884786404933684) (lf 2214846491) (lf 2214846491)) (node (lf 11732417495893667069982) (lf 91268860657676) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 23891583012) (lf 7305631306099873546252) (lf 23891583012) (lf 23891583012)) (node (lf 3539297) (lf 8781587017975575740452) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1188989884648439812) (lf 1080963975187660854) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 30239724199971) (lf 123159530176596) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 1103512762401538096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023651) (lf 8781397857995132813332) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 131956026204272) (lf 3288604689) (lf 3288604689)) (node (lf 3288719399) (lf 1080980466318344264) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 6493929528659879837704) (lf 14027448523) (lf 14027448523)) (node (lf 3514795) (lf 828759098526138390) (lf 3514795) (lf 3514795))) (node (node (lf 1237141) (lf 1144039660147474460) (lf 1237141) (lf 1237141)) (node (lf 170427993604118) (lf 8486529217773582450784) (lf 170427993604118) (lf 170427993604118)) (node (lf 122060489244874) (lf 8781505937789120135176) (lf 122060489244874) (lf 122060489244874)) (node (lf 3391797) (lf 828753601639006240) (lf 3391797) (lf 3391797))) (node (node (lf 12819095703) (lf 918833285130944564) (lf 12819095703) (lf 12819095703)) (node (lf 35738356162593) (lf 1103490770289606676) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911015) (lf 828759097855049740) (lf 16040911015) (lf 16040911015)) (node (lf 3408241) (lf 7674737338654227218470) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 8191291208715307974694) (lf 286725)) (node (lf 53330676293663) (lf 8412634130898297126964) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691421881) (lf 1103472078725873686) (lf 106115691421881) (lf 106115691421881)) (node (lf 1892581) (lf 7674638245168773726220) (lf 1892581) (lf 1892581))) (node (node (lf 106507) (lf 589835) (lf 106507) (lf 106507)) (node (lf 11745419427) (lf 136353669906516) (lf 11745419427) (lf 11745419427)) (node (lf 126457193447558) (lf 134703463465030) (lf 126457193447558) (lf 126457193447558)) (node (lf 1728691) (lf 7305703368091958116372) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1080987064931844192) (lf 11879456909) (lf 11879456909)) (node (lf 4228243495) (lf 17047437384) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 7674521149379438624776) (lf 14966972619) (lf 14966972619)) (node (lf 3260681) (lf 891813891356016662) (lf 3260681) (lf 3260681))) (node (node (lf 10805747849) (lf 981883686356418604) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 1144040764490956900) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 8781559980984648679432) (lf 1826911) (lf 1826911)) (node (lf 3309887) (lf 8781397864592202580000) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1335431) (lf 9060401163) (lf 7305793455477668479024) (lf 1335431)) (node (lf 106113677893777) (lf 8486529193584326639668) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 134702523744288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1071985919098699946) (lf 8781541968785162420236) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552868493) (lf 16107266160) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515685) (lf 15705309280) (lf 1515685) (lf 1515685)) (node (lf 120410416455883) (lf 122058944790596) (lf 120410416455883) (lf 120410416455883)) (node (lf 3080313) (lf 8191237155624174780436) (lf 3080313) (lf 3080313))) (node (node (lf 10403111059) (lf 981879287236100124) (lf 10403111059) (lf 10403111059)) (node (lf 11216124826914795126800) (lf 1035947774753685580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123709085573325) (lf 7010483398720960593928) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227925) (lf 7674755344256643710998) (lf 3227925) (lf 3227925))) (node (node (lf 711654513434574986) (lf 981890283426283564) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953526455) (lf 1103464381204840456) (lf 12953526455) (lf 12953526455)) (node (lf 1843297) (lf 6051207673089068548108) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 7305793446681575456800) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 999906881764573252) (lf 4630618117)) (node (lf 12013854883) (lf 126456722931776) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 107763145932836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140203773452495) (lf 7231817312605183361044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 385055) (lf 954875280248963148) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 17047617648) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388921869) (lf 6051162634893771505672) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153061708850118878) (lf 7305604289999667413014) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 10537312403) (lf 15704752156) (lf 10537312403) (lf 10537312403)) (node (lf 16174686353) (lf 128657491918932) (lf 16174686353) (lf 16174686353)) (node (lf 14698569923) (lf 7453232278088559411208) (lf 14698569923) (lf 14698569923)) (node (lf 3178785) (lf 828755800259641370) (lf 3178785) (lf 3178785))) (node (node (lf 86322065875085) (lf 1080958476085805100) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559221) (lf 108860778528776) (lf 12953559221) (lf 12953559221)) (node (lf 15772459235) (lf 828747003226963980) (lf 15772459235) (lf 15772459235)) (node (lf 3473749) (lf 7674638258362913259556) (lf 3473749) (lf 3473749)))) (node (node (node (lf 188423) (lf 98965106901044) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 13690912844) (lf 12148121765) (lf 12148121765)) (node (lf 954875284410613892) (lf 134702523826218) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194321) (lf 828752501322055700) (lf 16175194321) (lf 16175194321))) (node (node (lf 1695903) (lf 14630838358) (lf 1695903) (lf 1695903)) (node (lf 103915460059277) (lf 1053965470992695360) (lf 103915460059277) (lf 103915460059277)) (node (lf 1695823) (lf 7231790284410349322248) (lf 1695823) (lf 1695823)) (node (lf 3187075) (lf 7231862349700968775702) (lf 3187075) (lf 3187075))) (node (node (lf 7822230220957683957892) (lf 9150539909450900865052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447573) (lf 139653009899606) (lf 103916265447573) (lf 103916265447573)) (node (lf 188022797295638) (lf 855785093397463048) (lf 188022797295638) (lf 188022797295638)) (node (lf 3162411) (lf 7453376403172240179226) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 14631206964) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117039) (lf 1103490769752735756) (lf 140200686117039) (lf 140200686117039)) (node (lf 15369543845) (lf 7010501415318493364236) (lf 15369543845) (lf 15369543845)) (node (lf 3506533) (lf 882806693175001126) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3449251) (lf 909828291207708714) (lf 286731)) (node (lf 10625756950164884652048) (lf 8412670159695316156468) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 141300197744825) (lf 1103489670912180246) (lf 141300197744825) (lf 141300197744825)) (node (lf 1974501) (lf 891813890684928012) (lf 1974501) (lf 1974501))) (node (node (lf 1155211) (lf 14228217940) (lf 1155211) (lf 1155211)) (node (lf 15503581351) (lf 15435874390) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 13960151120) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 855785094202769428) (lf 2007253) (lf 2007253))) (node (node (lf 11879587985) (lf 1035953267949748324) (lf 11879587985) (lf 11879587985)) (node (lf 12819243183) (lf 139654083772488) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 6125012661583527231496) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 1071957876451164182) (lf 3195149) (lf 3195149))) (node (node (lf 1515669) (lf 9150395803058917769260) (lf 1515669) (lf 1515669)) (node (lf 105015642742935) (lf 1144046262183395430) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202833862875) (lf 5903624713299868942348) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473729) (lf 7674638256163890004000) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597579) (lf 774704906874748956) (lf 8781532981377116962864) (lf 1597579)) (node (lf 15100813457) (lf 9150666023434607001652) (lf 15100813457) (lf 15100813457)) (node (lf 4765294659) (lf 1103490771094913056) (lf 4765294659) (lf 4765294659)) (node (lf 132507192090855) (lf 6051207677487115059220) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 2080775) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515657) (lf 126459138850916) (lf 1515657) (lf 1515657)) (node (lf 129207314784459) (lf 114362497499206) (lf 129207314784459) (lf 129207314784459)) (node (lf 2039993) (lf 8191246162823429537812) (lf 2039993) (lf 2039993))) (node (node (lf 14161240211) (lf 1144008873821437980) (lf 14161240211) (lf 14161240211)) (node (lf 132503030849709) (lf 1053965471798001740) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556881) (lf 7674566185375712411656) (lf 123709085556881) (lf 123709085556881)) (node (lf 3211543) (lf 828750302701420570) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 139649520042028) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 16711622839) (lf 1103472077786349576) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457250336) (lf 828744804203675660) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3244363) (lf 8781532972581023940640) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 119858311290924) (lf 999907981276201030) (lf 9463472261)) (node (lf 8338730055520019054755) (lf 13690830920) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1103496268921569316) (lf 55531042054213) (lf 55531042054213)) (node (lf 8855513644349823500462) (lf 6125039689778361270292) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187979) (lf 1026932874287022156) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 981901279884902464) (lf 1417261) (lf 1417261)) (node (lf 1495239061920104460) (lf 828739306377019400) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1148553160883421374) (lf 6125039690877872898070) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117108525670547) (lf 1053947876390469660) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170915) (lf 1053965472334872660) (lf 12148170915) (lf 12148170915)) (node (lf 22817710148) (lf 6494019600652427411464) (lf 22817710148) (lf 22817710148)) (node (lf 3326241) (lf 8191120065332397817882) (lf 3326241) (lf 3326241))) (node (node (lf 103914386137229) (lf 128657491591212) (lf 103914386137229) (lf 103914386137229)) (node (lf 12685058205) (lf 114358336749576) (lf 12685058205) (lf 12685058205)) (node (lf 15504007363) (lf 8781343810401557757964) (lf 15504007363) (lf 15504007363)) (node (lf 3318163) (lf 999900283352629284) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 1035926879402246196) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 126457528238156) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839556) (lf 1103486374122078256) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 17248952497) (lf 6272640663966070390804) (lf 17248952497) (lf 17248952497))) (node (node (lf 1140957193) (lf 136348502523990) (lf 1140957193) (lf 1140957193)) (node (lf 846773498580123812) (lf 1144039662563393600) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7449747535) (lf 8191020976244990836744) (lf 7449747535) (lf 7449747535)) (node (lf 3260675) (lf 828753600967917590) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 139648446414876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9002839869819446395028) (lf 139654083772502) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2040021) (lf 936849886690279432) (lf 2040021) (lf 2040021)) (node (lf 3309867) (lf 6493992592248802672672) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 131953475846196) (lf 10805829787) (lf 10805829787)) (node (lf 864796144030826654) (lf 1103464382010146836) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 196819964190790) (lf 7231871351402665394188) (lf 196819964190790) (lf 196819964190790)) (node (lf 3162479) (lf 999900283486847014) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 7674737340853250474026) (lf 548899)) (node (lf 10805829789) (lf 1080962874132316212) (lf 10805829789) (lf 10805829789)) (node (lf 106115557171377) (lf 1103503964563554326) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411962059) (lf 1071957875780075532) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155085) (lf 15033524320) (lf 1155085) (lf 1155085)) (node (lf 1368229) (lf 15034171488) (lf 1368229) (lf 1368229)) (node (lf 1477220814650114056) (lf 1103490773108179006) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16712130743) (lf 936849887495585812) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1117018060974129252) (lf 1204243) (lf 1204243)) (node (lf 16040452267) (lf 8855392030659290234956) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 7453178234893030866952) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 8191210135125922136086) (lf 3162383) (lf 3162383))) (node (node (lf 828750302433935496) (lf 112161729380396) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 16443113520) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 828743704692031500) (lf 140202699612367) (lf 140202699612367)) (node (lf 3342661) (lf 909828290536620064) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 918820094950866972) (lf 7674755358550294872112) (lf 7158066364012550996100)) (node (lf 1335331) (lf 15704965174) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1103503965234642976) (lf 13624713411) (lf 13624713411)) (node (lf 140203907735783) (lf 7305586274501646270484) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7527046286980976582794) (lf 1008911876090232843) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10994466657705893576714) (lf 17047519332) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 129207314768067) (lf 1103503968053215306) (lf 129207314768067) (lf 129207314768067)) (node (lf 17181868220) (lf 8781559987581718446100) (lf 17181868220) (lf 17181868220))) (node (node (lf 46731190509587) (lf 8486313007608072929308) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953460909) (lf 9150611993433217990732) (lf 12953460909) (lf 12953460909)) (node (lf 1008921229322190992) (lf 6493992579054663139336) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326231) (lf 7453205266386399789082) (lf 3326231) (lf 3326231))) (node (node (lf 15944730714125) (lf 9150503889449974857772) (lf 15944730714125) (lf 15944730714125)) (node (lf 136902151184565) (lf 93467615510536) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101321377) (lf 7453160222693544607756) (lf 15101321377) (lf 15101321377)) (node (lf 3391821) (lf 8781559994178788212768) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 1026915279751708683) (lf 999913478834339920) (lf 11074117765)) (node (lf 55528894275589) (lf 15033172040) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289283) (lf 1103478676869480486) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974385) (lf 7305631310497920057364) (lf 1974385) (lf 1974385))) (node (node (lf 1695889) (lf 1080976070084001868) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 119859653034048) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 8190984947447971807240) (lf 114912724082829) (lf 114912724082829)) (node (lf 17249067201) (lf 7305631311597431685142) (lf 17249067201) (lf 17249067201))) (node (node (lf 14295474325) (lf 1080949679992668188) (lf 14295474325) (lf 14295474325)) (node (lf 819754100241744018) (lf 9150621005030519259220) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 186922681532436) (lf 8191120055436793167880) (lf 186922681532436) (lf 186922681532436)) (node (lf 3309861) (lf 7305703371390492999706) (lf 3309861) (lf 3309861))) (node (node (lf 846763051944411276) (lf 1144039661221216300) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 35738356211759) (lf 1103469879031496716) (lf 35738356211759) (lf 35738356211759)) (node (lf 8634112179769926238370) (lf 828750301761896460) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440993) (lf 7674737337554715590692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1188959098322862084) (lf 12214951990) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125906229436549) (lf 17047322700) (lf 125906229436549) (lf 125906229436549)) (node (lf 47834058006599) (lf 1103496269726875696) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 7305658332095684329492) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 125358956437604) (lf 2214731785) (lf 2214731785)) (node (lf 846773498580074636) (lf 1117021363334217792) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6375989319) (lf 6051207670890045292552) (lf 6375989319) (lf 6375989319)) (node (lf 3350935) (lf 8191102048734865047574) (lf 3350935) (lf 3350935))) (node (node (lf 12282224791) (lf 1080983767806246940) (lf 12282224791) (lf 12282224791)) (node (lf 34638307581975) (lf 17047568602) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066907) (lf 7453340364479616499720) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244337) (lf 7674584212968361459744) (lf 3244337) (lf 3244337))) (node (node (lf 10671579287) (lf 8412580087702768582708) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588483047582) (lf 1103486372243030036) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007335) (lf 8781397853597086302220) (lf 15504007335) (lf 15504007335)) (node (lf 3309935) (lf 8191237165519779430438) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204357) (lf 100064618266635) (lf 936849889374634032) (lf 1204357)) (node (lf 15100813471) (lf 1035947773143072820) (lf 15100813471) (lf 15100813471)) (node (lf 141300197630113) (lf 1103473178908606496) (lf 141300197630113) (lf 141300197630113)) (node (lf 130857656139978) (lf 7305793435686459179020) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000834017446539126980612) (lf 1916935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368201) (lf 16644784248) (lf 1368201) (lf 1368201)) (node (lf 12175202411205714526218) (lf 1103492972534120516) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1144050661371723958) (lf 7674701299961603538964) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10134659219) (lf 131957099946096) (lf 10134659219) (lf 10134659219)) (node (lf 1450033) (lf 1117004865827684428) (lf 1450033) (lf 1450033)) (node (lf 53331750363153) (lf 6125039683181291503624) (lf 53331750363153) (lf 53331750363153)) (node (lf 3293455) (lf 8781532967083465801750) (lf 3293455) (lf 3293455))) (node (node (lf 1270031589404983306) (lf 125355869110316) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115288719541) (lf 16443621486) (lf 106115288719541) (lf 106115288719541)) (node (lf 1144037465621479582) (lf 7674512144379207122956) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3260743) (lf 7305766425083811184672) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483101701) (lf 1026906486276390940) (lf 936853188446388286) (lf 2483101701)) (node (lf 11476967587) (lf 12885606464) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1103478676735262756) (lf 14161600707) (lf 14161600707)) (node (lf 131407411994831) (lf 6051225691885624573972) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 647185) (lf 1080969472745799744) (lf 647185) (lf 647185)) (node (lf 129204361732267) (lf 16108044400) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634058123378647646346) (lf 5460866824533992112136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140204310388959) (lf 6272586621870053474326) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 46732801187861) (lf 14631010332) (lf 46732801187861) (lf 46732801187861)) (node (lf 132504104607917) (lf 1117009263874195540) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898653840) (lf 6494001586253917896712) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3391773) (lf 7231871359099246788634) (lf 3391773) (lf 3391773))) (node (node (lf 1279039888305586188) (lf 1053958872580653100) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1581241) (lf 12349145096) (lf 1581241) (lf 1581241)) (node (lf 17248821409) (lf 5903651734897633214476) (lf 17248821409) (lf 17248821409)) (node (lf 3244369) (lf 7231889378995314442276) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221798021) (lf 12080021515) (lf 8191246189211708604484) (lf 13221798021)) (node (lf 12148056227) (lf 16107044936) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289221) (lf 1103490771497566246) (lf 117111747289221) (lf 117111747289221)) (node (lf 1657386792661942320) (lf 8781370836397368541204) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1302663) (lf 1035944471588290644) (lf 1302663) (lf 1302663)) (node (lf 103915728511147) (lf 1035947773948379200) (lf 103915728511147) (lf 103915728511147)) (node (lf 936861435992506508) (lf 5903624711100845686792) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248952513) (lf 8781370837496880168982) (lf 17248952513) (lf 17248952513))) (node (node (lf 99516339626117) (lf 954848888681562140) (lf 99516339626117) (lf 99516339626117)) (node (lf 169328347742228) (lf 9150666041026793046100) (lf 169328347742228) (lf 169328347742228)) (node (lf 14295802005) (lf 7453277314084833198088) (lf 14295802005) (lf 14295802005)) (node (lf 3227943) (lf 936849887898239002) (lf 3227943) (lf 3227943))) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (node (lf 1432179319744348190) (lf 134702523580428) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 195719848296484) (lf 7453205258689818394636) (lf 195719848296484) (lf 195719848296484)) (node (lf 3375461) (lf 8781415882289246978086) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1188989885118226438) (lf 12886007872) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 56628540203047) (lf 125358553464916) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 134702926594110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2023635) (lf 6494019607249497178132) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 136354072682616) (lf 5436088337) (lf 5436088337)) (node (lf 4228259887) (lf 1117009263874179144) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 828744803935240200) (lf 14027448519) (lf 14027448519)) (node (lf 3547567) (lf 7231916392896497319958) (lf 3547567) (lf 3547567))) (node (node (lf 10805764233) (lf 139653681479708) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091763) (lf 1053967672163467360) (lf 105015777091763) (lf 105015777091763)) (node (lf 122060489244826) (lf 7453367386077380771848) (lf 122060489244826) (lf 122060489244826)) (node (lf 3424565) (lf 7010510433512864399392) (lf 3424565) (lf 3424565))) (node (node (lf 14966579351) (lf 98961818452020) (lf 14966579351) (lf 14966579351)) (node (lf 175926223028272) (lf 108861583835156) (lf 175926223028272) (lf 175926223028272)) (node (lf 15503777959) (lf 7010555458514021908492) (lf 15503777959) (lf 15503777959)) (node (lf 3441009) (lf 8191246172719034187814) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 828759099868315690) (lf 548869)) (node (lf 53330676293661) (lf 9150503893848021368884) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 1103473178237517846) (lf 106115691421873) (lf 106115691421873)) (node (lf 1974503) (lf 8191147079233580695564) (lf 1974503) (lf 1974503))) (node (node (lf 221195) (lf 1138760) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 17047388244) (lf 12282290339) (lf 12282290339)) (node (lf 126457663250566) (lf 13289062470) (lf 126457663250566) (lf 126457663250566)) (node (lf 1108019663920054450) (lf 7453277320681902964756) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940557) (lf 1080987063388209163) (lf 14026940557) (lf 14026940557)) (node (lf 7449468967) (lf 139653009899592) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 8191029983444245594120) (lf 16040714443) (lf 16040714443)) (node (lf 3293449) (lf 909828289865531414) (lf 3293449) (lf 3293449))) (node (node (lf 12416458901) (lf 8412526040109193527340) (lf 12416458901) (lf 12416458901)) (node (lf 105015642841255) (lf 139653682069604) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690001999) (lf 8191291192222633558024) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 7010528447911373914144) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 123154362793995) (lf 7453367408067613327408) (lf 1597575)) (node (lf 123705863938193) (lf 1144039661758087220) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 12349341728) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1957999) (lf 8191291194421656813580) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 16644104312) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351817) (lf 131956428636256) (lf 1351817) (lf 1351817)) (node (lf 129206509478091) (lf 1103512763743715396) (lf 129206509478091) (lf 129206509478091)) (node (lf 3080313) (lf 8781532965983954173972) (lf 3080313) (lf 3080313))) (node (node (lf 12013723795) (lf 8486276978811053899804) (lf 12013723795) (lf 12013723795)) (node (lf 11216124835161333678096) (lf 128657491853388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178595533) (lf 7231844327605877866504) (lf 132505178595533) (lf 132505178595533)) (node (lf 3277077) (lf 6051252716781923729434) (lf 3277077) (lf 3277077))) (node (node (lf 8043492070650799079562) (lf 8412580083304722071596) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 82472499068936) (lf 12953526455) (lf 12953526455)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490121) (lf 7453367399271520305184) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 1071964475802632260) (lf 2483200005)) (node (lf 15235080355) (lf 15705047104) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 1103490771363348516) (lf 1613893) (lf 1613893)) (node (lf 140203773452463) (lf 7305604288900155785236) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 647199) (lf 112159246434380) (lf 647199) (lf 647199)) (node (lf 1053937981860438154) (lf 17047683192) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 42336231399437) (lf 6124949611188743929864) (lf 42336231399437) (lf 42336231399437)) (node (lf 1153061708850118846) (lf 7453178242589612261398) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12147925139) (lf 131951865233436) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607889) (lf 1080983771564343380) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569875) (lf 7674593206973476683784) (lf 14698569875) (lf 14698569875)) (node (lf 3211553) (lf 7010528444612839030810) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186389) (lf 1116987273641639980) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953559213) (lf 1103492968507588616) (lf 12953559213) (lf 12953559213)) (node (lf 15369789635) (lf 7231817308207136849932) (lf 15369789635) (lf 15369789635)) (node (lf 3490133) (lf 882806693040783396) (lf 3490133) (lf 3490133)))) (node (node (node (lf 319495) (lf 119858847449099) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 14631403596) (lf 11611185285) (lf 11611185285)) (node (lf 1026932878448541828) (lf 12349423658) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194289) (lf 7305649324896429572116) (lf 16175194289) (lf 16175194289))) (node (node (lf 1695919) (lf 123154362794070) (lf 1695919) (lf 1695919)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 7305577260705321746440) (lf 5436465227) (lf 5436465227)) (node (lf 3195139) (lf 7305649325995941199894) (lf 3195139) (lf 3195139))) (node (node (lf 1237015) (lf 1026906483659030556) (lf 1237015) (lf 1237015)) (node (lf 103915996881045) (lf 1080989262411497558) (lf 103915996881045) (lf 103915996881045)) (node (lf 188022327394326) (lf 882806691161735176) (lf 188022327394326) (lf 188022327394326)) (node (lf 3195179) (lf 7674737332057157451802) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 123157382692916) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117023) (lf 1103496267310956556) (lf 140200686117023) (lf 140200686117023)) (node (lf 1099004218327990436) (lf 7674584201973245181964) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539301) (lf 891813892429758502) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3473785) (lf 936849888971980842) (lf 548875)) (node (lf 10625756967207516225564) (lf 8486457135990288580660) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115691323553) (lf 107762206408726) (lf 106115691323553) (lf 106115691323553)) (node (lf 2040037) (lf 909828289194442764) (lf 2040037) (lf 2040037))) (node (node (lf 1269899) (lf 1785867) (lf 1269899) (lf 1269899)) (node (lf 15503646887) (lf 16107044950) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453641) (lf 134705074077790) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007221) (lf 882806691967041556) (lf 2007221) (lf 2007221))) (node (node (lf 14027071633) (lf 1080989263955099748) (lf 14027071633) (lf 14027071633)) (node (lf 16040468655) (lf 981901280690208844) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 6272586614173472079880) (lf 1712209) (lf 1712209)) (node (lf 3244301) (lf 7305766419586253045782) (lf 3244301) (lf 3244301))) (node (node (lf 1319049) (lf 1144013272941756460) (lf 1319049) (lf 1319049)) (node (lf 135802505322663) (lf 139654084771952) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025195679) (lf 6051198665889813790732) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506497) (lf 855785095008075808) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 810733703893778460) (lf 7453376415266868084784) (lf 1335443)) (node (lf 15101075617) (lf 1144046258827952180) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 108862389141536) (lf 5033730115) (lf 5033730115)) (node (lf 140203907735787) (lf 6124994653782087483412) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6346382602072256233604) (lf 2080779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 15705342052) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416439491) (lf 1103503967784779846) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105589) (lf 8781541973183208931348) (lf 2105589) (lf 2105589))) (node (node (lf 7748434236364146507923) (lf 98966515908636) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 9150593979034708475980) (lf 12953460911) (lf 12953460911)) (node (lf 132505178579089) (lf 8191075019440519381000) (lf 132505178579089) (lf 132505178579089)) (node (lf 3227927) (lf 7010483408616565243930) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 7822338316140471222316) (lf 1286173) (lf 1286173)) (node (lf 16711622839) (lf 90169080578056) (lf 16711622839) (lf 16711622839)) (node (lf 193520556703776) (lf 7010438364923710062604) (lf 193520556703776) (lf 193520556703776)) (node (lf 3260747) (lf 7674737335355692335136) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000343173) (lf 1008900883591462956) (lf 1071965575314260038) (lf 10000343173)) (node (lf 1351717) (lf 14227767368) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 114360215797796) (lf 46734143692805) (lf 46734143692805)) (node (lf 9372026984762365821102) (lf 6493974571253223391252) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 1053958873922830400) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495237412451287052) (lf 7231754255613330292744) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 17249067257) (lf 6493974572352735019030) (lf 17249067257) (lf 17249067257))) (node (node (lf 117110136283283) (lf 9150449837458353291292) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170899) (lf 9150611997831264501844) (lf 12148170899) (lf 12148170899)) (node (lf 22817710100) (lf 828755799051681800) (lf 22817710100) (lf 22817710100)) (node (lf 3178789) (lf 8781415875692177211418) (lf 3178789) (lf 3178789))) (node (node (lf 720662262378037388) (lf 139652607868972) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12684992669) (lf 1103503963624030216) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 6051252709085342334988) (lf 15504007331) (lf 15504007331)) (node (lf 3342687) (lf 1071957877390688292) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 1080962875676033076) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 15705145420) (lf 15369281669) (lf 15369281669)) (node (lf 1630279) (lf 1103489672657010736) (lf 1630279) (lf 1630279)) (node (lf 16174948529) (lf 6494001592850987663380) (lf 16174948529) (lf 16174948529))) (node (node (lf 2214731789) (lf 136347495612427) (lf 2214731789) (lf 2214731789)) (node (lf 792728653582860428) (lf 1053968769527627840) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 8781316786604770230280) (lf 5302214727) (lf 5302214727)) (node (lf 3285391) (lf 7231871356900223533078) (lf 3285391) (lf 3285391))) (node (node (lf 10256777031044682629126) (lf 1026940572277702684) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9002857884217955877012) (lf 128658163056740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2040033) (lf 999900281473581064) (lf 2040033) (lf 2040033)) (node (lf 3391789) (lf 828752502127362080) (lf 3391789) (lf 3391789))) (node (node (lf 10805829783) (lf 136351522422836) (lf 10805829783) (lf 10805829783)) (node (lf 1144019871287656622) (lf 1103473178103300116) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 196819964190758) (lf 7305658327697637818380) (lf 196819964190758) (lf 196819964190758)) (node (lf 3211631) (lf 1071957877524906022) (lf 3211631) (lf 3211631))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 882806693846089776) (lf 77978150488493595035746308)) (node (lf 106113677910173) (lf 1116991671688151092) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171361) (lf 12349292570) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411962027) (lf 7305766414088694906892) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 42334217805837) (lf 15301640199) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879637129) (lf 15302606948) (lf 11879637129) (lf 11879637129)) (node (lf 1477224663142154248) (lf 1103496270666399806) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 17114783975) (lf 999900282278887444) (lf 17114783975) (lf 17114783975))) (node (node (lf 1543675923) (lf 139653278367755) (lf 1543675923) (lf 1543675923)) (node (lf 12819226791) (lf 9150539935839179931724) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418185) (lf 7674539163777948139528) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 7305793441184017317910) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 116559775957036) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925142) (lf 2007224) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612319) (lf 7231790286609372577804) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162439) (lf 936849888300892192) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1089541) (lf 954848891969896476) (lf 882809992917844030) (lf 1089541)) (node (lf 2617548835) (lf 12885491776) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 1103512761327796256) (lf 14161584323) (lf 14161584323)) (node (lf 140203907735759) (lf 7453160227091591118868) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7527046286980775231620) (lf 1026926277485690944) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1342096881098178570) (lf 131956831289446) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 8043708269824413548682) (lf 1103512764146368586) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141304358953199) (lf 8191291198819703324692) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 46732801122323) (lf 10469572636) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686289) (lf 139653681872972) (lf 11879686289) (lf 11879686289)) (node (lf 1080978823360118928) (lf 828752500516749320) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3162395) (lf 7674566195271317061658) (lf 3162395) (lf 3162395))) (node (node (lf 18143888187405) (lf 1144026467081486380) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515701) (lf 1103478674856214536) (lf 1515701) (lf 1515701)) (node (lf 123710025113761) (lf 7674521151578461880332) (lf 123710025113761) (lf 123710025113761)) (node (lf 3490125) (lf 8781587015776552484896) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13221601413) (lf 1026915282369413164) (lf 1071971072872398928) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 15301640264) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311491) (lf 12349390886) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856716849) (lf 7453205263087864905748) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302667) (lf 1117004866834595916) (lf 1302667) (lf 1302667)) (node (lf 1351106279510458404) (lf 128655746056256) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713566560397) (lf 8781280757807751200776) (lf 112713566560397) (lf 112713566560397)) (node (lf 17249018081) (lf 7453205264187376533526) (lf 17249018081) (lf 17249018081))) (node (node (lf 12147925125) (lf 1116978477548503068) (lf 12147925125) (lf 12147925125)) (node (lf 1482805) (lf 1144040763417215060) (lf 1482805) (lf 1482805)) (node (lf 14295916741) (lf 828759097586614280) (lf 14295916741) (lf 14295916741)) (node (lf 3326245) (lf 882806692369694746) (lf 3326245) (lf 3326245))) (node (node (lf 846764701413179532) (lf 1117021361992040492) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356211743) (lf 1103472078054785036) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876069) (lf 7010483400919983849484) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 8191246171619522560036) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740205138888510980100) (lf 100064618528822) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 14227783764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 114361021104176) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007251) (lf 7453232284685629177876) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 126458468032614) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 139653681774656) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 6124994647185017716744) (lf 7449731143) (lf 7449731143)) (node (lf 3449251) (lf 6494019608349008805910) (lf 3449251) (lf 3449251))) (node (node (lf 819742003734659206) (lf 8486529180390187106332) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 170428463505446) (lf 139654084640880) (lf 170428463505446) (lf 170428463505446)) (node (lf 122610245001371) (lf 7674701293364533772296) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260721) (lf 6272640670563140157472) (lf 3260721) (lf 3260721))) (node (node (lf 12819095707) (lf 9150449850652492824628) (lf 12819095707) (lf 12819095707)) (node (lf 1144019320927797406) (lf 1103489670777962516) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 16577847527) (lf 828755799320117260) (lf 16577847527) (lf 16577847527)) (node (lf 3342703) (lf 8781532975879558823974) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335429) (lf 105562176487435) (lf 999900284157935664) (lf 1335429)) (node (lf 10805813393) (lf 1080983769416859700) (lf 10805813393) (lf 10805813393)) (node (lf 7121298999747529801888) (lf 91270202834976) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 130857656139946) (lf 8781532961585907662860) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 95117487743109) (lf 1916939) (lf 95117487743109) (lf 95117487743109)) (node (lf 12416589989) (lf 2080986) (lf 12416589989) (lf 12416589989)) (node (lf 1486230763086635018) (lf 1103496271069052996) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 2039929) (lf 7305793440084505690132) (lf 2039929) (lf 2039929))) (node (node (lf 10403094675) (lf 17047568395) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 139651667640396) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843385361) (lf 6272613635771236352008) (lf 62127843385361) (lf 62127843385361)) (node (lf 3326223) (lf 7453376400973216923670) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 15704883244) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416639157) (lf 1103458883646619656) (lf 12416639157) (lf 12416639157)) (node (lf 9371954918371161129118) (lf 8191020978444014092300) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3293511) (lf 7453340377673756033056) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 128653330538524) (lf 891820490707484740) (lf 4630585349)) (node (lf 12013838499) (lf 14631305280) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 134702523777060) (lf 15235342531) (lf 15235342531)) (node (lf 131407411994799) (lf 6125012668180596998164) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 253963) (lf 112159246352456) (lf 253963) (lf 253963)) (node (lf 129204227498147) (lf 16644915320) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478159274122) (lf 5534653800828964536328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140204310388927) (lf 828747003898052630) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10182836931262867980292) (lf 123155772080156) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 132503030833297) (lf 139652204511316) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 828753600028393480) (lf 14698586323) (lf 14698586323)) (node (lf 3440925) (lf 7305658335394219212826) (lf 3440925) (lf 3440925))) (node (node (lf 88521223397525) (lf 8855392013067104190508) (lf 88521223397525) (lf 88521223397525)) (node (lf 16711688377) (lf 1103486371437723656) (lf 16711688377) (lf 16711688377)) (node (lf 141302345375905) (lf 6051225687487578062860) (lf 141302345375905) (lf 141302345375905)) (node (lf 3342673) (lf 828759099465662500) (lf 3342673) (lf 3342673)))) (node (node (node (lf 7231862348606289805445) (lf 12080734260) (lf 8781650085962545086532) (lf 7231862348606289805445)) (node (lf 15369281699) (lf 16643981384) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311429) (lf 1103503965637296166) (lf 125907840311429) (lf 125907840311429)) (node (lf 1657386792661942320) (lf 6125057704176870785044) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433735) (lf 1080980467862077524) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 128657491755072) (lf 97318390292621) (lf 97318390292621)) (node (lf 114362968260748) (lf 6124985639985762959368) (lf 114362968260748) (lf 114362968260748)) (node (lf 17248821441) (lf 6125057705276382412822) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108525670533) (lf 8486457122796149047324) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973740181) (lf 1144046260975435860) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 7674638242969750470664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260711) (lf 999900282681540634) (lf 3260711) (lf 3260711))) (node (node (lf 4228128799) (lf 12080185396) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 12349177868) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848296484) (lf 7674566187574735667212) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391845) (lf 7231916401692590342182) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122437) (lf 12885426187) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 126458065109076) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007486173379) (lf 12752191550) (lf 127007486173379) (lf 127007486173379)) (node (lf 2023603) (lf 7231889370199221420052) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 1026943869403299936) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 139652204494920) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 7231799291609604079624) (lf 14966989007) (lf 14966989007)) (node (lf 3178761) (lf 7305703369191469744150) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 9150666010240467468316) (lf 1319063) (lf 1319063)) (node (lf 105015777091751) (lf 8855464099248444571744) (lf 105015777091751) (lf 105015777091751)) (node (lf 122060489179290) (lf 8191237149027105013768) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522869) (lf 7231871362397781671968) (lf 3522869) (lf 3522869))) (node (node (lf 14966841503) (lf 1116991671688036404) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028256) (lf 1103496267847827476) (lf 175926223028256) (lf 175926223028256)) (node (lf 9076870067985174806694) (lf 7231916387398939181068) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457393) (lf 8781541983078813581350) (lf 3457393) (lf 3457393)))))))
set_option maxRecDepth 524288 in
private def p34968 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c8a350f98236019487c419983b60662860c091218142ee04890baa17b024485e50b1812242c2848c10f212112de04984b6816f023405b40b3811a02ca1b6c68f06d90dbe347836e8973024c25c44bd812612f2149c06f05250b2e04882ca8587024416142c581220b12163c091058d41d6048907485930244164417780da05da058c08d016102be04680ae816b023405a45e78d16179a2afc68d0abd0dae347836a86e31a3c1b843698d1e0da20d3c08f034d069604781a48357023c0d5448580e21212243c071090d428621d90a0a0cf01bc833516f8da61ad2896d12d00e906660438119036206628b6c5d100691e0e07b8782a2d70f1c17647658eca0ae284cc6df21491c562db90988197032c27585a70e2a20543a287b904220c7c291473b810e1cea8b4c5bb0a75122603884888e77067439d82b8a2cf16d40f985a0a1b71ac436447858c5e1dae36886ca8e771dac39d44278f9a1e1220fc4270d62107a3d9c7870f651cde40a87368ec30bec07890db05a21d828b2c50109bd458e04280f105aa010c04c5161822e05b28afc03108d5457604781f922a9456e018801d08d107be0f780e8a2b305cc0975077812241da140c0670501032e07f84eb01951c6e38d80caa2af044427e80e8a2ab04448a9c4ff01d14546493809ca29f0cbc074514d866203a2393c7f30e4d452e37786fea2930eac1ca44a188621282881d1030195451e18090da8f57205c3d5514581220c2c07444bb812612ea8a1c33f01d14416065910502dd12fe04984bea1d70dd487551418072027289fc7030ed11c7e38f80ca80f3032c38a88150dfe01e289ec06302dd1ef638187bca2771c5406550dfa1be0a023b0c0990e231c443b0513980c644e203ec06300f944e601e8074a26f03d417d90eaa26b018c87e510f87f60c9a875c063221e1f343b0827f00220014875510f80c61c1c399910ea207440c14146e9802e032c37486e6a26707ec1ca479781221e5a898c0e70a751e863c387a0924f249c06547178e2e032a897d129080544b688f820aa2571c0c387476d861a0fca159c08905651dae3f9876a8eb71db4388c7cd0e210b9e046810505ce1d6a894c80b0f151b9637287be8df71bec3e350ab8a7a16aa405c80d10151c7638e80ca8f8320643e047658eca42ac19151278a5619c2892c1f707ed1c8e39188170e01448e28080e88deb040437a512183fe03a23aec8050eb9447e3a48703900a1c0a3c1c0670f05447607283f6a22b0d6486bd0d70d451e0e01d80748e1b205c38647678f060c923adc055015d0ad604480670476445415a875b102e1d9a881d1030eb9446e1148428a233019c88a493583b606cc065809b124f1c5440a870a8eb303c416a83248deb023402680ae8de3249c49a825312ed1b9606586f50e3d001e3ac87610dca1bc437f879f000d1c6638c80ca800f001c03c479b900a1e6a88bc7610f9a1e7a88ac23b0501444e218856108f9444608d9100a21f01d4001816ca21b0264191910b8e1a205c3b95109812613ec0745107a20a032a880d10101951cbe402872ea20b1cbc881c8050e31440638d90a302d91de63788778800f001c23d472b902a1caa87fc065007a03d487ec0750df3032c37c86fea1f71fcc39d50e7a1ce1d6287cc1e302d943de40a87588e73205c39c4797847a0b2a377c8150f2d1ba640b87168013066c39c873b0dd21bbc38b87af0196002424e50f5881e0fca879c73b0fe61eba878c745041943b607d90eca1df1d6440a8744a1db082c06586f90e8906a604781a88e631cc43f9875ea1d705b403a90e98e56439e40a86fea1cb205c39150dd8122437284fc093213d438e3788760a1c303f410550df8ec2032c378871ca1bb0c4c16350db847609fa3ffc3230f07032c3b886f9902a1c521f8c6f90ffd06b604781ac87df0fc407183ee8dfb03941f942478dfa1e0a122c245048e1a1a112c3c904491bee37d8810a1b3028c27150d790121dee40c877aa1a31a3c86846f790161bdc3c583fca1ab0c741fe50d388f2158a868c34b06d5433e0ff83f3219b039c2d050cb847e00d23e1c7d50f86153a3c0c81b0f01432610383fea18f14bc338473f8e7e1f0e40687c2a18b1a4436347cb90361f2a3bec80d0ef90cce1a3833301d1430e01780310ba9430612583150589089611280a303a542fe33a9078a17b0c4c16150bb86220b1285cc45b09b542de25684daa16b1a842d4853d901620343ea45338a66035429e50b3803a00c423250b1847a0b8416150af8d1e0ec41e28368a15b0c943ac90ab902a1dc2854c0d101aa166a853c6d5214b0f1c35a448180e21202851c7f30e61090606d80e1006908fe11f82410d0d428603885030901427e28284bea13b1434074509b8246152284cc4ff212f07cc2cd509589ce148a849c0cf01ba08ca848c5b7211f13fc29d508d81c608ca845c419211304341a450878d221a5c3095085861e19422dfc5bf0d69420e36f86b48b3b024c21a9082890701c421984828b3316740728598a107134c27d84b6a10309d41318034a0ff19dc83ec3cf0d6941ee33b907987921ad283bc315058d41d612182c2a0e71a8c2ed907190121f7e40c87dea0df19dc35a506d8d0a19f41d5828f073141ae2a08543006941a618f8660a0cf090c1888292a0cb145483142d7863e0b5a831c4790925) (ReplayFast.packedGroup 6 0x330a951c15706e14a8608282df01654a7e0fb81a4a53b043494dc1f101d14a66086929783e603a294ac50b090d4a4e11e82c2a5233e4c80c9039101707c4186840f07d91e2e405878aa0e3177c466d0710d45230602e9190917f230445f844d11992306228844911814a3e26284c31b2d4a3632d928b87e2203a944c7b3002d39ee17d82ff1cf54a1e01c9285898a026a8eac2d123a94a0e0f1811b03354a0618683eca4ff44ec38751a1a25602622dbc0ed0072466c2db8535035e468293ec091062603a293dc12b035949e63738700a20b0194882527780ba00d293ac6d30d8949ce2e692718d361a1a937c42f085a40ba936d10b064907d632b8326824b07d4092817688db140c236510783ba441c0b8526b86960f341b5526983ee0c4c1f65267815a075a932c5370b81498e18683f6a4c31434842525f840616aa92ec7df0bb5496e19a8428a4b30eec92bc15306d549561328368a4a7056c1d9836aa4a31b6435a524f823e0692926c50d0ca1492e083853888db10ec244446388c600842365249820e02ca923c05709ae10d423252458efe0d62921c447099d49063ef85d8a47f1144267523d8f82153291dc53f0abd48e6138836ea46f199430e523587660dc2919c45b0abd48c6136836ca45f1b6c35a522d878a1ad2915c34b06d948a622d85e6a44f48742a752258b8a1872911c22908454886256857aa43f1f4c2d4453d8a7a1a8290ec7c710221a8290dc6dd068610a290cc31307e5485e40486a0a42b1a2c35a52138dba1ad2908c4470bb1483e0af855ea41b17242e38034a417153c2a68131088e075c27182032413143c2d752078a7e15ea902c67d0af5450e1969142a40718e431b80e923fa480629885c0a3ff18e407451298d4244a41ff51fd844e086407451fb8a1e080c2e051f982c20dba16cc31f05b106ee09e81baa3ef09b41b451f58116021426651f3866a1082266c519099947c6043808523df081c0dc480b90161a828f6c4ff0a6203a28f5c5070c9944961899124a3d3019c3cf879b21c6479e38c800d801a0a028f2c08b09e61f628f1c08d020603a2112c225079203a404681d2a3c3015c05851df897612fc21a84e2a337043c8cd51dd88f6452c03b51db836e02621ecc2fd07f60f628ecc5cb0c39475e17e83fb0e3a109c1ec51d581e2131c0228934a3a7474c69580ed1bb9474e07a80ef19a1474602680b0a39f0c3c33491cd8a0219328e5c1f5024a06928e4c6670691471e09581a4a38b0fec0ef912ca387079c1ba816ca383179423341bf823e07b40df81a4a37f03cc02284c9013946f60d281a9025a15ea8b6c5d322d946ee27f85a08ed31b0c1f942b984760c0415c87690eba0dd48a3473b82361cea8dcc6990d8946de21f843d0d0d46d61e68368a3670aa470751b1a22611928d7c41d08321ad28d6c2ab1ad546ae31b86c4a1cf08dc89c90e704fd46a61a58368a34f01b40fd80e8882b105435a51a58c821b12878c72b21e1468e317862083df01b40f751a18982026a8cfc0ed007201d28cec0e70a69466e2db8232a33307fc1f65155861a07fc8aa510383fe4272159c2390566440c12b51978ca2193c8cac5cb0c45464e31880e8823b04740bb4747841a026c3868746a323444c234518b8a1a462a84ec31b2139463e28484868f7b171431147258e4a1c3a290c07d0f7a148288fd11f0419463621985090901462e361917ea30b13f48c2518986e60fb28c3c4fd090104fe3908745027e082c1ac877b0f120ff21cdc66b02060e6a335c66b0d69103620686b4a30b10cc24051838066119a8c0c7d921e145fe18d8650a2fb06bc0b2517b83fe166a8b8d17107d91bb60a087270dd945e616680b2a27f44fc1595177847e09da8bac50b090545ce2de86b4a2e30c6c3625161839602ba8abc6c306360fd28a8c31b07d945062f28468a27b001489dc70300e944de21984688ecb022416782390ec9445e8748074a22710e421b8686a21f0b34057510d80ea43a487c51038ea61da286fc0f100860b5486f45bf821e14d21cdc5bf0a750e4e1c9867f073543fe141911708f5032e07f80ca8013022c004476585f21d9286fc08522191d860428760926b02148a8481b80ce437a40cc0672205205e0778934800f01a4003481583ba43fa406c2fd221d128604584a0900b13c4889480183ba45823fbc07122ad1fd60ee913c8fe7077489b47ed810a450215ac301056901d6031807480f7018c03d407780c601da13fc06704fd0276042809c856f022415b419b810e066a0cec087033911ee034847a8133021404c447d80d211f2141c067050505be032816e82e301940b8416d80ca05b224ec08b0939127e045849e8137021404d47eb8a32132a15cc08905711f8640687e08f6b20643da476f90321dba39ec8190e791bae40286ea8ea720143a94725900a1c923ecc81522751b8e40a86e28f5320543f64793902a1ea23c8c7930f211dfe3c9877e8e871e4c3a147d78fb21f5a3e3c7d90f8d1ede3ec87b68f4f1f643d347418fb21d023f4c8010fd51e9640087a48fc720043f147cf90361fa23c3c7870fed1f363c387ce8f7f1e1c3df47958f0e1e523aac7cd0fe91d463e687548e971fcc3a546e7902e1b9a379c8170ea1005e37980168ddb1bb400b46eb8dd6005a373c6e7002d1b8e3718016a25b03d4031912ca28f)) (q (ReplayFast.packedGroup 6 0x7740c88d1c9aab42ac3534d198a361474288848f091620b435886d10cc619b415a934701c2037403585a11afe15f42ab8570856b038406e806f00da01ac030859f1ade35246bf8d071b12358418385eb056a346404381e325b90ad6035806f01c203742cf8d491b1217ac183806d1a0e018401181a7031a06440eb8ced1a5e4ce408b81dd1b06022c15a91011aaa0dcc8929350905b122c247934701c20374035882d1ace35fc2b8859b0a7e06342af53678862127268fc5eb0c552ed606e802303592456397817090fb0374011858109be214e0e481a4905b009c00c882d0c1a11a2422c2a90ce120b6493848b091e1a3428885150a3a146c9a380df00d6009435a882d079e0f3416182a9054a183442288710d4e20243ef885310fa2ee2429c5d910a521f61678bb490e3216c4388253122921160358bae90771dec1ac482da68e1574416868d0d6a21f442288350d4e116c4049241107521f606e80cf0466155c2ae806f00da01ac030802300324d9c16681a510fa20bc05882e905ca135c2c093691a3a33cc68f8d0b1a42022418081e30ecd4da607080dd00d606c42cd8d1890fb01ac66e820710f94d9e06e80cf00d6008c00c80af034a497a9b2c37522014d8e0358ba2905b1a3435a80dd019e01ac0118019245a105c1e383c9015e0694416925f905e337465e81b319b520be4178cc3036a342a417c1b703623302416c845105e20b441a86a708b6202441d87df04a6177a493c48b091e1a3428885150a3a0374067806f00da01ac0308023003234fc67e8d670aba338c9af936324be1b749ab86b5078e0f2405781a5199a344402081b50136078c493525f891e122c0358d670aba146c9a389210d4e20443eb806d00d6497c0ca536380d601b467e8ce3022e35bc0378d3f0a22145428e851b268e01849b18921117a1a9c0ca881304061e441ff81e706ea0c14880536380d601b467e8ce3022e1a342a580e101ba16840ca86d1212606bc9b08ccd00821c9604d872502814d860e586b4a6bf01ac042808b1042333426b8d6aa6bb2094882535b80d601b467e81e303ba344469181c321254d5e18382fb1ae2199c6ab5347a6921ab4441856d00e201ac013801926ae35a49a39354a6af01ac0138019091e122c9ab51dda6aa35a245ec8b30a3622f2002c015000a47729acc44d0aa24b2696487c4a6af4d1c6b34e9f80e24d5c24784911d3d4d5e038806b19ce122c6725355891e124481f427da2721bfc13e87d8a6a719ac29d535180da01ac68383751af14d3e82685eb20b14d263569348a4cf0f3c933534d8ef60d6a391c1410e4601d29a5c3cd0d694d2630880e1019e14ec64653478c1e11a290fd30d243d1f4686985a90f961f429a2c0e1019e4bda1ecc1df07b14d0e8748170a6830bec40d4007800e0a0299fc12b0242074299ec237060e0a0299dc50b09113e067c0848f1f0546ae36891aaa673135c99bc435096d4cd6086840f0b6a08ca999c6990d8d4cc617f80f10e3115d62ba81ac8f63127431487550f614cbe2218686a65b033c066843500b600d23b1c12902ed0c862f582b5811608ec40d8281056a1d8c19087870c514cae23080590bcd4ca60e3924ea64f08c429685c0a64b0f3c991c1d303ae047c0d653218a0e185422184b8a63f47f42e0531da482202298dc63526331a5c36253178aa24c563e4877f06b94c4e1d0926aa59b1a641f192cca623112c2ec530f83e249f2986c44d24814c2e25684e0a613176426587b78f6e1f92983c5c5057a187a982c4a709bd4c0e1a7814f06dd154e1e780ad05e106f60de873f0aa5457e00e915ea603015c05b5195812602448ca52bba08e35c4246904e8fc31f843fe5245a58a0ae2458c5db114b49143f3477d8efa0d62424c849057121d6046809104e20bca424c08d01220cd413282ee8e7709941b842b9909222ac1de8875257a0ae41e986a30122023c403878118ce302c60b8377060208ec0f1873a857322c41de92bb257a0364048802b114a0a4c6338c5718160ae463f48a58d2e1b1c31d88a090930ef42b786111092229444a80db019a221c29d851b011a0244708900f05a20b4c80e82a31f954bfe1e986c6a5fb0b546fb52fb8a2e196297cc093011e15fa97bc6650a754bae049808d005a006c97580db019a024c046860b25814bd61178428a5e7024c04887bd011a00b400d92eaa5e311442ec52ef88a21532976c59b0d95390e7288e4303663652975c46909c14ba609e90d7a1ae0d6a973c8130d414b963f185daa5c709a417752e1878e0234048833d05e14b561e4808d011e4b5296fd2cf11214b7631587550e39363e72581b31b1d4b6e12990729f830b4c1678dfc9bcb37941688fc0a5b3024c046852b09bd4b5e049808f0b1a15fa96ac22903a54b3e049808f259d4b4e1ad92d18efe1f22967c53f0b014b3636a86c88be717cc34352c387964b0a965c3f10cb14b161e3808d01224b12964c7e30bb14b1e049809123454b1619a82f0a5870994179437986f21a841238812a45b1a3c91652c18a76137a95fc08d011e088c0e952bd8052035c0bb52bb8daa22c292dc3c724b54ae63178670a56f015c05952b58492092c34352b3a4920f3c05852b18b6a1682957c067046e1b8a956c4f3086217ac23e52ab82364412954c08b09e21f62953c30503d61c62952c0f101f6) (ReplayFast.packedGroup 6 0x17842ec88fe801b038406e80cf00e201bc036806b00c2169414f800d268e216c6758ce719c63364676853b0a6a13040c88cdd03ba15c42cd853f0abe134c26c8ce9197a022c2778431093a03bc33793450f66338473d871e979b01b40358cd903ba0384067853b00de337c0388ce700c219bc9a28ce119de39ec07d84f70bd62f3423e800f002644125e6c79d0f36428c38c800b02dd216e2d2800d00e201ac42d818d1ad1216e9a3829f001a0384067806f00d606346b68d3f0a764d1442d8d70978b093c037806b055d249e347934a90b717ac303885a92330aa46af477380d62f32006c00d031a1dca438c30521d5216e85a89188ee71dcc0388bfc8eeb13546cc4773801a0a7c24687110c563a8c41687730eea21661528e688eeb1e1c0378e79007a3adc9a382fb0fe21dd485a83b110e11dd61fc80f7059a0c8c89d87748fe301bc73c82fb01ee08dc0368e3901ba064472c81dd0fe644e487583730dfe3a7487b9157050217ac75c477380de39e49a385d708b61794734803d046e1dcc16682570de61c041548e8901ee01d23b9c0cf003202cc6ce877305aa1e1e1548e888ee742d442d4711804e0064346868b08d22fda315c0e1019e14d429d93450f0e01bc7398ea70bd60c1c27b84c10caa1c443158ea08e2301bc739866f1d0603dc75383070982195406f802509aa19ac6cb80850ee60b0c73f82d122321c443f64787898219bc32a84d309b219ac3f881910f0d1dce06e80cf00c2008c16683cf078e069411987731c9e364c7458e4100720c1c40b477380da018407b82fb0ece0c943b9870d0fda36340ee8d8a8fe30374067806f00da01840118e6f1c5e39dc6c880f71cf613bc01c87f1059a0f3c1e38935034a08cc0f181dd1e511fc603780df004a0b0c3108e6d05a221623c3c06d00c21e1c71d8e8b1cba3ad46d080f705f6077404584ef0f6300e487e478780da01ac03084f70f0e474c72b8e371d0e366c0ee8085007201d43819330801b0a7c07080cf00e201bc0068e951d2239c429d8535091a19542608e8f09a64d147498e990f0f13bc21883070bd61ec2006c189001918ae21887b0801b4d1c2b8855d00d601c414f88d7268a4aec07080cf0a7619bc32a853500de01b40308921207e3f947818f9109ee17ac18380f503ba18ac3f887870eba003438f4921898201c4037806d00c2123401f8fe71e0a3e4c80c830701ea077403a86ff0e021c1c8f2870d0ef2412419384d5040e026c70648d7a096234e246904290df009c00c9140907f0734057472781ba4ca214fd34700e201ac0b4829f1ad24d543938e910aba15c2393c29f00e205a40358d6926aa41340368f0500de3f9c28885150a3a146c9a380dd026200ec08b87270dfe1c04383872b0e1a43943bc91c3207220fc706886f032a4cd40d788bd828221f62a5857090df01b40388f0500d604c40378fe7019e018400c901905f60c9416680b3015e135c824808b0fb2078c0ca81c11eb120fe03580711ad200ec06e802501361fb40d781b7059a3e4c85e933520160b4480c472780d601c46b4803b00e90a7e0b485110a2a147407080dd00e201b4437818d053e38d4791803b0b3620fc00981191d8a15dc45e8f1e853f4d1c28e851502d221bc0c685710322144407080dd00e20a7c74f8ead1caa155c2cd872710fa004c001811b1c8e15dc75488bd893a44ec3d6487d80e2395443e9139054a399a43ec1dd00de01c473a80dd00c21bfc382872b0e6e1d2c8e1816d0336082c74d83731c8e0fe48ab85771d5e3aa418391e4908700e493f809a8e4f03740388023035e1c9c6cc81b3034a391a393c0dd019e008c00c80b109ae06942c0429fa68e147428a816910de15c42a581910922037406780710046006401d8117107e3ec482e85570e4a388c14f81af036202c47b484d70af6069a14fc06f00e23ff401d81410e4e1c1489c87831fae0a7c8194725836e1c9241fc86f268e146c28e851502d206342b8868d0a96064428780e101ba166c2d0853f0abe21f446988d7107e1ad404a84d70da21b542c08921108622f40cb86a7040e202439e81b891af00ec0d7872291a7009c00c88d308ce1b4490a487d90fa235c46388eb8d4e201c3e5856290fb14fc2af88eb107e135c43e483f80e2137c2bb84ad107e243e4878f33036a376a487c1b703623722475c87d0aee135c0e746fb8d4e1bec2a648df895a187243dc375060a441a437c169105701ac0388bc4856b02b427141698a364d1c24582b512421a9c40487c102d2153446f4169924e145428d82b511a6152c9a389210916123c036806b031a0644475882b08b60ef415483ab117a21ec0b48cfb06f20fec6794169856a146c9a383ab10f60ef445e847112421a9c409879110121dec247806f00d605a468e837507fd20ae07080dd00d635fc376c55f0a7e166a0b4c51b1056018448783bd076e0eac45e886f10f6081c0b4835b06b2011c12886ec9a3308dc9a0482da68e15c215ac48b091e144428a851d0a364d1c07080dd00da01ac030882d0d621b7436886630cda0ad468c90ab0b4235bc6bf8d071ac215c42ab818d032215ec6768d2f022e077496e93511b120bfc880535181be03741b983f526a14b7603580851042135c66a50ab80de01b403580611a7e352467b8d4b1a7a15dc17f8d45011610c424e87b30e3e))) (q (q (ReplayFast.packedGroup 6 0x18ae4218e8888ef13040368e3909b216ec6c58e2b03c211dc1548e3088ef01b40358cd901da00e40378e2f00c211dc1528e2c8837147c03580cb0e4e046c223800d00da106c2b08cd90c5638e220dc51f001a032c393811b088e1b943158c00882b106c20a484381da00e40378e7900c211dc42c46e580d613d40368ceb19b223f426984d903d233a465e80e1019e14ec035806f19be01849a2866f19de3384956879b2661147e00680cb09ea1c9c036806b091e33642b0884300d623f46c4806d19b207a426080610a3e1b9407f8cec8dcb1b94291451f8a3e23da47ec085011632f426b8ce891ef01ac6c4806d19b207a403088e58b121c7a421c5a703223372065c727001a01c442188e51d56032c2d381911ca9032e038806b19ce2f14356806d1c6a07a427580f900de39d403080270032032c47b87190e3e1c0c3ae87bf11fa119c26085230caa184c2f482a5050208dc73348fd8bca23f2065c07100d6339c5e284eb00da38d401380190322395406584671b42179441388151ccd032e038806d1c6a01ac6738bc503d203e42c280610982032c6cc84d71d5215ec954853f0dfe21bc47ed1391ccd032e038806d1c6a01ac6738bc503d213ac07c8061010a00e449a80cb11f9365611b827e978b01bc0388e7505f623f61548e8491ef038403880850116366499c8ea891cb063439348438e4e0034421818d00e216ec01380191caa365c035807119ce01b471a80f503d216942c280dd0982134c26c8d99007239a472391bd035e1d1a421c00d0b0a1c9c07080cf0a6a134c3e685570af615b428784471c4623f23e6c3c30ae11c9e08d80e1019e01c401380190f9a39742328469098213644728e911c1a38dc03580711ad203b42dd85b91f261ad439388431eb123963e680270032397423284d300d6046c006858500da23dc6718cfd0ac22f142dc86b50e4e15fc4724bc580d60384067853b10de19bc5e28d3691ef36543e680270032397423284d308d2046c00685851cd616e471986b508f21c9c2bf860511ed39ae07080cf1c6d38ce223856f11b215444764d958f9a009c00c8e5d08ca1364260806b001a0384067806f00da01847198e711b2a07a401c80ed10de399423b8e810cde14ec2dd81949cbb1f34035800d01c2033c038806f00da15746718e911c6639c472e8e510b7614ec3378e5b1d013976036806b040606523e6c07100d61f342ae8ce31d22123c74a47cd80d60034037806d00c2397427a87cd1d2a35b47848feb03d2158443781891f963e5c01e80f500ea1bfc377872b02e21fd4005801304fa11f23e6ce5d00d6123c5de45898f9a162272ec00d00e23a4482581891f26169c03580711ad239747c94e6981ea210a72dc4f500c207a42b088251cb303dc17d87d9220a1bfc001807491e31ad436988f09c83169c2b088e69bdf17ac99e4ca58476206a46dc0df01ba0fb2462c0f700e201bc7dc8def007a21ae16a927f0fd920fe0f390ea88ef0bec11b82d508ed1dce0678019107d11de49a809d08ee1c3c3ae82808e23037c0358025059a0b0c3888cc5059e3322388c2d105aa34ca08dc02700321a343458468801b21ac388806b001a046c2d8877282370034388806b02361dce0c68d6e82371c44435800d194a037c067806f00da01ac2da85b30ee606342b58d3f19fa2eec69186b50e4e344408d88c5060e0c0418282fb1ae2353c6b28d5705ba101c8e448c5891601ac6b3802700321194260935f00de34fc4378d37046e03f40368cfd03ba13a4882847910351dce0068772917f22fc462844b11b53296415800d90d61c44006848d0922111c0388ca50b623902652c071031a235a006c86b0e220034038806f00da01840138019194a16c42da85b31cb203d40c6856b1cb611a434586b50e4e39748258f091eba3fac043811b10de3f2c01e823722721bfc39586e308e21fd272ec027003211a42eb80f500e201bc0368023091e3c147f381dd10de3f2401e823722721c0438286f30e960964106835722f9396e9aa90429cb301c40c68e579f2e123c7c94e499f4a123c7d44ca5994a06340c48f98994b01c46528e41831a4132652c48f1c8216e4724855d1949393e154902a9c9339240c690449c9303d4013801908d2119434584c109b21ad40c687271ebe210c7094e41831a415271dd0430b624112435c82d0e2200349a3890902b6435c435484f879e213a71bc60d0a75388e2498dc98f4a203c35047f1a69a2022388c00d0e2201c474886ad0fe2242447588e68fe31c44038806b19ce1fc475580f91d3e2fec756806d1c6a01bc73a800d004e00642da85b31caa07742b5886f08d2399c35a85d7007a08dc89c87010e0a1bcc3a5825904ae08341088357059a06bc1fc83d09b43367c74f47f180e21c4475685b10fe1363633585368fe3003407080cf0a76181c481934712121a8440387cb21a6239a388d363091a123c0068d8d0e221fc475b47118e220384067806f0a764d143158e991ce217ac30389028fe3123c74a8859077a0aa43f88e889b1b4d8c246848f1b1a16c46004d8d9d6e3a942dd8e5b01ea367c26084d31b1a3acc72484ef08622ed42bd849d0aae1eb44378703227239aa6cfc0270032365e2b584649b1b03d426084d91b3e210e0d988429b1301ac0378cdf05f633b61548ce08aa348742a8485b888e) (ReplayFast.packedGroup 6 0x20b25e6c7731056003407a80cf00e201bc0368019035e06dc0d88bcd1ff63c847108f6703ba02bc1668c0f05ce0b7c7ea9015227208dc180913e981f008c03680711e4201bc7fd8c0f21d64a7c82d4bcd804606bc06e800d105612440d28bcc981f01c401182fb060a4a7c8114c0181ea00ec03090fc979b06c40d780f500e2033c037806d00c200644878f3f1eb23b147b180b103ba135c7b282a90116139c7aa8bc58f060bec37c492183ba201247ec737250523de3a3883890a7077407a88048f43037401188528ee720ac00680e101be0374067807100de01b4011877303ba076c0ef81e11e0a3bc47628f0f1e4623dc5da840507e606942c681c90a6a14ec26087a091ef1dcc0ee806d00e2078479185b100da01c4608877581c2033c9a947738eea1dcc42c48f18a3e2316895878290b30384067853b0cd6212e34686890ae11dce07080cf0eea14d4260853b10560034038806f0ee619bc3d08fe71fc20a9446247a18cde195407a803b01be0374038806d00c201d437f87010e0e1cac38687790a3e36cc7008801101a0bec19383731c2e0fe41f6477381c2033c3ba853b0a6a20ac00680f50076006401284d909aa1dcc03a86ff0e0a1c1c3a5877904161e8417580af079a183413b47a18cde195407a803b00e201bc03086650f42212c7fc8fff05fe4792425c0f501be009417d8325059a0b0c42547a180e240bc04587a090970fe407a807107f60bec1928c4905f6037c06e8071059e439c8c490128f4301c4037806d1fc23bfc8128fc3022e49bc95747759056003407a803b0eea44ec3a447758b4a20ac00680f501ba01c4011820d035e1dd40d2890e8eeb06c40d780dd019e008c00c80b109b213543b98775034e033c00c80b109aa1b9433b85b10af51dd60388c190dc91dce06781af003202bc0d880f500760374038806f00da018401182e505d606947b28f391e923d8c79f8ec5085e44e408b823b0e011d1e2d3829e8a3f06dc28f471f819e006417180ae8477022411d86e68e23010428fc0ef0135105602081b502810d9606e802303860692190c1b70e8d032e0778724808b1a042af400d80e201ac0068415008a147c065877500da01ac0c8818d19b233742b08bcc8197038402280cf0a3e14ec29a841501960034038806f00da01ac0308bbb19c635a469f8cfd1ace13d40f48561085a4d1433793572576355c2f5847d0f420d9466684d50cd635ac3b9832105ca353a28fc415019601c4035851f1ad2359c2458d6c8a3f032c20a851e8b1301c40358d271a5a122c694451f831a1c420e6c48b1a8d061e6ad848b1abd011620a80cb00e201ac02281cd0a3e34a40c38ce68a3f01ac28f8ce5030e349a28fc06b0a3e16ec0c68cdc8a3f122c0358711030e34b21b2c08505f603c438f41cd808a1054065807100d635a46b38d23091616ec6b640458a3e169420a80cb001a01c403581e106ca2eec6718d691ace13d42458d6d0b12011466686e50ee607341e58920808b1c4c07080cf00d60184011808501de011438f9357060a14dc6b284c1013606bc0d9929f1a21162603580711ad201b467e856109ea16221b2c41500e201ac1b28775831a339a372c5b90d690d9600680cb082a147c1b286e50d6a16e442185610ee9210e036806b19fe122c6824775882a1b94006851f06ca23c2388c06b1d3e33aa372c06b031a2e821b2c06d00d60d940c68cd886cb0a942b0858504061ac42e084f503c2169406780190dca0aa495984d50e220d940e689208e2301ac6708ce901f6022c47b46e58dca0aa4035818d19c11b9607d82fb0e220374035802310960f3c1e58921034a32f466d80852555147e20a806f00d634fc0c68cde882b01c4037851f082a3f9c0c68e74882b1b9401f851f001a037403888590eea16942dd85b911fa03d40f084151d22321435a884312420f2c9948773100a3d640d98e0c9243008c00c856b02c9210e07a81af1009105607a85b901be0374038806d031a2fec71a8bc50d6a24845fd8415080a3a144218e9a92430aa474287f321d60dcc1f68e9a91fb01c472a818d1f251dd628f877511fa01c40c8818d1ca923f628f80711d2206247c9477581c22164067853b0caa14d4372803f0a3e00340388061040603d40f08775268a19bc03a904f12421bfc27c8307104e1f623bac1e101ea0384067853500e201840c68bc5268a3abc27c80750dfe4aa43ec8ea9010a1dd242cc6e50922147c038904b031a3aaa421c3750fe5201688f80748f0f1bfc03a472785aa0272372c0cb0a3e01c464d451f891a032c641800d0196123428f806f031a39cc1548e5b1d0518ae15490288a3f01b4607427d8b763e42065c027003209f4232855d01961c9c00680e1019e01b4035856b032214d428f8cd919ba3904675451f80de01b42478e391cf2396c3c3427d8e4e063413e447780da01ac0f081e919e5106e037806b1a8e03f468e427d801a032c393851f083611dc2b084470d5a09f424c87a5101e1a9c476427d8e4e0034065851f083611dc2b081e909ea0aa413e862b09b23002315c06f00c236746c88d9309a6366c0458e5884fb13d4260847703d20aa42b0806f00c20214076862b09a60a944028e6f1cc61b9489c827d268520160768039010a01bc0308e5900ea397c38082d50e1a0272372c0611d0e398c402914b2271)) (q (ReplayFast.packedGroup 6 0x359c0b481e90ac20e6c6ab84150e5a43942db8bbb004e006423284670a9617948d78d37008e05040d7856b21251c5620a872d21ca050c0358011064e35b42458d67001a01b467e8117010a00049af8ccd098230421cdc06b00da33f40378d3f05f603fc9ae41698b6e050c0358011064e35b42458d6700de34fc038806d1ade16d40b4839b10f20e4c48586c30d8235c41cc85eb0d0617fc481439ba68e24240358d6f00da33f40378d3f00e20dd41cd8d64882b16dc0a1806b00220c9c6b6848b1ace00340368cfd022e01bc69f8071238635942008d6f0b6a05a49a389090737242c36186c11ae217ac48185ff119a216a1b2c047054634da193c06b00da050c0068131064e0d943998755032a0044035806f1a7e038406780710b7614ec9a2865526ae4aec27b8d1e86cb038406785b70b7614d4008806b00e20c9c0a185b70b764d1495d84f701c2033c29d866f1aae01bc69f935700da33f40068117238635946b380491776037403084c106ca333404280f10cd610249ad82330fb206bc385809a86cb03842dd839b039610248494327801a01ac036814319fa01bc69f8bbb00220384067806104fa333420a84c109a635ac2778431064e14ec3148d230e3e1cb438a81e31a220d94335471f8f56127238ac14300d60184006806f1a7e01b467e8bbb04fa333420a84c10022134c6b584ef086218a469183270a1e045c07080dd238605bc6b285611ade4d2438a92b10ae214fc2c086bb06ca1ad2314c041010a045c0ee851f01de1c3c385872f0dd61f6413d816c882b03840678535064f16ec2db427d81c2033c00c84d90a6a14dc959922e8287050c07a80f701da0044247848d04fa407480b8dfb179a3e2213ec14301ea03b4008848d01c2033c193866f0a6e14ec20a84d904f910562dd8dd4864f050c07a80ed0022123c06780710032322c7088e57064e19b435a82e922c10c9e0388011091e235c0a180ed1c2200340368f09022e03d472b806f1fd6322c01d80df019e0a8c7e5823703ea46bc1a480ad05d245cc84941f5819e009c00c8467016630442eb82cd0e521d4412b4143801a00ec03a8701064e050c0fa800d0022123c0368f09022e4394386803b01ba009c01180190e3e1194608854b1c22050420a81af0c511c7e06e80230982135c708809b035e06d4314c1a51eb907d60068011091e01b4784811700de3fac38090e50dfe00ec0308027003241440458431255e08ec7e5900f10de17942a58467028206bc38f84de82870c9c2db86ff0f52004407080cf00de01b40a18eed0b7614ec9a286550cde3c340fa8efa8287046c38090e501c2033c2dd85350a7619bc335800d022e0044247803b00de01ac00c8025269215c42a5845b0282050c0d7835721260f1c13b82ae8b6f01ac006813100da0652200c1e90ac205ba193c6ff0e560044247848d001a01b48218f03022e0c9c2dd8e3b1f2215843fa4327802212340378fe5091e410c37f87a901c2033c038806b0a764d1432a866f2576405c0fac4f70bd60bfc3144011801a038406e80cf00e201bc415803b00221f346428fe703ea4d5482585bb0a6a14ec9a284c10caa19bc827901905fe03dc3c187010e0e1c343bc832707f208cc0d7866b0136072c70641f5801a01c43e6882b002200ec2db904b01f21e1c3e6882b001a01b40388f05022e00ec00885b7209603e40fa85b5209a07a4275840107a6080c395816d06e64a44038806f1fce01ac0308025063a0bec45941f590561f34038800d007600440368f050b6e412c07c811700de3f9c0358061004a07d482681e909d61004391901905f61e0c37f88b38fb20224042900b1c1a0abc17190bc8e471f34415800d00da01c47828117007600442db904b01f207d482681e909d6100406e80cf081e08cc0d788b30a961c8a459c027003211a440ec60f0ae1100603680711e0a01bc7f38061072640e41828375103a44020fac7cd00e220ac006803b002201b478285b7209601bc7f38585268e0a7c48481f508020f4c1ba839310f110060389019040640e420788b30f1610020fac82b001a01b403887cd1e0a00ec00885b72096161414f9347121203e408b806f1fce080c07080dd05f61e0c37f87070e561de48e19039256244a436181f5209d16de03680711e0a038406e80cf00c216ec5e685350a764d1470684d30caa19bc827808501da412403a901905fe13cc37f87010e0e1f64386877903d20c9c82683f90b6d30460678027003202c423281af18212f3608d80e1019e00641cd84d92565248616a809890e307a40b6483f85f603dc41f47cd832200423b9c31f08051c260f38870802300440388c2e86f31b3c35a4011801a20ac01d807100de01b407a8773179a24843e680c5018e07740ef8f051de23c8477f84910e8e1e0c78b86ff0e021c1438486ad21ee4394379874b0f7e084c60c854b0282004413f83790ad6242260cc06d00e201bc7788027003221bc23284691dce13042eb82370a460c7c12b47cd9056003407a803b00e201bc0368c1920963fec7909031022e1e0c380880521ca16940a0854b0f993066415800d01ea00ec3a388049823152c0a04921979a20ac07a800d007601c40368c110e8e0aa44908f048e8f16943a34c118ee601c4154904a981f077408b80f500761c0438290e50e960504106854b0b4a) (q (ReplayFast.packedGroup 6 0x1c960f4856101f60bec88247238e46162404580e1019e01ac39284d5178e1c52392c58901c2033c0358535104215ac372882308922f02391c589010a0384067806b173e1c5633586e50a75162604380850112037c06e806b004600942c48cc119920b0c1e781a48b13021c04580cf00d600643d092b309aa34520e6c6d10d89061e39681cd0e2d050e008813f028601ac079818705f602740c8858901f60774006811700c21c543918747042207d41de881e8e47050c17d81910b1203ec08b872323860dd4399842707b11c8e03581910b1235dc1de81dd022e018440f81f50e46082a38ac06b027e03cc0088187013a06442c483fb07f2050c17d80fb03ba0034011871509161d1c6b98725041a06bc0d8929f1a251c960ee811700d601843a481f50e5e022404388011aa2344c1b992688e2b06442c483fb00d61c546bb472380d6008c0d781b1253e345a38ac3f90737037c06e83ab07d90d9608b87d90e4222f20fac7490e8a1cbc3ec81cd88ea05ba0a1c06f00d607346a1413f813a0644008800d091a07d409f814304fa0d941548f8a86cb01bc13e8f7f1852045c07080cf00c203dc3c182fb0dfe1cac2008fab0b6214d429d934509aa19ac7d68fa70f4247940f18f30828704fc0fa8011091a003401d809d032201bc0a18f7f1ba20a9431580ed1ed61304154886b1ef1050e04e82a9027e07d404e8191002200340a1836501da03dc6e943658c56134c260819106ca0e6a315c0e1019e009c00c8d970a690e6e01d811700c2374c1cd82a51ed90d9601d81170f061bfc1b28ddd054a022c21892af1b9d0d9608b87830dfe1cac8e187010e1a00ec03080230736026c0d781b5054a3dc494f8f26828704fc008848d001a00ec04e8191022e01846ec80ed07360a947b9413f81ea07d4008848d001a00ec04e80e1019e01841b287550c5614ec0a1866f01c2033c29a84d504fa14ec0ee800d022e00440308c6f204e4d14335808b09de10c481687a1060e3d4c88087170fb206c41ba86e7046e04fa0a1c0e1019e14ec0308755091a050c33787151bfd050e07a803b222e038406785350236130429d80610eaa045c06e840110021fd48e1837308e211d431487230b421b4435a866f028637f2391c66f1c0d18ae0ee80f50076045c01380190b4a16c42b587250c56119426083210e4610041548e068c57077408b862b0e5e1d2410681b7055237fa392c0f504fa445c315c4011c9d09f608d827c86cb03d40fa8011091a003401d8117013a01bc1b285b10ad618ac391840118be09f47fa472381ea445a315c5b10b4a07740068117002201bc3158ded1fea06dc87884008c5716940ee800d00de009c00c846509820c845ed436583ba03d401d83650c560384067853509a6130429d81dd01ea00ec08b806f0d5a4d1433787870e4637a443e87248e4701bc39480f500761c8c600478789ee13bc8014729810a022c6f8472381be01bc0138019004a0bfc17c8df51fba1c942a582cb244a11a2315c0e1019e14d4260853b00de01846f693450cde021428f8ff71fbe1c2c27b82ff0fb10d9607080cf0a7614d40ee80f50076045c037806109b2135462d8ff10d5a4d14154866b011613bc7fb8fdf0f420bfc79e871703621c8a0fac011001a00ec04e819106ca07d407a87290c5601d4247848d00de3fcc01d81170dfe1c04395879321ca1fd4608847108ea130426b849d200118ae07a848d091e00ec0308755054a01d431580610eaa123c01d81170dfe1c0439590e50fea304423884d7055240d47e2808b255d1d560ee80f5022e1e0c17d86ff0e061cac87b87f508f211d48f34729854a1ca238ac0f500761c52394c1170e5203d424780e101ba01bc6f98de722721bfc39590f708021fd48e18e2708f2386c2d0933d0d8638a2394c6ad01ea00ec08b81b700ea1c04391d0e511791c5603a81b7181d0e6e042839a83eb1234247803b022e01c403780611c923e0c0fa8ddf010a03b41528f75073708dc1cd913908e249e20fac1f5054a3dd20fac06f1f0600ec030823703ea135c1548fb31f1a022c21892790f050e6e11b808501da44e437f872b21ee4abc0b78473018a0a021b2c56b0b4a1234247819106ca0aa41cd45b791b211e446e441590ca11e4436439b8076033c037802700323e348148fe301ea0774234886f0bae3f1489c8237100a1c040d781b70de63814887825686cb0ef42b58191054a03dc01d80750dfe43dc395811700de0d9408d839a86cb123c2468ff31f523f4c17d83648737045c07b803b00ea1bfc39584010e021c3487b85a5091e01c4037802700321194260839b1f0240140ee88050a3e16cc0d88df30d6a1e847a0439b81ee123c17d91c30736236c1b987f321ce3dd21cdc48f1f423f441b2c7f5046e11e414043278a921a1a0b4c4d5199d050e20288da81e70aa404ec011001a01b4035814319fa045c1938d6d09d205a40f485610736355c1b2872309821c540358143001a01b467e8117064e35b400884e90916359c0b481e90ac20e6c6ab84150e5a439438685b700de34fc5dd80df019e0184394886f1a6e08dc37384311ad6135c8d78ccd01e6027488282cd26ae0d22394c06b00da33f408b806f1a7e0374067854b028206bc2b58233081e0e4c6b2837510ed1c8e0358143001a01b467e8117064e35b400884e90916) (ReplayFast.packedGroup 6 0x1d1c473847912064d1c2b880cb0982145c23386011209032e008800d013a04fc05e814301921d1c9a389090d42204c3c8882701fa0774274850f088e045c03088c9217223fc079823b01963464838423b80d60bec5dc40cb81fa077427481f5220208441ba83fc819306440358027003208ec23484670ad6130406480cb06ca3604696829f01f6246214fc11700d624640ee843109de022c030829e86cb064411d8027003211a42b580c90196119c260811700d6018413e8cd10706330a065c06f00d6351c13e8cc6819300640138467098211a42a5811700de01ac02080c901963472064c041012a006401384670982038406e80cf00d601840648d2d1a5614ec277865506ca0aa469092a5073607a40f181e71a5e342c69285a107b21b0c3f78d1f1a610d9617d83071a4219a4698423b8322045c037806b00c2009c00c823b010a01042008d811a8e34b4277843103ba06dc07780c9098211942a5856b0ada05041b287210e561b8c13d8800880308ec0c8862b0982116c154804100de01ac2008d1d1a8a18a628f84ef08621c2c23ac7930939100604a806b00c203246908d2b254a0bec277839b03d234bc2d8882c87b3008c386809b035e4a7a1cdc0610192010404a8085022e01ac0119101030e0dd43868d25013606bc94f882e81930104042811703ba03bc064851e8477064408b806f00d6018411d827d0c5633446618cc709820e0e04584ef086207741548ccb01f60a7e17d871f030d08ee0c8806b1a5a334c48c81dd00d63604277808b00de351c08b806101f60bec3d481f5220215841b983751b0e35dc11d85a504220fe446d423b8236038406e859b268e16842b886bb0aae16040b4c7a10d69050e05e813f013a06440068117002204c407080cf00de01ac0138019028605a42328467096e152c2b5829f1a8e34b40ee80f31abe08ec17d80fb19a602cc05883cf03a215dc6c384f50ac24d7214fc011070623244638561053d0e0e28a851711ce241423c8601120508ee02081171a5a07740db81410e421cac39b84010336361c2bb8d1682d303cc0b440c98e1e1c34397818702de0324238862882d302f426b8143027e02740c8801100d6009c00c8169010a334c6618747104e15ac234882508f218144144169817a135c2608143027e02740c88011001a01ac0b48d2d1a42330c27480ff047607a40f18d2f1a1615dc5da423b808201ac0378d1d05f6018449a82d50dd905a605e84d70982050c09f809d0322003408b801101ba01bc0358061004607740b48cd3198e332c27480fd0e8e0bec3d481f50ac2083466a81af105e069e2bb81a682d3077409f800d022e0044037806b00c201040db80ef0e220c843868747030e351c17d8d5e8287134c31540bd827e02740c8800d022e004407080cf00de01ac03080f302861c8c11d816907b207741c185350982135405e8d431ab6333c17d80fb036e1c443868186817b0384067853509aa13040ee811700d601842168049268e0e6c06480bd09ee061c386851f268a335a1cdc0e1019e14d426a81dd022e01bc035806108ea331c6658b9f05f603ec1cd9101080a0dcc46d447581c2033c29a84c103ba01bc0358061036e03bc31483651a7a0bfc9a28d4a8707064439183d902d2045c2d285b10ad611d421680490dce22fc1c1868b0dc91b9e0ee806b0982135437380bd09ea0c8466a46e780de01ac03086e71a7a18a466546e783ba045c037806b01f60c84663872519a90e0e067801925660e0a23ac1dd00de01ac6a18d5b1afe0bec07d856109ea44121c1c0e1004e12e425b84050d6622fc3c385c511b615e41c1837d0d0d0f660b48117019e01bc0358019175234746938d2105f601241cd83d90b6234bc0f484f50ac2441495284d525650f660358ba90736101435880e101be03740678535268a135469884f70eaa2ed446d857707e60e0c362439b81c2033c38a4169822e01ac0308169085a1b9c06480c7017a13dc27a847503ea05bc39984270dd61ca41cd8d3107b234ba394c06b1ac60f646b0439b80de01ac1fd839b0422352c2d293448dd701ac6bd8d7907b316c49a2439b86ea0f620b4c11701c2033c037806b00c2350c6938d5b1ae60bec0ee80fb07f607d4108820b0b4a06dc0b485348477004409f81430e4603cc04e8191001a045c037806b00c208ec1cd84ef08621b9c6a18d271ab635cc17d81dd01f64d92373c11700de01ac03080490dd6347469291c30e5a1b9c11b86ed854a346a375c049022e01bc03580610dd6356469e91c30e5a1b9c11b82a51a691bae0ee8049022e04c407080dd00de01ac03080fb0dd6350435683fb05fa1ea40fa8561042235242d286ed0ae11bae07d81dd022e01ac03082fb0e3244043758375046e0a9469c439b80de01ac0308d2b1a8a35746ba81dd01f60bec1fd837503ea084488085a509ee4d146c2423b802204fc0a1872301e602740c8800d022e01bc0358061004a0e6c6958d451afa35740ee842d009203ec17d81870e1a1b9c11d82371aa634ec85e82cd05c6476c668439b813a0e6c39447a983ba03ec882439b880a0e6a3c3c13100d620bc0e78837089220d2394c011013a04fc0a1872301e60644394800c8eab01ac417806f00c234746908d0b254a0bec35681e306c91ca6277811700de01ac42c85b10dca2f3c5d48bb1176e))))) (q (q (q (ReplayFast.packedGroup 6 0x11c61889074883712ec25c853f086a157a002c5eb000910562868401862a03a21ecc5190b510e6e12982da870708a42e0436587c64cca190d28b0d4d0a7e342839884fb00ec8e2427b820e02d2003c507062a18643264005800a001a0fac50d03fe1b0c2cf41c18da61b220c3c05902c901b601c806c82d304b42ba413f80d6040484e41398202474208dc53f0af904660fc924e81e71a1c88980e18b9e00d206fc6dd0ce1033e261849c817b17e499d409d848642ea036c0ed234201d2030c3f323720fb2024c5050aee167a012c5d109561872011c64901ce192a00cc22107921b54211401785be004602b80ae801b4c74351400980da01ac00b809d0022008c004800d003206446794019891a046c07080cf26a6123c03681911db10036004802300da005c04e8011001a01bc012803b091a123c08d8019098201243ba8ef31b6e0aa428f88c51e01012600c848d0236038406793530982123c036806f01e63bcc26b82a91e4a3c0427784310f06009e23a86fe803303d4247803b00da0384067806f004e006429a80f31de6119c2eb85e505523ba4780823722721c0438686f302d2095c8bc8db6804b01ac00b806d174d00260118017013a004400680e1019e01bc036806b032202f4223848d0092210c67b8cf30a6a0aa49a284c119f6342407d82fb09ee00943d084d519e2340c08c81b103b60022012c06b00da01bc67b82a919f60bec67980fb098200940308cbf09c206dc40b813919e211dc5da85771a0d02f604e8023032201b403580170022003407080cf01be33cc67f80bd1a0a14d413e84c109a632fc68180410c5102f6035801700da01bc67b809d00220034274874701fa0a9467a8047046e0aa467d82fb027e32fc3d080bd19e20f3c0d88838827f1d1c00681b705aa213c47b40df832201b401d848f01be0a947748ed901ea44e437f87010e1a04fc87b806d00de3bcc11b82fb050211cc0b48db70f423b240438119255d05a60db892081bf00ec03680e1019e01bc29d85350322195426080df04fa05a47668da305520a940768ecf1d960b5417d926d0e4d05a613e80e1019e14d426082a9054a4d140b480f5007601bc03680750dfe1c0487b870d0a3e369c6f78dba82d300ec037806d1b4a3b7c4788ee281bf01b406f806f1dde0aa49a28efd1e3a0bec3c185eb0dfe43dc88c933d1df242c47724023802e0274008800d004605a424681870dca046e036811b1819061e2d885bb01be0374037806d030e031405d81f503be078478a8ef5054a10141f681c11dd507d605d80c500da037c06e806f1d9a3b6c15281eb1d963b4420283ed03830dcc8734187891a00ec2d885bb00da01bc03081871da63b3476d827d055213d46d18ecf010a03b40cdc2fb21f9061e24685b100de01b403080f5030e066c0e08f1b1dde36c427a82a90f423bf476182fb0f06021c37c41c180da01bc030827d09a6369c6dc8db5055213d40458bc51b55066e067806d00324acc6cf8db0830f03d401d85a5036e20120b4c0230b6216ec036806b002e00440068ba519e6341c23b86e5030e16240b48cbe830f13d4036806b019e006413e92b30f4233fc26084d519e210b4681811903621274879819a82d301b403580170046004404e85bb0b62341c23b84f519e6003402080ef036e04e6035806d00de33dc03082a919f60bec38b870d12420a9467a402380da005c03581391a0a027400880f30046003205ec025019e01b4035806100321e8405980af19e2135c0e581191a0633cc21881db0dd1009606f806d00d60094044808519f202f465f40238b4a01b40358027003206442b58cf308d2119443785d7098233d401182a919f5008e035806d00de33dc11b804709d20bec0c390f7004605a20c3c06b00da01bc67b8237008e03f406780190e161d143a787b90a3e095c2918cbf059a0c7c05781af042505a603090f7050217a423c85b7104a1b8c1db81370829050e2779366827f0aa47804139802e01b4008848f182503ce0368843091a123c78c40cb838202c2064c041064102f617282c2804711cc14040178022003404e813f017a050c06484e90a1e0644037806b002e106c68e8d450e8e022c01182a91a79008e035806f032234740ee81170046032c0b791050e5e0bf43a48d41041a06bc0d8929f1a19032e035806f0322347408d80e101be03742b08d4901960bf417f8d411a961b0c2d085b30d6a10141f940cb83ba045c037806b00c207d4880821106e60fe41fd88db1a81005e0068011013a04fc05e814301920644065856b01e602f40138019019615ac23284c1001a004404e813f0286032428784df0ade13a408d811700d60a7c2388561002e04e404580871b0634542d98168827303f40ee84e9022e01ac03081870f5612745e440178022003408b809d027e02f40a180c909d2032c2b78027003215ac232829f08e203f40ee85a5088e018406082fb060e0d9439a874d1002083413d8017027604e41db886286cb004407e84c10b4a13a43df852306ca238c32d923d0ff50d9694686a0853f03f40ee85a500c22094476816f0e5e21ec882874905f6084411dc6f70d4d03ce013801908ca1304274811700d60184695808b086221bc68d8047046e005c3d9849c8197032c04e8191027e01ac5d540cb801a004404e813f017a050c06480270032) (ReplayFast.packedGroup 6 0xb2a741c34b24e539fe28790629cf711642a0855e9cf318b430f4e778d62075a73ad00725fa3eea735c0931cd5374e0d08dd29ce716842bf4e7186160c3c30f4e6f86160b0a69cc0d11a7139b60fb81ac9cd710d401a4e6981ce0b0a0b7c11702dd399e19e82f49cbf0c4c1654e5d888212da333c5c50ccd36060688d809cb70c6c3294e579cae348a727c5470342393c72ccd2b0b01393e2bd857d097206841204e49833e15f2720c69b1c621a1a03bc03b00ed38ee2198e329c730e64094c1290d0d38de06980d107e538d631186330585052e0a580349c670d341a780349c430f3422c8e209c630d4471846678cce187a718c353006914d627f85349c4305847104e2f9fda35bc80f8f0b0fe63e62713c3991c4e0e52716c5150b5d38ae18380f921cd389e18981fb07e5381e2cc8e070b413886981836f069a00d270dc1730725385e0b083709c0f067c10a81d09c0b02b426f4e0182a60dc26ffc685072937be5308abb1bde418c5494dfd8a2e418a6fac3550d0d37ce34e868683eb07d40fe83929be3067c2c04def94c229d428b8ac48243048409186869bcf04b4343486f843e21ba6dcc1f107e5199e2e286230a0e0f3c13482ed0cce36e26f2d1fd01d202849924dd38a8e15f26dcc3cf05da18148424af98a3633cc57c4db78a8a12e26dac4df23be128c84f4db1888e41c26d0d1df09bd367e09281d09b2f136c0594d93850e0e626c5c433090936261d8921a9b0f35cc1b44d85888e00326c1c3b50845360606a85a29aff1b4c90186c49afb14b429280e896e71a445b94d7b840602540eb4d798fbe4c42070c5cd01c135de66d80349aeb11542af4c118dba30426b9c25d04d600d26b1c3bd243535862c286270d99357e07f865705fe1d9a6aec451164d356e36886b49ab3112c0064d498d9e1d846a4859a8f4f1e9c3f24d53852a0e626a8d06924ba1fea3c6c31f20d21e341fe4d4b8a36487a414c51b261a20a26a4c6cf08ea14343b04d478a0a166a6a2c50712fe12fa6a1c0330a91216e42d85de9a7b14d408781ce9a77145c2654d0b9a1616023c6c3f10f1934e607285349a63039c18a8d2f8daa4bb2401c6970d8d1fe61db86e68f9f1f5c40145ef8bde1f3c3fc4d2d81aa16823e1c7c30b5134ae28284b89a5311242a64d278a1e16142d44d2183a2075408180b29a3f007c01984648b871a2c2e1927081530084054845f1191347627f84a509b5346e0468093019a036c9604d178a5e137a68ac10f21b1344e2e4825f0bcd27ee28c851b13f5343628285071771342e28285a09a13143484b4d07811e02340ea4d058b920932464c8c909c1340e2708cff820e14ea67dc31f07f933e6073859a99ef10d425c4cf580ca4442679c5190a2a2c0a584c5190a2a2c22678c2a30bcd33060aa8cc0978b1a6c5e24cef901e145c9654ced827a0d6a675d2e912f933a618f865a897b10d425e4bb98d9e2ee2673c55f19cb04c486b4ce1840e16aa66fc331055d33760aa855e99b71a6c2e7868699b3014c08280ae99ab02a422e84e299a714542d44cd1886a016c2334ccf888e04c42af4cc78a7e0174661c0590abd2f3618e8bcc998308840eb4cbf80ba11a265ec4512481326e08180ae8bdb11e4350880f0fd217b260cc3d321a930461a18420981f1a6c1cc4c018686037a5edc52b0b812f36101840297930d148a64bc5851e45225dcc6910d892ed612988b0914b094c45285dc97571edc2ee4ba780aa02da5aec25306b125fe220932e926b025c26749218a0e03a248cc67d0af9242e02a80b092130a3c2ff490588861752481c24f06b123fe27d85070ce123de28a870e91e313ec25c48ed88a20032473c43b0a0612e2471c26905d9237618d867091b7199436248d98bfe184a46bc4fb0a751fb61e387ec919312fc27d84e287eb03941fa48c788ba483a462c3a50725230e1e38800917f081c45ec51b0b5d22ce367876090fb0024461484381c60394421487b862621e60fb83f290ef04c41ad46d78d121b5c35a4875a25e1a82437c21501d121b622184be90d7202440887c10fae482a432c6d32631207e29586db103d218e36a86c490b71f1c3f248598a0e0c54421484f8d320e52421c2cb006612fa41cd2e912e520de968854e906b138c417c10f0a7520b6127911490574c542a748298ff61962413c6ad1a451e1e19a8786904b3a6432b8e94904740747c485a7203d208610d83c10845207e19c8670902f113498e480d8db61702402c6730d69200634492508a7b14f42d747f5889a15323f7c4810bfd1fb619a82f48f9b117c3dfc2730bcd1ee64bf813d16b91ea60f680e88f430cf406f478784d20bd23c1c13d262d1dd6121831105951d8634886c88eab047c0b24555827a4b4c2aa474d83da08ca3a4c33705e91d1e8538ac08e6b0c54327472980ba4702393c1fd02ed1c960338760819303bc0644723a59e4baa38acfc11bc91c4604293308e1f112c98446f980ce4a9a09fc08d027d1bde02187268ddb0c3494e46eb8082476a374c0fb101901260fc8048834f07e40d346e7879a495a00bc105002d147e020851e8c9703dc9524649878a494a315c3cd24b118a608392b28c0307cc8cd45b780ca20022d9c0ed0fd90d9636a836482d307e40b44589862642c22bac3cb10e9148e0a9931289771b4498d44778c2e430223ac6cf2189)) (q (ReplayFast.packedGroup 6 0x10cc05e514b87f6084288cc1112231450693491250daa4c6289fc6191e61003e8f4800f08f944ee2d8859aa25f1854895c57d097d448e35e8686a2431b1433d861ca23f13b4184871888f713dc2f5847aa2330c3c89151178bd21942888c6690a75443e95a82ca80f303e403c44418c3e11027e2c1fb02ed10be217849c82530e340bb812702513b8e0ef82fd0fb13ac6889927699ef0c542838619097200cc1654325859e0c92652c089194917de2698cf68be717dc2f94ea3879e02840eb4e4382aa493a6d5c6d101d23b6c8d584ff0ce136967e28e4295a303d410549f793ee0b4c1678daa93ef36941688ee2929f2b444a7813d13ed36769478ea29b37366c75884c71b39366e26484c31b35441e0c18bbaa20b16448d5501380ae1a2c3469012a203016c0b25013886a404a862d0c505e5400e02b90028b3f167c73980e8a1eb007c879c03308d143c60b083cd1a0d43ae0a98d06a1cf0e8491548f9a0aa23e2872c5190b5d437e04680912585435622d8ec8a18b006c015833904ed39ce06d80d70126023c7394f27811a024435882f29cc70b4c1688e629c97025c2684e3d811a02441784dcf878e0ae26ccc08d011e0f2411081d29b1f465c3104d359b1e38f20dacdcf1e4e06d47254ccb81b6035c96785690b3533260da8dd0921f243c6cc4cc5999234d466282cf199534d616882d31a69430619a82b8a177036406b82b907d942c604980910c453a9e2ae84689a9b036c7534d33878e47ca664ccc91a660b546a650ab806600c41aa509d84ca3802022c45b008a48a2849c0310a8a41d62c0875b0af5416e252858b0af50cae195833b1afa129426f50558122024c3de47bf88c21efa058c105016140d62e48261245140ce1e5826505d904ce099835aa063162c2e0502f8d1619d433986890c260a642ff502d8a0e45fa2d9d12b0b6540ae13c82ae942b123c62349fd942a146c4fe502981f203dc63a4bab97561342813c4d5020e13ec29b5023860e0bec63d501f846e0bec14040c983c2032280ac2a51775404e26b846a940f04f4503500585260aba6b1c22f1ac5400e345868d226d40062e5861e9fff172c31d861e9ffb1a3483e4441888215cc25f4ffb824200d27fcc5730b353fde36a83c707c647ca7f9c581023215ea7f8c31f0cb60ff431392fe9fdb007c8c14fe581ee44e27f1c053016d3f6e12790729fb318ec1b24ed38a1a3b4a680c06300ca01a46804fd59fb63f642768fd49fb713a427b8fda9f1b03e407a8f8c9fbf0fec17e90de9fa31a3435a4eb79772455423a404d809a3ada73cc5cb1cf13f167ef8fc51fa1048e08f81230af93f861cf91a89dcb024418a8ee49fbf06dc7e84dc1836e06c46e04fdd8d1e1a1a7ebc305050537fe33e8dfe800b13dc0024fd38046193428686c89e630c541654e4d89fa121a723c6d51d9e1b2271fc3bf083d371e6e381b5036237626e3cdc7036e3cc26ccce471b31364671f8d9090bf223409e885e9c8f39540d98e469c7f38fc0d98e4c9fa337540d88dc49f8b06d47964321864219823bbc74b0eed3f0e01684669f830f240e94fbba56a0b0a7dcc1f723793ec628293369f5b10e42334faba56a42f2760c1df1d813ea621884ef08f53e9e06880e50a6d3e960fe876299ef13ec67b4f99834a370e00e8f988eb707e40d24385871a0e1420f46eb8112021c6e142b784720b4c15b875b0dd53e66018846685cf00cc01883552225005617382df0499003e007801510353e0621a8d2a9eff13e427685a886f70194033837a9ef312b42c04f758b1a15f27b9c15b06e13dc611083c91ac53db602e82769ed338cc01a814706d53d9e0b0926a9ecb1a042be8581088634aa7b1c505096d3a0e3478e828fc3145c22586590fc2176247fc53b094e1382318c8ff0c6218727afc52f22413d5610d83e1083d0e761e2839c9ea712d42bd439d873a46a27a0c3c7067a1b742124f3f80ba39aa703c6b102aa381a79ec4d524953ce60f681a49e6707c487a407980c601e2209c10b00d607fc8a9431181220c44074424b858e0b0c125861c8813104c20486b48e6b186439a4f258b8a187a791cc190ce13c86317861e9e3f1f043d14f1d8012220a2d6c3ab07250826409879110221f5c10485ad01fe100a78dc1170ac93c6630c84b89e2f1a0c33d83989e2b34fc2f58d689e1f1b449994f0b81620bd2780c0450bcd1e1e1e3878690431b644104eff815a1382700c3cd1c0136261e28d8887071b7c1c148598c32216209fc1ff027d1bde07886f68dd703bc37547618d9e1d8277ec6d124053bee0ef91d69df30c3c8e4462b9c6618aa19dc33b065603a2766c6d31d991d8634886c506361d8277ac3cb24a93bce34b86470d8d3bc68e786ca9ddf189c32c4eed87961ad2775c3330ce13ba602d84649dcf164c2e04ee5821e448a39cc73925053b7e1188ece9db718dc8ff4ed3861e4a62767c3e707ca03a2766c58d0b813b2e30f84710bfd3b26046809309c13b1604780930b013b0e0b983989d7319f433f812e9d6f04040594eb5831e075a759c6830cf60e5a757c5c904be3ab6143824c9d571ce43804ea9839e04940ca4ea781ae1682752c3c90452075a74fc1ff07e538862308e209d3b05546834e9b83da06b2745c1a1028a0752744c1f1039d3a1e293930481bb023c0d680dd00693a1617982f5065a) (q (ReplayFast.packedGroup 6 0x7740f38f2e83cb3aec0ed81e51da13aee7608ebaa74f16c4299473b87961cea9d2c47121ba0e5278cc5071e314e8e2a3812e882b024420a53a183ee471a87ec0f700c60bfc27b90fca73f03b40024ffb81a2039429d4d278ba2174c929406ba16e349c910404f80d6013c7fd539d8da219c4362810b0a694e6e0a281cea733174425a86249cc7398c5e9539781b612cc2bf858122061a043124ed38d8e3b4c3645395807603d403a5393822214ea9c8c6850a82150c6b991d0a71f137c00884daa71b02b4464538b8a9a3c7c249538984d2179a9c3c3cf12914e1615f85d31d594e0e34c858d03814e0604082aea6ff0afc126537d890217fa9bdc35322b14de62e9824ca6ef07e40d4537188ae16749b8803485d70b9417585e7248e188a885c5190cc11d6637b910b0eb14dd642c8670a6e716146704fc380363f0a9b8c2bf0f794dbe2a6844722a54db628384b6a6d7023417748dd87e60c3446e4d0f878e1db46875369806200840b253658c7e47629b1d1e7062e0a7a90cc9f1129604f4543513780ba179489b477784b6099c01a421181f60c8c3bb82109d7b42cc8804d0fa4320bba3f9cf431e563cec75e87f31a1d4d7e25684dea6bb179c8a98f64a6b74d6c5415357a6ae27aa9adc947027a27b29abc945027a2a029a9c1f722e14d4614c877505dd4d36157906705dd4d2e6e19074a69347841775347836602629a2c139055d4d0e833829306323c92990d3210af54cee33f86790d0a443a509ca1319194ce60938fc49643146c28b8b20a65f039407380db1c620fb2929c14902b200d21edc1eb07b548760ee8170a12712a48494ad183ba2b42727c02f1c9d34c60718d30a3e719d49975111822244428cdc6dd24a5042603581089eef0e347bb516b8da2487284ec11123353fde1db909c9f1b0e947fb4f3d81ee3e3219ec33d22d53cce1868f328e6b13ec79e43118a0e1cd2037c06f06213d561d38f549c731b4c8f946eb810a1baa6afc3531c711fbe2768d5e8d271a4c3f74efb81f63bea727c01d1c9d34c61f28d309ccf0f1c7334cdb86a2336a993c6df264d4616850918509bd100630e86230a161002865c10323c1032e08180ca9a8f15dc6a3405980b2432a99ac21b083d4cc603281e70e3949b602b843509ae119a3a8c4fb0ea10f6e18483da882307dc93e4407880e104435a40f18aee427a04cc0f124da026287fc30721fd0a7e33e829ea3bb4774825532f8cf61a0c57c53258d4e20243ef90d7199e176298dccd31af21f4a98bc17303294c5618e850f0cc11e9e3d39064a6270e948dbc6d5236d18d631a8364a35716548d552ffa61a485a964d2c90a994bf696487f4a5db0a2c147864c8c9f143432752eb851e231296ec2230b814b4e22892c925dd4b46346922e924324841c94bdb8db62f6a965c0a51b69238e1e3833511c543ce02e90f304ed4b0e231846900ae137a959c4a908ae13823d8c08500c603b43d851118a02444287fc4f70bd643fa4a8cad3027a2542958c5970afe15ec0fb867d0d994abe0748595255b46f42bf52aba55203a42cb8e46a55316543208862a54f18ec8ec52a58c461874770c3150ca13a9e36f922c9b53016c75349f79dc227dc6d4529d855e4a6e18b8292a52f01340ca51b7a36e1b22947c22b251d4a46129883aa51b470c3408f7890fb45b43114769a5221abc43e928d0ed20f2436181ff06360fdc1d2928ea5231b0c3b483c90a1a420c8e4528f868210a243ec6c310f91da618d81ff0ed14a3636181ff0636440c0478fc107e549fe29f84ad1fe6157a162c5c52386454c985823d00aa0b8c1624d838db20f146c151f38d2e164432286c4a36f1b5421184211da61b1a71dc50523e501c60388e3a9def06940d581f90af53b8604a89f71dc20b5477b42d1812a0b4473a4481a36e120293cc317233149de02d91909f7b0b541688fbca4e312b446f90b709be1a0c937c057232149ae31783648213042498752598d2e1b228b8d1710d913dde0fd831707d93dae7b58dd105a63dda3b2c0fb07f61d9292bc4fb096d07460e9805303a1066e031819aa4ab07c411980d307d93a0e06680d7046535de1a58e831aed494e1e38fd099e7483413885e687470e8c8684af9a36e1212509caf919e62ca24fec9fd142549462c78e48a49719cc84c524980660b0c1648315004948e625691a2a46b174c8e15223876e380290fc5190cb1487631786c6a32718cc8c9521b88ba157a907c3c524690e861a583a12417055c1b65203879e07428ffc3cb247147e61e582651fc12166177885909bd47ce21a84be9243024c0378319124147a60498505252d351e0fc8d46a3cf19f43428396a3bf0a6420f51db8dbe0f249114fad8b9617143094ca5a44a3eb430e430186023292776c68f1dd9475e36e922ca3a7189c79251d1879a47e26cfcd9f032947260ff85a0a38712b431142c5815e034c08390b70589470627091b9820e02ba8b0c6830cf60e527ebc4eb03d61f62398c31b253516de07d916086eb0dd42db87311fad46861e484249d1307dc744519b861e19a41a4518989aa492401088f0a307008c32885070c4545f625391d8a2f3135c95b50e982da43a489c51698bf24a52192c2f906491d4626985368e0f1d44383516185fe1c62775c6dd1dd5455e1d5841ea2a717142f3514d821e19942809168817b) (ReplayFast.packedGroup 6 0x3c741dd8a5314c201dc51b8a5b02d6297c34892a90daa221c2c6859714aa11449c984cb08ea3b4c3218c3301d2224c082935e89973c74767840f020a30cc9af889288a3114478e8a5314c2165c03b8a3714b605ac52f86912552221c32186c301d208ac0b58a5f00ee38fc51b445194a629842c683bb14ba01dc51b8a5b02d6297c23a836508a2308c61c8657186614cc25691d914a6298403b8a3714b605ac52f8691255229642438c2f0bd6307c8339235253511463448408877705ac3088a5e82d73c745308077146e1b5452d8a53110e05ac935862f08a219ec34b8f2111be187452c9067096642841dd87851d9e0d1c06f8f2f0b7e30bc61c85eb183d114652d8a6100ee28dc0b5862f0776218a0b5ca6114ba05ac8438a5d02d601dc51b8a6114b60eec34f88630c76184a0b5c077146e298436a922d13be05ac35143bb94a629842c2858d1aaa29520b5c8110fae20243bd8079126e435c1ac8131027a093c527856b008a29548728a4c80f3298403b8a370daa0f2403c921514ad01e65308077146e01e44ef86d50d4641cc96d8809049e264c3ef8ffd066a293c94b92f1149905061f1801880f301dc51b8a610daa48b203bc07700f2297c0a089df0996488a09dc68f0d6901de03c8a5f0282277c49b807714aa1a8440487c10276080c2b58a4f0a9e04c40d881b7076e1cec60b8bdf23961bd40ca413b80f2297c5308a5300ee295497387910da616340a089df14b621d418e83ff07a61b243c286cb0cfa29742bd9221063e33dc819899280ef24dc530820700ee1ac43688f1d14ba01e452f814113be296c52988870d4221d4408831d063e1f5c4c985ab0b5e099481985850a1e224c17a82bf244242dc02b93b880ef24dc103807914be05044ef8881110a04ec51886a110ea44a440883d507ae1f5c1db85ab0b5e309c27580ff0312063c3ec8bf3177a1bfc03b413b94c21a6449b820700f2297c09d83ff07a61b242c28d54827701e43c58a5e80f305044ef8a610d9e1a441dd856f14aa114449b8207184e06240bf80790696354c873407994c205044ef83bb0ade2954367856d149e114449b8207184e06245f9813b02fe302c0c78bbd14a21a441fc8a5b110a28c492a816b116645ac63f860114ba0f54646851300f1132e127826d20e6295a123ca570b4a152c52688930a66118c12344518282249c4ef424788a232820a0c247149e050452f84cb0ef60d641ad813d126e13a42b1c2530c1e295a274ca610d9e1a2427444cb89962954530814114be1b3c52d8a53110e1e243e985630b0a16542cb8ce10b5224dc287872108ea0f4c1fe831d0ce229840a08a5f0d9e1a2452e831f09d11c8678e850f0c8618bc0748893095a028c26f456389962954530814114be1b3c3448a5b11662ee41e9862f07fe0ff452e8207063e24dc274d0e90d69132e0a083778ade297a123c1410ada297a0a0c14114b6294c97491150d4224dc12788090f821534223915314ae114496d8a4d132602b498542098c4e18bc32c8a5c840b296c529857b2442126c52684cb25de111c8a98a568283435c5298a4f0a7e220444281310ad6157c5288a55088e1a8497391151012201c4088791048e011c3da87cb0fae3c8c2c285a919c216ac2b185651e36082410284e902821c8439587d902da0f541fe82fb06ed3c8e529853f14b62984903922109362934265850f11261b443178f230f0943a61e789929d373a6c0eb4e8581ee43a20a5cf1d02ba052a19fcf1d015a4a5c196833f24ce07543d485271c0a129c2528e8527ab00bc74d4cef99de1a829cfc307273d4f4e13882f4a7a30a7c2af511b8dbe0f2488d51d18a1e42d21b7d3cb06dd3f360b091d084273dbc7e685a71f95083e6918d6f0b4e35b205dc2130176083a9e7c68d22dd4bf622692fca79b19343624ec78116021c76351d1a3a24f2e342855ea7931a7c2f48612a52f0f3c05682f490071b4c401528f87a61e12922c161079a157c342836a9b7f237c34092209a6b3b3c8db4bab877a4a3a46cc29511b1229e30e8623062a3eea441c0e7278919262b586490d0a056c441855e9127224c526851914b9224e28a851b14e1220e1d9815b0e76056c907805d07660f1486892450c920d3c69a8893114e002601a80091105229e0ad920f00ba19241a786851aea10d422c8dbf20ea2a5a449c15b241e0174223889307660f1486892450c9215b4127834f0d0a34d494b89a1114e00d452f8d751b7e29cc4a48515012e2eaa441c88300694a5e0ad8fdb241d36fe1e2815b07664344690822103ae049494b489387660f140ad90d1248a19242b6920f049e0d3c69a8893155236fc223805d006a11648388aa09b7f0ecc449815b241e192434283c521a249149df805d0abd34d61a68648836b06d469a47a9811e1ea20dac1b5036e06c46df53c78d5e1acc2144de3859e378a9e2c3ed10c60fda6e5c0850116372a67ac08719e94f0e2b985051cb94f0606b83f2a77f41ac2af53b7a76e166a0d3c031034d4ef63698ef2a7771a1c9dcc5470a8a00d29dbc5a30da61b1a830c4e909da139c83053b58b0a0f629d9c5c527634d94952509b8ab6426a9d7c1872202179a9d6c5c527114eae04093a9845a044a797c5310ce13b4606880d30b1a01843654ec188f2243a755c1991d564e5275dc5d3057e187a0f2c1e503c6)))) (q (q (ReplayFast.packedGroup 6 0x53478e482b827a20aa1d0c26b07414ef61de92f4a7770d6c4f54247845e091a3d0c50f0f414ee625a861ca36f43c48db5397815a074a8d0c6df0452468297ac6df25e94e4631e863f01d14df61538194997332e48ec42058da218bc102916aa6e3166c8b850c7868e431a609c68d20f128c62c88c12840b28c4102532f87c60d941d39119083d4cae1de8d32a63f3d7c17753159fa61b1a989cbab1a694c3e0979301a43600226a4d3011a9211d2980c1ff19f20fb26a4c6910d9e1b0c7e980e31a914bbe194833701d14b9e36985c11f4e45c2965c68d0d0e35142ab84daa11b034c84652b18d9607c403050438d2e18ec36644c9870e0aba263c56b0465130e26384c9098a130c70544c9a082132470744c79c2241442639042a55f0f8c85d8ecea557164c32686caa53339b40d6859303813a6e74d81d49a131b2468486c6a51706b47e0527da62a0ad293ac35906b6093c0988bcca3d31a443678bb90ec247a48b8527187d24ef292ac17f23cd494e25692a6a47338c41cc4bcda4ce2f3494b5235831e0aba526c3cf14993a2673b91711d121b22906c2a71b3d47f6340868526f947b68a28f5301d2041c0eb51e981ca1932874c34121d1478e08280b49e3b3c749df44159e3a10523d4cf1d0f5134d678e8d34a3a73c749dd51d19e3a4ee2693cf1d1a4d016678e8058a36f3c749c84ed39e3a3b4a3bbcf1d0eed469678e9252a3373c749b851939e3a4e5a8b6cf1d265d100678e840088233c74208515d9e3a4aaa8aacf1d236d2f2678e8bc890fb3c7443e4cf39e3a33ca8a7cf1d23d1451678e931e81c33c740704d779e3a35da8a1cf1d2325442678e91089d633c747584f3f9e3a3cfa88ccf1d22311cc678e87309b573c746d5432b9e3a0caa720cf1d1c81440e78e920c8b3f3c742cf50e99e3a453a723cf1d1c8d3ade78e8eb69dcb3c74772433b9e3a0cea767cf1d1d9d3b7e78e8ede8c573c743154eeb9e3a3baa7b4cf1d1ed13b6e78e8eda90df3c744374e6b9e3a39aa6bfcf1d1afd38ce78e8e329c433c747104d7d9e3a35f2718cf1d1c61379678e8de49ae73c746b940f39e3a03ca873cf1d261d421e78e9144a1033c7494c506b9e3a49f2376cf1d0dd93ee678e91429ebf3c748f14f539e3a47f2112cf1d04493bf678e8efc9e473c748f64f1b9e3a440a765cf1d22a9397678e915c86673c741994e3f9e3a4202074cf1d01d138f678e906a9b6f0a8c3384d89840e1dca4efc9df0c45361e2c692209aa716347ba8db70afd082678e86d10c5e4b1c25692390412350c95882bd2286431c9574d438c5e12b491c88df049619ec67bc31322d532e685085fe84133c7407380d501ca0822650c62f0da21e14362867d0cf61a642be92691e4131fe902845098733c7434c81c107d635fa619c62f0b1a11442b187850cfa1a6479092691ee930be287906894a71a645294c239e3a1a5c71c8e46983f054c9334c17826248aa609cf1d25b214ac3688593228619c431792cb1db5302e33f8683069a2fce8b590bd1e412966368907d0ce60ce494b8553047a29641658f3106261b1a52ccf1d079e1b4483e83391c7a154c33a86730c5e45ac31882bd0ce23d7c3624a578b963b2a400c3c91001294e78e83e3262529461279222949b02b41794a318626092c49b8faa840b468c1028f2093bf24dc3434993805e350a49bc67d1cba4f0c8d248c38c822ee2443c5cb0c761892442d2a70c252206230932b0abd02de05b930100aa454a3e9ce71020a0d223e7c6a7222a202412787c98f824dba3c4d2c3216d1c8625691c30c42172c8c5465d8f9e19722d5c4ad1f7215fa01acf1d27723d4c01a45638b1a1a0433d857b0c2a11422a5c6870a273c748b644cb845a3b32228c58d24e90eee78e8d8685633c7412e8d730ba24eea104c4b3255d08162e88f6282d71b5435a40798562474a03bc07914aa15ac1dd8a6100ee28dc529807914aa16340b582031d9a0824431867d1eea297c35088090f821ed4966850f149e489c0988205024a093c1539115032a0ec44ef420994c2294c03c8a5502d6080c1dd8a5f0d42203c1f88ecd0a1e082452d43bb80f215bc52a435d8c764c6203cca5b14c201e43178a53110e01dc51b835d14be0eec33d88df149a05ac101860d1b12295c4ef88ed25b6293c8cd899287773c7431792a922d6218c1f385850666474406f435d8c2201e65308077146e1b5491689df00f2230c4008993079224dc2b68a4f027a153c3e4877f0ac60d7203cca6100ee28dc36a8a5b00f2294c91689df095a297452f83bb07ce13a42c286c10d8642d446f92250a1e1a0433a8a57264a49c21ddca6100ee28dc36a8a5b14a60eec205c6c70cf6237a1ddc16b040601dc51b86270d42203c1f8865b063a091e1de841e80f32974526889300f2102c52f83bb14c201dc51b86d50d961614123440b94c222cc23a85850c4e144c1ec40798b4a14cc4498077146e01e42c2824707823232123d0b514bd01e65308077146e0f9c44985a50a66294c65c824714be01e49568a510ae2046c8e58c132142158465643bb8c4e0dde350928b243d091e2b68a4f0c1e091a0b5ca6100ee28dc36a8a5b14a605ac52f83bb08a222cc1f3837714aa13a429988930996102c64645138f9e487a274c4ad244215fc83d85470349132e299889318650dde0b5837688a3) (ReplayFast.packedGroup 6 0x1cf41668077154a081c45e851090d71a8c40487df21ae04c4435494d93d62534574897325d22b3a4b9d3250a7e2b7a138c97328f209c45654c1fa2de2b02138c27115012b2e53786a3101225cca3c87df15024bc4557497386de25cc4bcc6a310121dec4f5935706b525ce2b58a6f148e1a8c1b788110fae251455282071c5a01da435c979289225ca2c3c13128f90dbe2c386a31012204c3bd879115960dbc93a89eb2436499c11183cf015a2a044358aa486df29bc1b7856b0d4620243e08b0915010dbe537836f16671a8c40487c11613153456bc44900ed09c635188090f8209c2565c13102a64eea1b7cacb15021a8c40887d710121ed40aa836f13d644541278f01088e29bc1e7860d154a01dc5848e2d1af61342565ca811fee27ac5658b33264a14fc5934acb8d4620243ef8aaf262201da45cc519243e43941ec86611efe0bfc0f090ec8b0f2b5c2c38ae5044622e460f8ce524cd22e656b858715ca0f3c45c868b22de2bda45ccacb15ae161c5728ae90ad64b4c5674587a8c62bcc45d88b9079e06bc350880f10220fc43eb8587159602b44358acf28c62bcc35088090ef6486c56489eb0a360c8418e943e8b0f439428c83d9243e0784330858705fe43b2a31d487044618342b58ae9159e23b456580ad0a56518c9338e05086a36a2a43c3cf15ca1a84a438acb015a52244358acea913055490d945d067d521e57b9303159e23b43068ae8a533024404682f2a18b024404690c505e1307e1118c1ea4630edc918436f82b60dba8ffc6d3253109c613891fea90b115c22f8008a3ff47fc2a65483a4d21b2a90dd0f102b635d490d86e70322499a0cec19d23dd25764ae895f08f2254aa40ca6914e226544499068a8ff2f243384511a3e21442a3ec447247547fe2a78447026247fc2f3547b8b1a21928ffc68323fd38fe22d923a8aeb116c6798d751c7e157a1b7c57504e20dbc8ff8e7b08c238caa3cc15b28ef0edc39d5475a4360daa72cc53f1cb2046a672cce513d551ce1278131008951c622c8e32a8df057c0a69102a8db19f40e0546b856a39ac702527da4fa4a5aa34c6d11dd9519e3688670a8c30284074541d93d65184557427584da09d2981c6d11ff933ce91490d5283a01121b7c3cb260633cc0b1836ea88b1a7c309521b8d0a486a797d2d728890cfe1e7833e946316345184e218db63cba220c5050881110e340844284eb388413a52238cfe488a13ad0f104e951960fb81a8a8c714ac271509b886e426a727c0311c9d501e36994069b97021c6e5533987124ce26bac5411ae9066e07b819a825307ec094512f807a4712168c31d05a13b8e07d8ee28887110c8974005860e0012679c57519e5518696d899ea8bf145c834545d849e516e35388090ef60d644f545f58bea0aba710d0f11c415166560867f24462a62a2bc2a9252d1d260528748a8030bd4179832905954fe69fc84b901ca493ca0052238d0a488c7ba4f9981ca3e6240bc605102d3ba634391130ab63ba2a2ac6850a8615046b9836ca8a711342258a62a8a335f42e04e17879a385a9e0c0d92781137629d84dca89f09ac02d8370a89b1a146ba921a902f01dc35088171011512e878814b08aa491240bc7df102e056c5578a992893484491d4ff190261e4440783f11fe1205e55786a1102e2a02a23d3dd1ae60dc290dc34d27ba486c71943bb876e38cc1dd543d84523a9408f8fc09b3f0f241de82211b3d0eee7b4802f07753f3635882ec84eb05847e6855f04ea50f2a22c58d1c721b4c432864722893bc61358157241d10967788424a8870f1c19a93bca883081c872541383fa07ec3644f0b803e096c7854dc18b2e481a6c8c5470b2e068c2c14cc99b2237046648f2882bb1a04a09910282970574135825d029505761e691b506e20574719414b879a052c719836aa87f240c94b53218cf64c82a1ec2631c7938fe2a18e3ea4471634911543b9b021702911d3a103814326136922290eb11641a693dc8a231a94409879110221f5c864820707aa0f5c43a85af0a3a14443b3543983f21682a1bc68b22dd4a6694c819f0b1a45c2a1ad1d103461602a19c189031a108a67cc0e319f14c86340858d26421142a18c3cf242950be06a8348a85b3c943de8641096d50ae05284de86770cec11883c7084950a643781d69e1f0fa431c8f0ea84f150ca1054258dbe41e2a11c26d1fc15086137825f0011507e1ef8392a83b171c2e493dca837138c49380ae881b10142065419851603a2a0bc21d032950562988529234d504e0a6855ea8230e9c1f0940f82ea0e4aa06c2071c59502e2a68952a81314bc29380e8846703540728232a80f1a641f585930d915016696938ea80700740594cc187923302a00c11b0a0a4fe29ffc1d101663f029fec03305854fee12586209f3348ec7cc811aa7f314fc7f953f78792075a696c0d11a594fd6346853f0d0d4fce3468e3d1c814fc60c8817f07314fbe1f480e8a7bb058c9ee53ed8b4207e42c053eb81d214c4406526f89b649bc26f53e990de05440ca53d78a7e4f5a9f3c4fd09014f960ff80e8a7c7047c0d553e1a59a14341b24141874e05029efc22d0e614f760a78008a7b708c49ecc3a50682107a6bbc69b051e0eac761868f074235da761c3531d8512be2c5857b20b60e0c25784b311e14e8e0d093a2a7af1a346639176a77f)) (q (ReplayFast.packedGroup 6 0x24c0a58435248a15c2907ce55004547de15388d29b93372424b511d896a11122a8cac70aa22a1a1d1c3a315813dce3558eec969f2ad4543935914c10e8e1d18ef5069a3da486f91f7153d2cd60988077129b2ad45638a87089a1542224d20f08922d3a1d1cb351ee62b042b58f69129a4bcc88e83bb04ba0e8a7b9cf690d1e3dcc136837106d2051c342867f0d060d348ee8ac09ee73dcc55a51f7a4360eea7b9cb3504c615bc8788b350ade01dc2b58f73049e2b1ca2990709ee73da41b88369028e1a148fb4f6984d64a8a59acac1166a3dcc88e86111ed1475e33d8e34a23b0dc41b481570d0a19fc34191d69ee73dcc59a860f14c22ad488e87e50f8e1fd4543521b806247ee25a91d120e92cd656391fb04da093c59a4f6984d609744a68af70ba2346c7b44af78c462bdc30e4b35a0e62ad2224c449089a2cd2907c44b089a2c5a8fdc36906e2055c0a38ac704c61a1409a91f7953e41d404984b5077547768a98e6b114d475e347894d114d3dce7b9856d158d3dce0ad836b069e1a147b9825d04c604d454f91bfa59e405ca234d839b062ad28d4cda5129539a607180d11cd1453634090b11c794476a2985d890eb21d48fb50f1826a2b1a876c48d1f2542be073942e9de338cc9248ef0925324a46914e359c6a187281ace6b1c6a329280bc0311c89401607180d106913be607180d1058639e430f82931df20aba734c34920090ed62438e6907693f5e29988d29eff19043654ef18d0636747194ea7a0e62a5a750d0931ce6002272ac4b5153d394e1618c1e9c8b12d483a4d9d8956188a6cdc2a3083d342e685857c883b10747e04d83a4ba20243508ac68947128c2224b4b9696112459549af889611344d74b118896113458844dd811a024c06680db09b935ee68d85129ac717f41574d4b88c6319a038d44f00e11926487925f091a371c5e9864903663912672d33725492bce6cd8d9d1d411926729848d1ca9098e13186d92459098e131868f284a19242b84a35a1e2058451a44259d9e10921d8d44f012610d41d849bd8bf60aba1dad0a1076926a685092952449098e3248262878b017423343b19c6626f2131c26307620f144d4818b06e126a61538262929b024c25583ba8767454c30943a3804a174457b862284c70ec41e28263073a42bc1a683a30dba2bca1d1c263073a42bc1a683b1078a0e8c1d986d90c12220a1d1c3a31d4e15c2424d1531cd61ef2383d0a111a50e8e131920f03120cd477883b1215e0d34737839d069e1a0c38383a30c12360c4a68c670c4b39ac3114263a3ae098a1dad2950c49098e1d883c505464bd42b88707078a3bc415183b5052a26a442483bb0ba200c413286d90762108430483a304ba253485e8ce504c6188a672c3b118cf234c03b4c1fa306187a5bed0a10bf2489257bc31505852bd630f86210126144a1dac3c5076a1b642144af38686181c4414ae58d7e1a7256fc05b08d11c1e38383c51ac62b2e3088570959303b407a8dd4925324a47cb494d936625342434829a032405c2468d568ff74a5422247078e0e42bca2c83c50e0e0ec41b885710c1e1fec03b470787f20d5c1368ac910510ece1d983c525ea15c203dc07b0e0e0962564c69f102e184a52dc69b2291098e79f843504c611a2528c03b00722f4a4d4c34b0d2a4fc21d1c56f0745220e94e842087471b641e28bab1ff626a4847850117720e8c15191a906e2498ca1943a39ff61aa436c83c5085210840c483a3110525ce365869c91a747744b988d31ad928d622a94748b9f1a0c2e685cf137b4f741b549b3a31e4a545dc49a9a72620bc2144973a6aa122c6b3494d81ce4472494c4911f2120a641489ea917b0c3c326482990522afc2b680770c1e15bc35486d907660f145d587fb07460dc412782a30852108410d8883191a22f455e4883a11e14ec8a688828ff70ecc36c856f078a04c40c48429063a2af43fd8b4d25fa2df245ec51b169a2df442dc44d10b61fd23fdc51b0cc21fec3e0854f15012276224938a90532bd42b788290c1e2ba2414cac915e62b942b68acf1a9620a42c2862717722bda25fc4792715057686a845b02b9011625f804490d714ac518880c897f435422d8e7b1192015478e9035015e035408384bf21711c6ea0386990b1a114495685070972354c385c031034916be34c84508997501c71c92711afa132c0744575a4e603847204511a8fa4c7209ac13514690f5e12782da87ab0c5c163c3190d8d067686a8045245205240ac9102826b291c0ce8135058e2b04351899f10261e4440783f10da62af454c877320d216348fd437b936626f469489a886df24a409e89bc859f43540ad8574833b04d4351819d148e203c1f8899f154a183455e90690a36296a163c60d033b2abc0ce86a3263a15ac5408271889a01da0cec19d148e04d41388aaf0d46204c3c8880924ba267c4a28aa5040e100c1db82cf184e319c84682c684e32abc0ce86a31012294492e419da83a04d6138813507961a3c60f413584e20dbc1668a4728f2251455286a310261e4440887d710121f0439e820723e2100c89483d707aa2a0444e85af1aaa03fc7eb84eb0e161c6c87d82070b5e1bec2a791bf026a0672138c27106de27ac1bd85110f034d5c86b4511a1ae51cc88a437b86de25344bc89eb10d615ac35188070f020dec40887d71012) (q (ReplayFast.packedGroup 6 0x38dc1f993911c693f0e147869b0c76221c71c91fc9b13098c6c48ac11f861a9a6c4d21b04c61a646c492730da64af63538a9b147e3fc44cc52739b12098c9164d89a43649cc6c491eba706501c2c685af07d247ac9564d898d4e204c3c88263157a267c52389451b122a92939d21b074249cc44347218d023b12158c4ad04ba2bdc1d0834b0d1e0ac48e881731d6648847d58720a4e71a641a5868f280e16342d792d70ac64ab48e9800704ba3ab2443c69f0ae1219634b863b0b96219440192730b2617fc1f690a10626221a951c3cd21d64e2a939c4711ffd48b63c58a9b133228fc49e8d891529486e1318135097a4834a224a138a66284c54a4885895a22128dfc67f114d18fe29f9017259e12f413186970b964fd41a6834f27ba46fc83a8d730c7d06fe92781bf1f4e3b32906c6970c7648348ec42058da218bc10286c4a41f2a5c53c88ed14cd211629588448b5716346c385ab28d948368508a56a2eb111c93f4d7994ea1a9635288091af201da5a4c54d1691453628993f4a0e317141268848a06b06842894fc39012203c3ef83f1153e268c5628a8714962ad4006906925e2111c28790b714e93eb692880e89f332a1c37d8ac69df311b48ba861c9d6b039c14942018b7608046be4e3581ce47f225ec3b70169106e20d934a8277450ca3f40b5816a184405a860d027641c21b3c03324c504ee05a86110ad612f40ad826302760d9c153836c86cf1a0ca2690b121e104ee131813b016a056c30684bd1d6a11746ba83cb079a1a3c1b3869d1d065154a26836d0d0e09746b985d51c6a2a7a4bbc96708f225da741d2bd1d06065275acec9211512f605a815b0c1a04ec1e583cd04c61a3c75a8fc31fda370ca2a856b0ada12f4303869d1caa1a0c1b09035114e3e640288ef903293e6611991671e72046c99b4ef99df205da25ecdc3026a106c25e4eb582b6098c845920d019a035c95e84c726f939563478eb106d9156e906855f04ba09ac8a642439ce20d2205ac077048609b405a855a8ad346447cc8462816b090c1368367016a15a43094243816a090c30785690ab72ad497e8a868487098c907824321e10a162309470848704ec1e5868f1f5a1714121836d0d0a19fc1a6834f1d69090e7d685c506ce02d409d83cb0d62098c12192250f7a4a9494e922d08e2140428682af030a1702121c05b02760d8c7d6855b06ce02d41e586b104c610d423284d3094e12b40c585c51caa0a1430f824305820abc8029087211250ea142c31123060a141264e558b8a4d0c72a8e529f5b0d9c309455b86ce1a3c7d686132162118422c8e3306da156c6f9520f84c643c41b393250c2548369e5836c86cf098c304836721e1422ea2a855e86cf18141b3860920e301dc55a8a8725fe2b1a6bdc5cb26ca4a4c311436786ce2ad4304921a86cf04ec03b83cd156a111c2258a9f24fe29d205acac1016a09b41b38d7a9f3311a433d93569d834c2c8dc90b69af7093c5308ab510b62a1a1b3c13b016a0974135826d06ce093c5a784471af538d62569221286a46eca024d7b8ada41c25a7d14d0abd2cd62338dc31cd6174495140b5816a2b022a8c233105d02d609d83cb016a15441b6868f0cfe1a1434188a7095a2a7a2a8c5511581235e46b84e08aa3056c098813b016a346c1e583cd028e055c2898b350dea020447f844726ae2b7c3078550966b04ec05a8b3504c60f341e5815b02ae051c6bd8d1b0a260abc7388e53169e00cc40e8ade80f700f403d4d7ba0ce35ec57a8319183d2cd6304815b0c0a2cd247fc8ff09c52d3e66c83490222138a05ac0b5158125364a58a6115263b0455d40b58276098c1e683cb129a183c304894b14c22a4c55d8479169e0db4341834d069e0ed472980d301c6423405a81a5121d2d3e098815b169d25364a68ac0897b41d45bc441b897a3e047cc841a929b25341b6834f069a1a0c33f868504c604ec1e5868f1d6a38d231fd0a114ae18fc2af8e6b00a226f4845900521db05dc0ca4e359c6a2b1a75ac60522a64d0c8ee8e5300a2395673882ae9c6b298455a86a1101e4c741f8844b1a43520451c494d958204ec1b1868f129a18142e291530d3a3ba24a6c13100ee056c4a64a35a5f247442be450b9a4643b47c843f59cde0aba1d1c34f1d363bc469080b301a206b209dc3a30276054c70082232419052e07383f482770e8c09d814a887f013475a413b958204ec2e88e550c3910ce2ff867f0dcd04ee1d1813b029743ac0a5413b874604ec51a8033087e10cc285861104c604d421e920e8a173fdc71a4433827610cc2858609090d10ce1d1813b087a28d41318433026a483e9398b78886704ec219920f264b09b48a9520f827617e62fc8612946b024c21d814a82770e8c9aa9325241e0e8c09d8a350c12008a51ac60f27e2513c51a8469006600c421c8af704ca51ac8889296a7e33b2477f938b82964d662e89357a4923672992c3a3241e4c949aac663124d4c961d18093029612ac011860904c61b8449352738af616042869438a41f49cc307920f07463da437381530d0a1a0c2b68463088a341c31552a3a54a039c729529d81a60354328527384c60e8c37386831fee483c1a6813b1c6a43c209dc2630dc204ea931c5d11c6948b61878348a0e32ad48388ac6a4370034563520fa4360e8c308809302961824907521b8746) (ReplayFast.packedGroup 6 0xf2c1dd83690e7618ec95385cb0d2e0bd4813926d00a638cc21d85ff0a930a7446943bb802e098c8fc8135097a053c1afc5cb0d2e18ec14d8cb886af12d47f942598b2e39220bcc6410c39058e8cc86c4829f005c8fc84bd28d21a7c309801704c647e409a90df07964c940a7845708be0eea0a7c01704ca098c8fc8135264a111c30690df0796053c02d816306d221d41a6834f268639ac9128627219205e41e58265268a4f4a0bcc31d0d42202440787c107e2196c021416384c6005c8fc81350b8a4c9486f84bd07961a3c154835f27a640cc77482bf1f62491c91286b72429053ea3b8016808715345414017829e181402180171581010e0a7826d02c6010c1cf922b02f2179c6898ec90b8e0e840a380088403232402991b9015e136c06a886c82f3053c306814f04da010c1cf922b002e058c1a58699274a051c22b805b19e646d434785e10d321a1c2a491eb1a363ab40044163802e2b0400b814f04da010c1cf922b28461ac41a586991c4e058c306931507d64ca49ae8a9882c7010c1a5814f0d1e1a64889826d073e48ac02d8017236a1194347911327f22a6200bc14f04da010c1cf922b069646d4131868f20aa4c942e2860d00b601ec6798457002e19f434c81471ece0a1c12682c102c605e41c98db7153d058e14382af200a1db40bd8392802f016c34381211ece0a1c40b824d0a92090c00b811126bd01ee136839f24564c9402d815b028e347c39488488087010c864814e8087098c09a814f264a058c22f905508ae38cc91881471ece08d41dd86b1076e09b467985c51df2183425e85d70d3e1a3c1ab8571031606240bd85ab27c60c9c100861f0c3a419c26984d7055e170412186c101d62ebc0f28d0100f6335c042804304b21d4c379870100ea359488f8d6c99af38246f58dad0e12333203dc07b00860964379870100ea35c203dce2919ae3894247807a84031ac432186bd0d7e08042e050898a9a26e27d8c45927b9058e1db81629eff4894677c627153601dc6778a66994b189c03b8659194939867318e60975f312403b8c4f091e2eba652ca8f0bda2ada193d113064d305e36986850cfe229c21a9223096e3ec4072917082c7053c1368263026a4c9482a8163050a15741b642b1896e3ec47bf4163829e09b41318135264a12f468f90b302c60db402d88491cd60b0c321922482c7098c09a814f04da4c9468f9343216618342e2868f0d0a19fc8ee805b00a239a415781771ce242240ca414f829e181c89d8ca5076e305c0b1868f0696056c915869904ba0ac454c4c17876e32940b18c16a2f74ea4074514d8a0e4ab289dc163158144769e091d11b6d422e8a1861e9c37119c6e18e6b24c5296e8e8911c82c7058c6528a5b029e0edc845863322762a7c291826b04ba098c39091d11b6e386c5a7513b852a296a845cca5076e296c135829521162bd430f91338cf63b0a845cca514b609ac1db82950a46058c12e8091217a0e4c0b98b4f153d39161a58399226639127b3c51326ae002252dc163076e1a3c131814f194a0d2c91591b50742051c52d8a9e9b0336042d18f1b281d1ca623890bd1cde1ca41c94a5b8e42144c52d867d1fe612d42598009050e09341608db7072605e40ba8bc9055d36de43c8e9f0af91c8639090b084972bd40488513277200220b1c14f194a0d2c1db868f0d324b1c125825d04d6058c14a8ec28497053c1db8ca524561a648b592c70c5e3c3c1a582630d1e0e840ad814715ea058c2388fab049600cc700854899b3042c1574ca5829e12f41318135258e1b4431783b719b2056ca2a8c0b0dce0db412e826b1b6e157c8458f670b3a3292845c26b258e350c6e18b4e99b3053c25e8263026a0edc34f8cd9029e098c09a869f096312f412e82630d1e12c27b3c6d10c5e14ac2938f671e4219ec8b5917b0d893d9e94990bd01c6166c3c244b18c5e1b446db8ea71fc208147b3867b24c63c84258929301c644ec85e876a9fc314ac2b84f67840a495c8eb4ea7986615c2700d2c7194212cc2cb8bc919bf4e040744cd99c021b44317826317e6007c0178033069a174c57a836d0c3a11c40c4818b055e336433785711b52138c6198f630b812fce3178bf306da055c0c5814715ea11c466f82c297e719fc3418bf29c8b0d2c1ca826324561db440b4e278d320fa41458394969f09748e88e451ae5296e8e982871c4e093240bc3990e5305e415741638a2600244bf861d0c46190c161414fa4360d2c1db868f14b6053c34d88170b961a1c0ad919528a9053e0b1824f1d4e053c5608a5b0a7e4b3c0b1826b04ba053c90d83b71ece0d2c131901727ba1ca42568f7924422bdc8e5867b07320e5c1458e9e8e532d3c29f90170e51053e90d8699076e296c7b3834b0d1e053c0b1824f04ba3f847534e55a8aa3c747ee90c31ca93f8629f93f5056224164828ff285634b3c9fa923b21863ac20b1c3b72436296c0ad922a829f053c9138162829f058c90d8699076e296c967834b04d645340a7908b1ece14fc80b82b108cd058e90d83b714b60d2c131922b1fc2058c0a786b10d324af48a6d2cf2299489e1278ea694b7486c2918a5a9f8714349524e3591da29d260bd2170fbe2abc2ed8a81049e305c9134d8994f624eca208a6294b7486c1a583b704c61a3c6c4869b051e296c607881703f6172c3438fc32782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c25e86110d9e1a448f4837106f2424c391859706da3bb41a78da902ae2324069908f28350db605a860f0d1e097413591d10baa38cc343434f816a0ee425e837100f6098c057861106f21c8c849836d13be0d3a1bccd4923d10dc605784bd04c602d430891e90b1a2a62057c07b015e47e49ac80b50d2a0d2c1dc860f0d1e0d8c1d085691d920dac915814702f6364c7b3436b852a3b0c6b943638ada02d21b0c56f016902be05a84bd0d9e3bb405742438a3619742d440af816a12f4367868f0d6a02d425e86910c2201ec1dc868f0ade346c05786850d060d8c1b08ef1114e01fc2568242815f12f405a83b90ade15b434886cf0c22183c03d82630d1e02bc135920a815f15a40578ec11c4902be05788fe837f35f426f40b5802e2afc05a8ff700f602d41db92a2816b156c0df86d11dda02d21a6c6d10c5e4b1ca04947e84eb464413a8009059f25fc8e0926e84eb00cc1438201049902d600b81bf00f602d40a741bf8c2601ec00b82cf029e2afc2d5857082cf117c2f341538da22ebc67b8162816b350c55f407b80f60edc05a807b079a1a3c1bc815282c31d843264153802e2afc03d8ff700f60edc373834d0d060f347b481bf02ce05842318571076a054a132c86f1d51054e1a6868302a60f3487583a314b618aa0dfd0c900f5059e03d83b702ce02d629180b482cf01ec1e6868f22dd058603d83cd076e1a3c70b8161248a46dc13a825d04ca09ac1b583b1206646fa03dc3b7037e02d43e386950c1e0dc41a5868f00f6059c1fa825d04d615bc73991d1120a474a1fac371076e06fc05a87c70d2a0d2c03d816704c63914143828b074205ec88e839682cf02d434a834b04c648ac12e826b052a12c41cc8fdd23963d9203dc3b7037e02d43e3837100f60fd405a86950c220d2c8fc82631c8a0a2c13686811b6e05ec1cb407b8d1e0dc41db81bf016a0d2c3e3869515f247e4307826321a248ac03d824f04ba09ac5d38cf3052a0a9c2588399072a059c8e58e370b12464c2be858522ce1f842ed87dd0f96159454947e180ee19244bd47c7837e156e00b8ac6896347449e08dfe88372cf45aa847915f90fd614a8695069605ec1cc437b889201da1b8c1bf153d0d5e72980e719c909b6143828b1ca501ee1db80b523f201ec915825d04d6156c70d8b34837f09b41db81bf031626cc307807702b6118c2b786111fad06fe0df8e48856f4d742f3808f220506fe0df8f73056d058e368862f02c645aa15bc26d037e0edc77a834d028e055c86f80090d0a0d5c0a741bf837e183c03b83b70c2215bc29989b304da056c231818b11a506fe13681bf00f6056c00b82b6837f053c136814702b6055c1db8263037e18bc96384b115ea092c28990670582380430e42b794e62acc9698a84837f053c136815b04c615c4369858d037e15f433e8874850b419c1fa426d876e005c347828504da0d2c34c8e27074248ac868825d0d621f8455f8611052a4c5476183eb034a3d9445091d284db0a1413183b70e761f84136841b06e2184403b8463056e093c1518aaf28a6177c3f287c7148e0dec55e831f18e10ade1b886cf050a0edc39d8691175e1f84136841b0ade118c03b8611069e01340c78aaf056e11342258b12856f31146158bf917c60adc6344371850a39221a7c2631d061cec1b683710cfe0d341a786b1058e39a4157817722e206542ca908d2101106e29f841b247509b6136923106e21a1433f8683069e1ac42f39075086a12e47c08b4f8a0e1b124efc07f1c651f8654c8285876e1cec131828500f6277c3f08b4f0c223a9a5a7c7e1076e0a14915829504ba0e8434c834b1d8645245a7824b07d6462c04992ac8fc30edc142873b00f648ac1d0834b1c4e4a4c34c868f040a0a5403b8ec30fc1277e1d086990696277c81993f493bf0d2c4ef4285876e0a145f98fb11366118c83b8c0b00fe0a9c1b686850d060d341a78ec514b60022605c3b718163ec430889b30a662fcc1428d4aa0ef0edc7d88bf300ee0a142318611181614cc4d991f7076e1cec7d8869118162fcc03b861106da090c1a6834f00fe1ca43f0caf50c4e2a5c54d87e114cd3ec660582850ae1090e39d826306da0dc433f8683069a1ac41638e2504860aba605c3b7050a15bc6058bf30c25302e39d8c0b09620db25f9c285076e1cec131868f0c1e17149929231182e15c2142c3b70e7615b41428fb10a7e405c967923b1fda370c6b98bf30c253ec61db82850e76277c605856d050a184a4efc73b0d1e0db41b5825d04d61ac47d8872913be40ce34085d108ce157a7d8c67d0cf6157c6e18e6b1dd3188c30e864325250a169929055050a48c2756c1f70cca1daa43ac58d10e9392600b8abe9c5350b421a87bc9c4b034406a937090eb21d49734cf384d6457c235802d169d0b1e149929b058d335e35e920690eb16d443a48db8b260fb2406c6d111b620325d7d07721ba1b1a464c3ed262921d68b8886d83e21b2240bc62f28cd1d4e33d86b70c391ca616190bd01c6039c32187288747341c1d14729a76e1b3221dce6d035a07e436543cb8042007c3218641058612dc31143bb8c3e18842e884b686d306a40fb81f90d91053e00b8a9c80a71ac4a41857c802f005c13191f9026a12f40a785cb0d2e18ec02982991971014e00b826504c647e409a814f0c0a437c25e860700ee) (ReplayFast.packedGroup 6 0x448a267c13522a602c422d869f0ae2133c09a91530162116c345869f0c7d133e05881350b8a454c22d825d05d61ac42678605088e415433382ef269a0af403986a1101e1e9409a818f01021b9c2878723893201da373c4df0b82129c2c980e88ccf1ac419b82dd1e4a1ef41cf84d30b26197610e85c0899f04d435091530162116c345869f0c7e1a7c09a91530162116c2b881350c1a1714154825d0162454c22d82eb0d624154156880f07e218140c884cf0a1e134c6529224899f0bbc15e84cf2332170231fd16f0ae116ce2d9919e84230bf41fd8210899f0bbc15e84df10b2129c365859322f511968598d1f23f61192058c4cf026a454c058862b8d4e20243e084470c53153454345cf832a472c393811a899f133c29f813522a6171412e869f002e02c4345860d0c0a3be434e93f50b9e0484095811b0ad6342c69681f323c225322e7c53f06aa41d415f8ebb09664a748429348899f2a7c058c0b1026a171426791530b9e3c84792864104ba1ef492382ef066e415497782f30d6218a42cb821d24c9173e306813522a602c48598d1f099e173c314c69f016215c22e7c68b22de1b4c2c688750cfa41d489f8052899f04d48a980b1088e1a9c40487c10a9a29e2058c6050b9e04d412e85c50f7e15a4259915308b24154267829901624bbc2cb811b034607dc004937f057e19fc86d82f2899f04d48a984470c1a09742e78629099e3c94313862b09971a8440787a5099518ae350880f07e2196403b92fb0a3629a2267c13522a609742e78569096614fc22c9055057a419c78c84cf055e04e417a808100a6165c07444cf8b9e04d412e905522a611640c882ad0ad23c6415e84470c1a18a435088090f6a1cf429984b3093614fc31f81971a8e014c17a80950c56133c49c462b899e18ac0dc463f823616142cb80e90226025435088090f6a133c35088070f9601dc53690d314c918ae5348207147115a629f85c51b8215a42c091c727e918a6306853f0b8a1efc8a990550d1645bc911858d1eea481c02984b3000e18a4177829925de068c83846298c52432c76645cf8c1a15ac509860d026a09748a98459285a0afc82a91a50b8a1efc00482bd030633bc91284b71ec603941f681a91d721b3212ec60504b9148e10e822d22850976306813522a6111c2e2825d0a46173c32e86668b9f148c350880f07e220243e0813522a6111c12e83cc8a47148c33f8685002e04d42e2868b0b9e0f44453916f095a48b22e7c25d0a461a9c40487c10b9e18fc3158b468b9f097409a91530a46111c2e7863fa446221a2e7c6a7101e0fc440487c10a9a01dc58789b928be2b3212ec5230cfe1a1409a9153088e17143459229114e126c12e83b4897b33941ab80e70492307a12ec68b026a148c342867f0b8a454c453849b2452111c12e86a7101e1e9425e4523826a454c22385c50a46173c333865d0c7d199e35088090f822d2232ec4ad11be4a9494e8501271d18fe2e78523026a454c350880f07e220243e08447079918ae5948d2916050f362a683cc8b9f1a7c2e785230ae1173e00b858987a250da2bacb53167611e457d43cb9a7601da1dbd1530b8a347c85983b70c860f2c161884888671fac90f849b086515a666b92248acb01dc5928b1b1642418a2adc5571be5148e34f81350b8a148c34e93f5153d148e00b813522a61714914868b07a204d48b786a7101e1e9422385c50aae1a1c35a8753093612f625e84cb94e22a9c5478ab720ca297225ec6a7101e0fc440487b500ee34ec69044b1857e199a219c62724490fd635a81d704461b821e6cad316be270c58c945f15fd0ee658b809713810ede79292250586039c99b43b58d4220243da894b134624d453a4245932609121d8c34b05da041417943a38e520b221d0c69901c60fac98a439fa0aa0d2a1bcc3eb27dd0dc62d88d7d07d207021b6c50109fe1b2a1b5c62f0d2e0d8e2e58cb886c318bc125435f88624a240a1434f9ffe410c31d9140859f0b3c35a434b8c86190407442cf806a1ae4125428d8daa0f9477942758daa1a5c31d92a706ba1b1c28283e70b35011671f804484bb1a0c60b915282b7271c04b8b1c829f478c13d8670828f33841038585251e0ffa05ac62f2346187433d815280a7014c79240af8b1a41d4956867d07ce070203dc6d501c603941f392aa80e334c4949401780f6182403d82630d1e051c00b84bd06961a6c1478c0f072a07ec9e083f301ce0c6c8fe8d76802f005c05a814f0ae201ec29f92cf1aed005e12e814f028e01ec29f92cf015e056c39d923b002e0f34a2587f91c2e09642e7843f1fda370c0388f3f02ee15ec0ca859510de0a343238432802f056c00b81470e762afc0a7814700f6181c31f425d8ae202d60a3807b04c61a3c05a834b0d360a3c1ca814f0a460e84761826b1c8a4f0412e91d10ae909ae96b85af099618ec38d40b584c601ec25e8017016a2afc0abc6d30c7640041ae8803057a236a05ac01704c601ec05a84bc828f005c55f807b073e0d7c25e40b590ca2afa057c60500f701ec291807b016a12f4367892680f70d8405780b50772055c8fc869506964e94308860f00f61a3c13583630742051c0bd8399050e0a5468d827521260022135c0b507721a54308834b23f2183c03d868f245609741358d1b1caa4644167836a82af02bc05a860f00f6)) (q (ReplayFast.packedGroup 6 0x19041a593df2362020404f83ab0e51132e00b84cb13d64ba44a244cba2a6111c37d4419950e1a8c40487c1002e4dbc20c441792a227e2167c887059e132c021871b059e005c20b44cb859e005c20c44bda31612c69e1861c88cb18749e186cc859f1a7c1678570879b039c37e42cf809a005c16791531a3e171434583d1217a11943118f2522de40b2167d153002e111c026804307a2119416783cc88cb1a2c91743cd8d42203c1f888090f820f321d3c3c9074e10fe110842888671a04a37855e82bf00740af8e9a870b500c158435784520f249ff404d8c0a01320a6c121275d01360a6804d00860e141ab43b1853245821c2c6d507c61a641b2830f06863f4a1abc04d15810536026804306ae183456083e306ca4f84976814d055d0d5e1d28042856308a4a1e928a850b0e9415783850329085e1179156829b0e9c20f817d11890136302804d00860ec48a9845920aa11847188217074a05341f1869906ca4b34a168397215207f420a414da2a6183410b804d088e1a8440783f1029a126c912862716ee19641428b04829b1a8440787a510122ddc1588564809b010c2e283b122a6116482a84611c62085c345853f0b8618341ab814d009a0d048d792b702aa4fda0a6c53f08b241542308e3111c60afc004814d03424562026c68b008641548a985c5042e0ec423084591c6214fc2e1860d06ae4fd434c83a504da0abc0268cc086af0e949fa86990a7e10cc19a829928220d5a219c3a50d3210cc3f6813921960abc1c7841e88670e941368f5506af342c8e581a5072600bc1ef83568797298455d8a7520ca2aaa1d8c69f042e15c21abd1d30d32394a10bc56b0d16509436f91530086085c19a83a5078e0bd48658428842f1a2ca1285c522a64154021860d0c0a085c1f182cfa7060eda10bcd1f074a09b41ab8e5308ca0cbc02882ae815f0f8c34c915480a71b54609404380a6010c09a868b0e8d010e8a9843300a602bc1e5869f0086085c29f9153079e18347fe90550dc2096416783b11e490b3e29f84590b8a1efc7fe90550d160af415f80090aba374c0d082cf043e453c2c04217879614fc02980af22a6116434f83cf0b8a1efc82a80430d16429c30288e30d3a0afc9fa800902564cfc10b8d0a886718342238043153612f435143cb8086221a029c0af00a6005c4f581350792435c098843f1b3d014e306805322a6111c02186050d46132c40783f10f4a34842e784331336517c52a4053815e1a2c1e4816b002e183402183f922a61a8c22380530fe20f2c3518aab086629d21e5caa70d4620443eb880f0f4a20243da877b06b2011c4ec8b3907962c32029c6a3145e28242198a2280871a2c0218053213204d2029c05300861a2c05783cf22de183434f91530b8a50c42b4860519ca039486b81310b7a480c0d6927b0ab642ca029c043015e0f3c345916f210604d42b49153242a3c9c25886a110121dec00b869f06b604c430285bd079e480c0eb81a1014e1a741738008808702bc02181350d42202400b805302621dec9dd40539d4a01346cf40438086014c2b583b680a72a7c021c56b015e199c350880f07e218340299153088e1a8440487c10c1a010a333c60d158a454c22386a1101e1e943028abb14ea2a4c6fe8a608b9f28e451b8a3d1bfa29122b4c01713e1014e34594250b1a45bc369887525ba19f42878eef00a514562f3946f1e0112f654a843314cd0b3e1e792031cee3a8c0d0819f014e0d2c75d82ce8867203c1f888090f6a10ca202c6a310121dec90c835a879714547168cd30932392c0f0912c876b111c73f40b18d16429a057c0b1015e1fb409c83350c0a238c83382b7877a0aba057c60d015e10140588017056e14cc1da89eb097a15a435388090f820f2c694896287971dec6768b58876b0f2c03b83b50a362cb22b4cb1525d2256225ecafb25d2255215bc0af080a005c15b8419945633ac5ad42b7816210140578017082e16341178ecd1f4e4ab447885f70062008415b441793d620e45a244058c1a10140578abc880b10140578a6e880b02c42b58533079701dc28b83b5877a3232158c7b507950a1628d8b070a2e2cc2057c60d0c0a0a1434f80af0d3a0ac42b885c50d1614fc9fa83b501c63eec60f43b5a38e342a142c0b10dbe181434f80af0d3a18348a985c520aa005c34582851a3e42cc9a182b12106394c1aa846501a6039c197868700a214dc9d98573055e105c2e042b18c1a17140579153050a347c3028356850b181434f91530c1a02bc142868b0d3a171429f88a70936111c1da42858d16171425e855a815f0a1434f80b120aa454c30682b10c0a347c9a1857121661b54232858d015e0ef4117805109663b34157811124c90a1615882850161086e10d8404850b1b547e885690966454c30286671e4a419c1de855d08321b9c142802f0b9d106620c92348ccf1b547e88569096614fc8a985c50d16199c1de86e70aba06542e791cb024e448c08d47299b4a472c0ca46e785560204957841e8ccf1a2c20b840908324cd4202c22b073d0ac61db868b01621b5435a80b122a61834158856b14250ac622c86d5080a0ac47bf425d895a237c952850d01ca4ab2058c25d026a454c22380b108b6133e34f8f9884bb04d42e291530162115c12e87cd20aa1a2c267863f895a237c8e182bf001247442c092210256) (q (ReplayFast.packedGroup 6 0x263a035c6a310121f7c03586fc8bbf16146df45118dfa273a1b7c52b0db600943388845090a0aac46984472111007e00b801e81af4c9c723401f803e035c34690a706de27ac86b81310a210dbe00f80d70d1a0cf4853833b801a45d454f40d7803e23343c080d7067a1a8c19d893d25d229e219dc8090fbe1b541e384ad06de1ad422386770cea177c83a922111be470c1278d910e92105206bc3c7067a0cec54f8e73095a445412783350fda0bb43a480ab057a0afc75091d101ae48840748d851a390cee471833d25e62a7c84c8675078e1b7c83784ad20ea3de482d825d11be470c01780d7224a0cec9c848e3867a0f1c36e92e1153e18ce25686b50cee19d42bd858111be07e43199143281250aa466c01f13d627c419e800d088e27941b7c6d5078e12b435a930b258a19cc33a80a50c460af48ae401f803e0dbc46692db21ae04c4006947d1399233696d833d13322334035436f803e27ac19e86a310121f7c48c806ba42249fa00fc01f25b6435c491813d132d007e1b789eb067a003422386a3102227943eb89e7095a42dc985806b23721a0400f8af686df0cf449392db11c626642d5836f21ad249e19e89eb13e216ac4f24919a4ba279447fc2531331220e2958789895a1e222ded31d088e42dc4a2414f829e0b3c19e8a6a829f005c167814f067a16f452188830d4620443eb8077281a2a822dec56b059e0cf42de4883867a0b3c4a0486387a608ea2dec5bd13d1191636985888b870fa41459333061e0aba2c4d4070d320d2c36293330b224fba19ec0170d4a0cf42c489e086c71a6431d828f06c516265338587801a161c86b4429801a111c86b813124764b6c4e7439d8b9639021bbc58507a6410a19ec6a5067a435c531813d12710cf600b89e0856f3fc44c2427581c60c4c845414f829e0b3c13a839d0c0e0ada0a7c39d059e09d42e1814f06ca189c19e8aa115620ddc535414f859e09d41ce814f056f0ef45508ab10b1229aa0a7c2cf0b860adc13a814e856f0f1c15b414f877a1b54557899d14d625043178097029e2f7a19ed26b155d0ade36a8bab077a218a13ac8ff066a0f1c2e186d5073a246415b828d077a2eac995842900ee0f9c4418645263216142ca931b04ea2c9a15bc69f059e184c47f83350b863e3419e8e6720ce04e415b4919873a1a945344905952a48ec53d48ff91fe01dc6ac907304a6265247fc01711d71a8498e8077089627822e1cd79059e2ad22c4c5190a6632321cec5c3045e0e741f192cd280e16349f0821727b20cbc44880e8873b170c1ce82cf11d615ac2c448eb8b86510c1ce856b10eb23ac4f846e7a5b6268a31bc6e7242d170e2b585c28a231a8c2888b748b870b3c2e18aaf059e18dc43a944300ee4b6c35389af2639170e16786370b8623fa43ac01710ea27aa47fd44310ea23ac5a892e912f523ae96d88e3a1ae270c09e892c8b870ef4a2186971c7218ec2e183e7255e1dac0408d6314ad21d600b8875141a2ccc502487590ea236e50888ed1411220e873931e90eb1a5c31d8451241d218e19a83c70fda3c2c09c88829093042c29b476b86820cbc86080e88dfb4b6c5104637859e1a7c30994430dfa0d0c3b582470c6e1b7c36190bb255e3b7c900476b8dfa0d0c3b585b118011dae3b580df9c42037c29492ae90731b4c77348038a7e405a06bc01d01ad1fe636e90c688831a0422044438a0e110a2e8c5d11b391fc69fa92ca8fd7023c9f547e19aea4c3a3eec45f23350cee066833a8f8f341ca14474780364fa239dc01722ed0bae2e282ea81af035ca1a4035a5f200d20f1c1e319e91ca63698ed08e170a549a846e78fbe1b9c948870a8dfb1a8440487df059e2ad438586a110121f7c94886fc8e1726b498889b68dfb005c373ca0926222802366c3bd2669199e115841e8c571c2c47845cf9232218a2e1c63b10050dae1b584711cf116f64a092e914f912be96a84af1f5916264bd8a2725d22d422b3c44b00ed159669b848d1f91156e5888b4a899742ac4bf44618a1e4b72167c6050099027e33d8ec32205013604f804d0996010c16788a10a2a1a6454c845908c24b3c7188e4f22064fd2265c2cf22a6171402190550d321a2c1db804d809a221a167c2cf1581106636986c5239a1702026c09f0832010c026860d04462a6424bc5af27063b341f491cc8833013456043b788c2116471885570d0d0b3e8a984470c1a1a8c40787a51bdd04ce2c584b3240d01368a99055013e0134021868b044604cc8b79407079e15ac1db8d1f216616bc9c1858d1d9a190c320834b006a042c88c83ab27d23ddc1574133a2a615ac315409f809a183420c86a710221f5c04f8a6f148e2af455294411289027e02181330d32027c02680170d1641548a985c508c21164718868727ea38f471482bf040a16249164133859e2cdc00b8043059e18341b986a7100e1f2c40783f10f4a20243bd89eb16d625f45c58b0b171e11e40998517092e159c47591150cc207a474243cba34a48ea167c41922a6013435188110fae203c3d2844707960b3a20cc56b013d0b3e58f8b6515b22c04a06896c813f013402184190996027c3068b450d462d644b08b13159e1c6c4088b4d0fae510204fc04d0996005c02182cf083218348a990550d161a9c40887d713c6435c53c8a83147624ec0988d89280e1a649c185af2446) (ReplayFast.packedGroup 6 0x1e269ac878890eb094c6a8486b80aa46e2422d0a1230a13823ffcd251bae3df47ce939f1f4505660a48159234a1ddc71893848ff7096c9c247eda442237c8e18f791a5a07e420a478b8d3208123c0c59501d11dae0b993a28e9b0a3c607472187c64f84a0390e9048d1c1e11593d88dcf14c40518db48b130afc01a44978446499c0a283cf015a074c37e92bf0d321b4c37385891c4e125c736931486e3501c34c83708dfb14b4052833727551b9e33c907c8db70faca04415f814e057a329c07f070918de72f87750729163e00d802d08d23b22288cd7d01d24bbc05293aa8853038c0728652880b05d4a0b43f78d1a14fc8498cdb234a4c021f9c17326f61d340ca43858156056422e805e8657115401284ab0ff509d6004827510f24dea15ac6d10c5e4ae48b586c503fe502210cc3eb281d072e1f991e6813302449b5406d803e072c05683cf059a01b402981af06724a5c52c83ef04321954332866b054a0a9c6488c6b17762f7463e83090072026210cc1cb00da007c19c9297049e36c415a41cb80a604d403681cb0d4620243ef801f043212b433288df0d0219d42c0866b039248449854219802e0fda0a9c67d0d02054a09dc219044e04ea132c2ab1ac9072e0e5806d003e088c0298017026a1b6c96e82650d4220242b585d726b21e241c242658db64ae441c859106620d320e5c887003e0554029813519aa01b434f860703961a7413280170a2109963468721095a14fc6f888a7206a342a0e5c6d1257218bc963807706620aac15493fb0852129c26b826480a30144234413b8d62072c26f8093094e04ea04ac2bf149901b604a856b003e0cac04a8053026a175c9798637015a0f3c16681af080a177c2c786e517ba01b45dd4637843216ec70284a71ea64bbc318c2bd0aa5163e26f84e303ae12ac56f44298e0e136a212c4df0c3a188c0518414865702540298135003e175c212856b095a4bcc9ac87890a4a14b42c385cb241a4764195858f2721109604a856b00ee005c212434f9f86187204ac01700a6007c0d7869f069e1b8404a82cd015a41f42028bdd00da177c5dd4095812a0d3e0298135003e1a7c2eb842902aa18c41e780ad0c2607549538d47069d18c60298135241a161a289c68d0a7e12b44638f792442068428988df0d7a229a214c053026a007c34f85d71a3610a41e780ad0c2618ec7ff92a71d76009415e84a70f8e05140a880088bbf063c0c592668853175c03b80530d3e04d444284258d4e2024986842925b6282a202c191031a499a1fbc6a712322022029c01700a500d66e98034856308fc02c835512fd014e35188090fbe4844158805307ee0ac466e801e87ef14fc54f438594424a444d14383a29e2d3a029c01f00a60ac219dc0ff01ee35b2158c2b1110d0cae25688df06424e449524321895a067c2bf42b1803e0cec1148321070602b49258fc1070a07e419582b08707007c20283830b1a0fda1c1d2d504521b7c1e48383264e308c2928424880b1b7c1e486b520f619cc6c3838507ef16442c9876b23424abc05182b0870b4b541c193270a4a391a190d44306410cae11480ad1f8207e496a832b0aee154c8d08313037d0c86560833b06421a9c4049291003e1b7c85f8385003e1b7c83d922113310c8600f86df217e1a8440783f106420e161c281ff07ee0c4c18d861e8643007c36f833b20f642fc202822907920e0c99392210a1e149450f83210cb20c7431391a10c3e1874208902703a5101600f833b04522f6c29592d5068630048d08f1b01461da219dc01f06761b542028335087f0f241de843e880b1a9c40488eb0d4a4a444ca433b94ea0cec31b8ac50d4e20443eb880f07e220243da82cd07f210141ec90e5221647d490f84f903c20bfc07d88ad0ffd10162028aaa8b7b20443eb880f07e220243da91f51171161e2eb9444880b510c31b4385a3b60aa48d0435786ae0e140d6436f87ce0f9436e8ecf1b5619ec318433b9ee2007a0a9c1531e4101ae3b58246803f005c2de84050676007c09a833d00d60dbc2c390d70d4620443eb813d14f201dc2b588bf1529161e00f8a3e86df1a8c40887d721ae04f409885ab0b0e003422390b706de24122c3c00d088e49fc51d406b80d62a6c20290d700d6161c9ad45bd867601ac00f8135067a251c49e85ab0d46203c1f885bd0a1e24fc32c86270bbe42d2202c01f067604d419e892f13ca1a8c40887d70b56003422389e713ba42dc1b7c20724110cee00f8135067a27c486b833b2431025637389f080d70cf400f8135012a0824035836f152a1a8c40888130fae1e4420281471279101600f8135067a082451f436f8da221ac518852b0f0a202c95c4095953e007c1b7833d026a12b435188090e7a101429f92071ef2065c0fc91bb09be0254525894b23de2aaa202c40513e118ce85b84df015611a21b7c01f067a04d40358a9f03474b6429586db095a18cc85b84df00ae029417482e50ce24a3443e81a3228501ae035836f0dfa1a8c00f833d026a0824409879110221f5c4e48925028e269237ec01f026a0cf4035836f04124b6c35188110f161f5c4f98a19028e24c2214c6a710124c344dc436f80d6007c1b783d1279d0dbe035833d003e04d43038c33085218bc03b86a110121f041b74429986601dc96d800d089a282a035c01f026a0cf443a806b0852)))) (q (q (ReplayFast.packedGroup 6 0x88414281f5035e023487484e50a1202cc79a92831dad02ce19a83bd00e608840ca8151068202cc03e86ff0f263e4c260936683cb01f4382874b077a06bc1fc820b15a2076c75f807d0e0a1d2c0d783f915a20564380870d04420ef40398195050a07d41a0808f038a43a478d85091e0e07946dd8db3000a0a646d341e58072026c2628f0882b301f4382874b0e021c341de80730442065414281f5035e0d0419783f923b600642cf85090a1a05640f281c5044a2b440ef8daf1e224a1c7894225844a079c76b834f9db24a1c6d1422580e60a643ff4159877a006419782850682476c110859f0a1a1424272807d0e0a1d2c380870d0dfe1e4c039819503ea06bc1fc820b02b2071418282251f3e3e747d08dd70862131424e43059f6a378401c92851f6d089603183090f6247946ee4159835e0fe41de8019065e0a141a091db0442167c286850903ea089414c8158850b01cc0fa8221077a0f240d7833506820cbc1fc80e503b207fc0fc81fd0032108c3a3841d0166136c8c6826d00fa1c143a5820b1f1e0fe403e87050e96082c37f86ef0e06018c1978343050a3b5c7638ed91daa447c7d491171db90a161fc807d0e0a1d2c10586ff0e6e4a0c7964225844a09b607a80f91f2d089603e87050e061d2c1058f8f060a1c2476b8a311da907d611083bd0792024c28290e903fe476c00c84231042381c2b8415982b203d407c8f8282b3018c03e87050e061d2c1058f7d1f063ca44d78f84827303d407c8ed88197023c06d82250a7101360fa93ad0f0e015c3fd860f20aa0154026800908b215c2026c6050c1e415402a83b102e60d4c01881f5275a1e1c02b8605066a09a43fd8f8d0c1e415485987bf02b20134097876b019604e414241f58c1e171482a8055074a183430281f504da0d9ca08825f06a23abc16083a706a23abc12f85c520aa0d3c02683b18bde15c2026c04d16f10d3e160834f12490e9e8748cde869f0c441a7857083eb415402a83a506ca07d410d88b886cf0e9430686050b8a24d472983df1ce205fc20f4217801238c46c94055842e0f7c1f180170ade510c02a90550056006c13b92d501b6024c04893fb232e4b640a788aa80ab08bca21821707c20f7c1f186df074a01541d883a727f6103c2b585c10a1a168c78d80810226152c306836711062e9c7f182848a97465c32892931379103e9fd850101d20204298929d1af626f21d8c0550ade085c1f0834321d20ec488c84fd244a184c34d85cb12110ec610b83e107c6103c54f4055845e085c1f083df07c61b7c1d283b1278e21c41c48391071a05cc42485c1030214142d18573055e03a42a5805502252126438821707220f841d8822f074a4f1c1c4897f02e60e342b783df07c6505427d8d7d10920abc12794211b0521c610b83e1076208bc1d286df074e510c1ef83e3002e21c427d8d7d2212020429881950ad64e9c9279369096e15f4340906d125521c62e085050b4603a4256808102263f8c0ca43b1842e0f841f190e909662a7a10bc6df074a4f6c699822f042e0d0c19783b10e4221c40ba90e9118a4fec8848950918b446428685c08763024404983b10c4521c61d288c51d664bac136445f91d626320b5c3c90d1605aa054c45f22a602a2139ce39280e49c4074426184e609840044117822e21c251bca5100e928c6034808b09de1c624e8c2fb1b29269e4e88207134d28be02981349457023404984de918f1a34463839c927312b477f893892ab4eb422b86050b8a470c46f84ad12aa097415e89ad1c09288e06980d107d92886247903880bf521402f4a198d32168a509cf9701f208dc05e8f9b060e362c2f48281142343dc37f913892db07c40f988b285e70af4179448189024f9c4b64a0d92fe23c2505d0a90a692826069919c940b0c3423a41ef81d207bc0f891e694033834666848d1c1527fe7068ccd091e38424fcc06300d235a24efc4f909ee41324ecce9119c612347474825904a3a024e7d1111d6d27260e486b4938f348c2d98dd493870f3c34486ab0d69270601e90fc8acb15947e349af810e447a4d6c5010ca1264e19a8269252d263e017801d04ed25b628485c08fa34c5c00443b78ae20edc3708ffc876f0edc2b8416182c22ee2251c51b0fa1017e02f85e688ff11fc25147bf8d021efc71e41cba6c6072a4b0c77705dd125e34c860504d21a2c2f386830dfa501c36984971c4e03a46be84db23d616446a286c492b311e44ff49558d1617143e6863e876f1a6434585e1076d2536344894c8a2b116c28a49518a0a17024a6c6cf20f9252e37380e8887b463c2368485087a15ea4a2c46d1c9a362c26d49398b8a454c2568ee8926b09b4a0f8e5285230a448e8493180aa326a497c6050bdd24b60ce82ce925709b414f45ef8b8a116c0ce8d1304de38f478e832b2349140e2f786588803140c20044338bc210ca440c53f0b8a4fd440188811c61249e13b8f6d1985249625993fa80bf017c881492388ae117c71848eb938204f449548e3814a044a057c3c7015d235e46b8532919b2f4c73182d51cf922e61b283e311724f641a541f5a59a4f841f18365212e07d42cd48bfa7c2166c96648b98b2e4b321a7c34f240d1fee1a887fa8b17162c25292ac881f1b7c207903121d107d68ef81f4910b0d44143823f256a4de243ec4ab1dfd1e9e22587a72621) (ReplayFast.packedGroup 6 0x9a42f3833508ae48a43078605059a0054244812d03fe07c41e9829905520aac18e85710982170426c81db157208ec577412d802a032c08e922505520ca419a82692452025400b92ef011e00a404693af09be01843008da510810056065829905520cd413485e708ae48a43e6860f0d1603948b68015025a0e6434c876c825b039406d8329066a04b200ac0e501b6032c14c82a904d20ca419a92290c1e1a2c00a812d825a052a00ac7cd04d2179c22b833522da039406d83292452025434583911abe090400a81bf0ae10476194860d0c0a04748c182dd242904e69d78194823b09a40658337065248a4307860d0c0a1a2c08e839f117a036c096c57122de0ba40df411d81960ca430686050d16039432687bd05ba1ad2065c33705320aa413485e70652115c91487cd0c1e1834302868b0126134c35a82dd0196307c30f834b023a04b409c86bd0cba15c2096c80b1e3604b209cced3107215c208ec3eb1c62213a065c60d0c0a032c28388bc81971a2c13485e70d6a0b7430284d301260ca419a845724521f34065867f1a0a002408e869d02e60e4c7998e9f025b17042b8411d81260ca419a811d0d9638ec282859725dd047633e86c100c203940fb912a81971a2c13486b501260ca419a860d0c0a032c98a86c50a0a07fc97740cb8bce135c04984570f9a032c68783ef03f648e2065c5e70126032c49190f081970e5487840958d1641f40658139025a499c1e79397023e025404780ad0d160474130845725663bfc4bf884324f50476306812d24ce0f3c9cb811f012a047494b830b079e04b49cb808f24ce047c28a8139012a02b4345819f221e15e40df881c827304b41e79397011e19f40658269252e0c2c09c819f02b2129497741599c0a39742bd41398c1a032c1e7812d272e499c08f8095023b06b406880e5108638142dc811c825b06240964095827217143e6905504c20254004413988ae21f2096c1590c1a04e41e780ad03aa07b40f2905502b218342e287cd0d161ad44c9860f0dc218fc74d927b025a1a1c35b8753260e129c43741e5842a087c0f2818904d20f3c05681d509be293494b9087094a4f54a0041e58c1e07d42ef81e483eb09a4a2b41e58446183468d821f132602b40f283b711ad07964c981350446183468d81e5042a02b426082cd03ea293494b830b0fee0a643028ab91dca076e0ed8d710b6638520edcf150b66076a0fac0ad079e17941308e8b2719079622b85c72711076e70685eb1bd5074609a8abe82b31a2c1e79172827302b401980310042115ca358d1511ad047629d8e04819709a452640c781ea4602062c5e508c502ce2bb8f6280fb13fc9f240198aae11a2002c8cd1cc1000611083bd06820cbc1a1800500fa00041518299055624a472b8f6f1a46284c7bd400185560d0c1978341077a088403e80b306860d040008d991e3640bc203400186860cbc1a083bd0442001403e81af07f2006427285090a1a031403180f5018e077c105912d0e8a00043ec83090175031e06280190a1208841de8343065e0d04002807d144240f2062c3bd1aca006428483f9077a07d428680c701fa06bc0ef90e10e8a27e46b88d6b018a4792063c221077a0d0c197834100fa35b2062c30706120a646a04019877a08841e484230032476c70386d90ae102ee82b8d71091e413a002c221077a0d041978343000a01f603e91db211d01f60ff8ecb25aa032a002c07d000a08841de82ab1a4501f600283bd00fa0aac6b480b39b3202ca03ec07d000a07d41de81af06820cbc1a183f9017604747d480c50f3a1e7c3a590e3018e43840ef8264823b0aac6b885eb053234fa062c1ff06860cbc1a083bd03ea01f405d8431000a06bc1fc8fa90f3a1e7c3a590e3018a031c87081dd0556047467e40c79ada415c14b82a11fd64cf47e540c586e603148708d6d20ae0a5c87f8fea818b0dcc06281dd05060aac67e838d1a7d02ee11080bb0bd23ea43cc87ab018e3c6c0468768818f02ec28684ef086208841e480190846193c8ca9391232e12740fc84c1083a074495040bba4c2462c00c40b383ea08841de83c9066a0d04197850921d207fc0fc81fd08461d1c20e918d1b2d01f600281f5077a46b2002c1f504420ef40d78341065e0fe40398285016609b403e87050e9604e410581df03b602ec7ad903b011e469c78d850920a64124002811d071a3fa205dc3bd04420a14136807d0e0a1d2c1fc81af027202ec10580c703b6077c37f879321ee02cc19a84a10b4a01cc1de811d06e605042d0850920723d64642838d072205a47d58fe7228e402a09cc3bd044207d47ca83bd04420a14136807d0e021c340d78139250e05640f2850d21d202346ea41e584420ef47cd4159835e0ef4110828504da01f4380870d02724a1c0ac8f931baa142404690e882b308841de800505323dea08ec11d1b3d04e61de82211f2d02ce142807303ea08841de81af032a02cc07a80ed01f204e47d98ddf011a07148748f370a1214347d78fb70862056439c879882b311ec14c8f82816708841de8073032a0a140fa81af068201f4380870d02b20794059808f038a43a478d83050a123e5411292871f2d08966ed800505323742059c1e500fa1c0438686ff03ea08840d780b3044a0d4c47e834e86a73cdc9438dbc844b08841de8f948167079403e86ff0e6e)) (q (ReplayFast.packedGroup 6 0x16342948d531d5a084631591bc8417387470f85eb1bd907f61dc8097140d07ee7fa905f0bd641720face0d209227e47c9904d2016406481f84f103c247520f9c6c926721a1a0f2c18d07563a220edc85f106507562988eda837f164c7878f22834325944ad81a1113906e69e28357034f19f425740b3834e02ca04fc095013d06d649c82c4823f01544f540dd823e03720d8c52d21b106b678786d10ce21b6c99941a192d611e44ab40218066008413b41979e2a35c20c2cf5302b31634228831b0381052e28686c31cb504fe3748ee30ee104be9f68598825b181c8c741158c0e11b2084c6071c9903c624880768187130423140bb841a43bc14140a7815a4c2c02784ad11be3aec31086810d0619d433d82bd1ef2056475882f4813f09a4167406f8c4e4fea027c1a10a8e3de2025c3cf05ea0bb40538588808f183c00a85c5157e09a40ce8605002a171c24285e10b92171433d86830c1e09a404a860d002e1304166868b0bae15c435a94431d9204d41b983ab0d4e18dc24b880f00461e940238b0b16b6013c14c829d05161c2c46988290aca02ac28785b10b7635f4881850b03b210140ba811501f61d5403789df009501be01e844f0931012e14c829d10520bfc38588d309aa09a42b2804b226a3a14763404f8cf61a0c8a4809f073202ac0fd8d0e809709a416685d705320a746ab8d4f0aca0be41594047a08e40447e7904f0472012c21682570e9e1d5c87b8795228e114c7f7829d257500563078269012a1834302868b0f9a48a42f38457002a026435a83c7025a013c17582e500de04d47188eaf0012045435a83c7026a136405284d705ca362c04c8447002e13042b886a7075605cc407880710261e943e5879101e217042c280bb00e60a740c58ec307261a641e9813f01863f3c82790531d32404411c8047019701a4045835e81872c2c24c80c3104a195c1fe841681872e348698b6c817705cc1d585a50132130416682af032a0a2c97681210a221a641c781d90176032c0618fd520c200f4825905721fa4072078c3ab031e0874a0c82ae80df09a4027868b0d6a48a4175860f157d013e09682690bce181434580150d6a362c1e3809908ae48a4307860d002e1304177814b00de013c156818d032204244aa8135036203c426985b10af619f40c240f189be03c42e04109809e005c307868b04d2179c00a86b5025a052c1568191012a063417786051b1602642239229098204249bb85b10362368435382bd101214443e085930c51042602782ad04d2179c302868b002a1ad46c5801700de183c1e3812d0296060c6808191012a063437e85a50132111c914860d09820b342eb85c10a1e134c08480e303b204bc3ee9225022a189c0da819728ca06b40dc8ab91522418c52f41b98d4e2024407873d0f820fc42a68a4f093229440dc8575092506e62d9865f0c9606fc711807503721bfc1088793028638620dac2ef20ce0b340d886a710121f040da854d037f254c4ae8e22836b372c92f81b5121e33242d98a51046e095c3a786f30dc61c042188fe51c0506c61668ab9270e497c48785b308362f4c09e8959142d04be1779067078e0b3409a81850596193455c93870d3a00bc3658e6d24be243c66485b30bd62f4c6e681b11bc10426177809920d603a415e831512e60612027c60504d20054177806f20ce0abc039814b025a1a2c2f386b5078e026422b84472452183c04a860d021204bc0c28955057e0af40278511043a170428784d3254a0da46d293870d4e202440787c10f4a1264a054185830a0c4c9e683ee830b04d43648b90825f181413482ef20ce0abc1e380990bce115c30780950d1604bc4aa858d21e104be37e812f02fb41ac20a93b6825f4ddc0f98593025e426c8d4412fa56a013c8d4410982961bf43028269002a0bbc0379067055e04b434585e70d6a026422b92290f9a183c04a867d0cfe1a7408481bf030a08740be80e905760c5400486cb025e16340d441bf85de02640df80e9057a0c54365858d0b6236820dfc073088e20e42878723035b1e8c3d287c1101e1a9c2a68a8482131a741e3906b0212104457288390316134c91281351b4a4e1a037c14b04d20054177812d0bce18143458d8b013248a404a860d059a0eac37e806f053a063c0c0818b07260a7c835841103fe0fac9bd8da50b8215f43ee897c80df0eac2d2801709820abc4fc81bf0eea01bc8808189024206b40ec89c7071e134c00381d5010a16cc6b88d570fde35b20eacdfb042238220dfc3ab055e101403741ad8c8a4a920a5c26924522072096c68b04d2179c00a80992452183c04a860501ce04b4177814b0e1606b499d85710d6a039407383c707da0bbc165802f013235f42c58db510b225cc19341ad81ca039c2b88d7d0b1636d41d592350b81052e2539165244904b6134868b0d6a48a417580e50c1e02542b8858b153104763dc8a2c8197355c6a78d651a6e1d9469140bb8176355c6b282111a4502ee79e80cb011202ec82590571f96270480e40bb8a4227e405d848f0fde4062065d00f2016123c585401584d248a430783290196005406d80e50ae21a2c0df82e90d690056065811d244a005445092ee802b181413485e708ae122434586b505d20054065811d244a0a6415482ab066a183c30284c1059a076c55c940f02690056065811d244a) (q (ReplayFast.packedGroup 6 0x4b5c71c81851e5e16346e981af28f6191c369835d24b204e4903857f0af607dc8ff867701d244646be83731d46041c085848121ba010c2318077051e079462b88291402276417d804103ea1c94804848d1a9d010e3028004802b001430280150b1a001436992590d2e04e402193530afd010e00281891d9a01dc0c6818b25ae04e42c686d306ba005409a8007002e51ec3238697097617a42d290a1204e17dc02186770d0a15e450684c11afa1ad40ec805f035e09040a8909d146a08d4144850b1052315c32582fb041a43bc140405f826a0f4416693870a1628040d985b31a21010e002858d0da6496434b813926a63dd200ac00528f6191c2c686d306ba38e425d85e925ae16941b9940704e603ac00a80430b7635f4085871b00ee06bc2b58463031a05ec0a8805f0af64284285882925da315c71782fb03c202ea02fc291053d010e2c686d3000a496471c947b25ae4f7c7664015821a044476640078c1200162b7801502063b340c3858d000a038c0038fa70c9a0c8412b4007800a040c7668187027216346198bdb03e2067c10f4005802a040c76692d703aa010c96b801502063b34091856b0272163403081290cfa1a642bd8f75024a184c88c801700be001c0ca82a50536179c813850f088e134c3a8814f01d62ae400281a112ad00160a782ef000a06e422f894f023a27dc66281fd063e1c246f44005829e0bbc5e9800502b60ee425f89aa8253040c76692d7030e056407481070452163403080432446005488c92ad000e12d409482f105de1acc34385470eed04a6369801702720f4410b86b480c3040c766818700c1010e00a81031d9a061c96b858d1dfa010c030c67b0ac608a2021c0150b1a4b5c77e81230206374c0d78ecd223216940309383038205dc33e867f0af6001c81381d7079e184c021819500bf0a9c08587510bcd010e8138193054a0a6c12685e71cd6017c3a88037008603ac09489a1198a27dc38a88531f0d04a64d089f7198a1c244298f6a80c300542c692d71dfa048c0818ecd2232061c09c86d30d7e0c6c07491ed0216041c3598dd30c2607940ca81f302521514a1082ae802b1634369813908a219f42bd867b02063b340c392d7002a374c39480610c1a49943a884a9034d01862c686d30d9604e4228867d1eea07dc0918103002a018418b82f70b5e4a042b59269024a15ec236867b1772005c76685a500ee07440eb83cf0c3e04d455c81c70bee126c28788f106f600840fd821d13ee0894105806501de3ef40e19024844b3e2c7de8dd8843b26d438789d283a31634228867d1eea15ec3398ecd030e13540e4821c802b040c2c686d30d9616bc09c84510cfa3dd493481f70af619ec5dc8ecd034a00c400a861f11e2071e5ed8612802b04e439481030b1a114433d8673002e3b340c386d30c1a499400a86e482b7056c4b541878b1a13ec2808c7e824715bc00b81c703a216ac2c681391942048c2b58ebd030e0eca0e8c1c702063b342c686d3044a2f6c29282290cfa3dd40e886cb03ee493a0e8c1031d9a08942c68525002e071c0c58123239e095c18c856b031a0742114c1590c9a1142112c1c702063b3411484510a0208946a942299d9a163433e857b002e084447842258206163436986c902b211440fb87eb0c9908462b59368838f1b4c108867d1eea071c402421d82721ca46c6421182063b342c6815908a214041088f7524a2071c3f5916f0dae085e345861284231b4c33b8211038e1ad2108c6d30a8a1634364812302724b5c1088a23031a05440bd8216842316342bf845102060564766850103e2106425686d324c907c609c858d18662f6c6a941d1830e0aba081c103270616bc2c6940725ae088c8a693de820704e42c686d302061a444b69170820704e40818c3303a1070e0f484f50ac223bc4724103838616344598102838707c409c91510b1a2ee4081c1030c2506e64a7811d0f1a117a081c58d0da6040c40586cb061e18342c68223043a4ab428381c30c99040e09c858d0da6040c2bf857b03da19f48b8410382721634369810308a21b2c33e8f7524d23c949588223002e1b4c0738f39006212e41129436802b00541e841038c1a4b5c283800703723d4c1088103002e04e434586d30d6a4b8c1e84211a5ae16343d4873128da3dd20e1c22d043a0e7a0dcc5070da60564321867d1eea06e4a188f390062011c25c41b982b219f47ba8017027250dc0e183d0834f50842f34139845e06e4a21858d0da63b340d3813928f6173c36583e7255e06949938531005e084485e8f2504c904e60d38ecd03721634369826101a24c9c09c835d0422354a09ccecd04c2098c2c693272642069c068810b0452488c966826d0d1615ac12383bd0d7e1a1c2a38763027109b61308ecd0a6209962b7861284c308a40dc9443255e091a12bc58d0b562f6c3264229834e3b340dc858d25ae19a40889119184601ec2d58536834f3b342c686d3045246840e086cb061e04440d34229a5ae0f941e481b90da616341f391ed1d9a510c9578111031a446a0dcd4430b1a4b3436980e701aa03941148ecd09f614941b6850103724ab2114c6d301ca0354073858d04524ab428383830d9619cc2044241835e1b4c2c6938720fe201482d925102b235f48a2423b812e145c988844b0f6e134211cd229059d089602383d0843f) (ReplayFast.packedGroup 6 0x211c005880902b2227c3da808b010a223c1068007099a222492080ad095a111c270400b90fe0e9443f8847010602bc1b9880f07e202e400580bf018202140fe91cb043a36b40b687330ef20cd41918dfa843b0cd404180af03fa0f1c04580891eaa4bd40d481a50a8e0894116821f0cae406c8038049043908b632a808b01121cd4083900d113e15ec15e84ff0b3d08960d2802f0352151c8e381010caa022c04482251912403482982e30be63cc40a7861704b908960d281a90a8e471c8e586550112012410e8c65202217cc94e902d12410876080865505c60c4410e421f8202022c0448659201e414431382e3009208760a78dbf113d07f61e38655010e022c04280891eb63d146e2831105be3d847a892f50cae1cd47ae415982b2226204ac68b012a509444491f5000d0566026889e8203223c0fe887f0202056445488af23e2081c3a187410fb61e3c1ff83d326e622ca0acc159115d04060808830842f18344514101915207f4106810083ff18344704101915e270c041808701121a4436782171a1a08740ff88b317721d84221821f0dd63d340808a230e623cac11291891e9608a62d38006844b1bac04380890c5e1cd43e98f4b1e86169c45a8851063e241a080c3eb0201087e30c8bae8203020c0748373010e02243758f451ebe0404082838106fe1fca0ffc21d042e34344e186cf0d221a240438089043e07fc23a8f47045a0894114422d8112021c7a386eb22d618549b087d31e563d0c1fd887e8453005c265808701121bac04182290b2e34ac9b080a31e5603a41878f4307f622ea114cd452156427a112c3ad1e8907fe0438089043a270c10b821f0dd608948c48f4b0d863d3c0ff8d0d0d9e1a4400b80830b3608a47b280a301d2064c1868f430cae246a114c4410d12021c044868704520df47a242298112021c7a790ab24f23cec349889b08da17ac7a44225842e270c10e821f0d8602240438f4f0c3e021c04485cb113611b47a485eb1e760a6c7a2421f9a1a1b3c3488689175e186423a81ff1ff23eaa10ec2170d9e1a444e18689043a2ebc30c8bb908ea05a47d5421d842e08746a38085011222cc3b081f707da0eb46fb42178d9e270c34482171392022c04386ad1eb5087636786891391085e36786910d12022c04280891bf2372c5d78217116611d40b48477114d085e042808b011237e46e59269075a383a106c88f000a22ba0fec8af115207f4105c01710b907f60fe8831010e02142b6888b027a06ec39f854f111507f634486d520f107ee97081d483eb1a940f2806d132a007c0fa806d145e0f3c74e81d11b0a33720e8c5430a7e15040e88139001107d603b92ff0d4a01b453140a180960af405085970f0107ce223801483cb005c96d89f125b607920f8c6591ac216a20f2c01713ca005c0f289dd03ca001c353880f07e20034223801713d607c440887d703e627b465092c70b0a165c2ca85a90a1e2f2440b41f393f641a20f8c017059a42dc6a189dd185e27b20f2c6a3002e014c1b28627000e4b6c0f289ed101e0fc44f586590a1e487c006844713ca42dc4f041e580a64b6c00b926b13d50756048809301b2036c6c741d18066174c0e841c38122070a0e8c2bf0387187c9b686228383034c89841b988d2015c17a41b5890a121c0198eb483671bb476941a7803e2ad20d0c0051531067e369859310da20e20c9cedb01d21b1c1868670830f0c3c50241858eb64e84459415f80ba1cea0adc82d059d05660028006825f12b40979220803310dc00c41418b9a11fa09cc3cf02bd04a631e917c824714346c0411da2b61892086c03d2269040e34084bc81d719f423240bb8b8a40ca03cccc708cd011e1348047059d01861f58fb880bf45ac60c82b480871a8c404880f0ede0fc416b807919d1005629f923b261649fc0e28f78800f001c00a8aa9002e44544f34007849e010453d8007002a2aa416786a710121f042a68aab154a111c0da8a9480830054554801713ce001c55285c5105a08e2003c01713ce005455490d7002e2a844f38041002a2aa40038043127e04f453d868d0d422024948899b00be29048538aaa80bf2a8400a8aa9002e001c02089e7008624fc09e813100be111c482405f94aa2a8400b89e70082005455480070086017c49f813d14f604c454486a110124a444cd8d7506e6225455280611546172c3fd93f3003a117405583f70356371a030c6a1101e1fa43d288090fbe11e42f690630bba17c4715849480bf010c49f813d14f604c454486a110261e4440787e91aea2254101840322520c741e99115049e0eac02f845d1c622f145518479031e40ac2f8405fa4aa157a021d0d70262010c52092db0d4e266c4098791105a2f32021c1411555010602080151551010652a8a691ab22a8200ac60f1542295400b89e7002a11342b68a7a802b17643f3877f16ba266c555894d0ada24fc2aa8a7a800f29540368d5914d1001600281390b1a1b4c1ae8007026a00541354007800e1634369800506ba2afa00ac015000a51ec323858d0da6496471c869702724b5c6e98f2f030a01043428f7524a247fc074837d0712042c0ca4041802a001434b92d71c72061479781390b1a0104021837109aa3a22021c041000a3cbc00a947b0c8e1634369835d24b238e434b92d71aa628340fb86b323d9010600a80050d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x366a008c6d50d2e00ac22d844701be1a6490a8dcf020605ac306867b0002005c03580d10b2620e403d80110d96143c2ce8af70c4e00bc1de86cd0356440418e86a11b4a202440787c107e2197c2a6896280d700ac06f86990daa48546e7810302920db403541498d321b542e0859100d5040e36a83e507ce1b04a2840df80561a7c03c80df07ca1afc7929293058a0b3a06fc02b00f200040a480df059e01c410d8f2481bf052406f802b00f2183433d81030bce3ba449884a71069040e015869f0205052603c867b029200ac00082cf00e238a467882a5083d0526015867b0d3e0ef420f8cf10207116c2b840df82d600aa03cc001153100ae00080790d46203c1f883650c4e00ac1f183c900021b541d28a531822108418e865b11f502161d088be810732fc0dc405580aa4c52015c0830056000435183e3259a0d9431a8fd9101e189c2fd83f1282222fc1238721063a0a8c046814f1b6a143c32f891c8057000434f8613068600ac0418f55117d020e000807980a62a5a015c343288608bc12380df0d7e07f2000c00505a6165c0158001259e01e410f8edb077a020a03cc005000e0b4c0a4836500a61a8440887d70056000496780850b0a16a42878817155d000601582d30b0a001400080071aaa1a8410188111e821f5c36187a10b510006000802b002e01e4317897880f300ac00282d30b2e16542c283650572001c35088110fae16a42878eea8057000400b802b00f24b3c0ed407985a616540b2802b02620004169814900f205340819093029a16542cb90e90daa0ef45d5808104560b8c359841f05be06520a6c3e30e0d040e0a4800100a6053c12782da80f30b4c2cb859501d23b3c874814900f20b8c16883bd083e0a2c1754079802e000401581310292053c127802100f20b5c1b2864312f101e603c923a8057000416985970b2a052400b82d9029e093c01590e902ca2e9c010898f04ee0534081834b06ca0b5a081c3bd0daa2eac040822b0d66044c20f932f0d823f140818059032909de00082d3002e052416c814f0b2a00ac0b2898f0eb6008472c897882cb0ef436a83c726562eac3608d348057000416c814f05a616540a48005002e00ac00d8029005a023404980cd259e09dc0b2853908d63e34579805311a10b66000801705b2023c04892cf251a25e216cc2d30b2e165487483bd05c60b6402983e306ca4bb420f82eb82fe0e4a171c3bd0b2a165c87486d5095a0b8c1158ecf0696102a171c6d524b6107c1f286c327f50b7e36080171f4a05dc99c802f131e1a1c2fa85d485b3052400b90d713d1000616986d5000210fa169c6d505b20b4c16f83c917550b7e16f92f90daa3b3c72386cb0cfa09641a542df8966481495442d98daa0b4c16c86c907ce13a40a7824f02924b3402982db802e022216cc2d3002e052433e9221029e093c96682d780a60222169d2cd02920b460298aae8293052400288868563005c4bc4149a59e14fc34586d5002e24b416885e5247606340c481491fe6366c1f383e31c86046c36082b085a31a2c83c41ad8cde19940d642c5833a15c2030c6d12666018433842bb886608e2159c3af1d850a8696783ca852f038c07383e50c7234ba0b3c167059d0a360ef84ed01fa0f742138256829b0a3431d9293200104fe345814c8017002c09f40c78016031a086c00b02190a4600590fc8513002c998419b8016066a142c00b1dc50a0e00585b68503002c89a426d80163462135c00b2681099600586f884c7002c77d426180161c5a12ec00b0e31095e005871c8483002c40d423580162062116c00b0ecd08960058814843f143436191c8843b224c00342179eb23d5c2468d10841b117471e420ba53a008c4d685010ea24ec20ffc18d11a507f6361880c837707dc0fc88b282bb005c50e897116860566676813d106d047e2b68a7902034bf403b40c196824ba44b740bfa22a287a05cc6d3008d02c606980d51bc902be00b89e4815309a44964095859e02a40ae8238811739d416882d31f7d022688a89e8810b16542cb833281070d1c333400b8202485c10580830016227c41d824f010a226422d9152810b002c04187df2422227c00a888e8107040488a800b1112022442381010f6a227c041808b010a093c0a781d12486339c08040898ede227c080808501120e6c05f8899049e171411c40879206053a005c88b015e002c0588889111e227c0458085095a005c42e8087015a46cc94b400b80160254060400b81721dbc44f800b02020214044884703ca0e6c16c801710c2219c4f6852b0f110306423876f0016021404482d903fe1f2444f40b98ede227c00580850112215446782d911e624446a18916815f02bc26080b90163093c05840b981720402058c77b002e0d6442e40af8f6a02bc445400b82021a8c43f800b042e228c44c810100a6227c93588ae815f022c042923e810f1cf4043808501810256423876f010a02241eb400b90fe04040058053015e02540588898812b04040298917002e21cc08f80af10121ed404a88090ef61cf40808087010a20c41ac81bb049e08e4445411f8b8a247a060c1bb106102fe042808905b502be44f80af108d02e61678898815f20243b78089010a0b6c127810100a6226408088090b8a08e42f38447247a222a005c10110fe056400581e525b6005c08f400b90fe) (ReplayFast.packedGroup 6 0x30120f5c0f70b0a19cc35786c50a021a34008807703d6041c29b84d91fca1bfc87b821f203e123462d41eb83421acc17a81eb05aa2f645ea8be505f608dc0f084f5048107ae34489d683cf1a243468b9b03bf16c42b841ab83562e4a0edc29b177506ae0f381db0bd203140ef82010436212c2d285b1032a0a6c0d5822701ee3f9437f870521ee1d2c80f8c5f183a31640f5914a844f06846368c2118aa0dd4604421f834231cc80f8c5c84371a2434685bb0ae108060c48131034208042fe81ab1ac508060d08077031a26f4100848d190908060d0821b18e6080464c421b8342086c6368c2118f6302427b83090449086e0318fe50dfe08046498c29194e13dc14242018d161a34347846322b6136488081af1fca1c04386803d22c62f848e28bd483fb06846398c95185a3f7c5f241df80ee079c01e81db018a068433c8bc5030605fc6b189bd03fa32142468c9318de329c61481df052107f635786730d8e1a2c33a868d0cee118c8ad84d30e4e18742bd8b7483cf076c06281a10d161a3461e8c4105fa01dc0fe8c47091a310c23184d309b2312c5eb84ef03ce30140bf87b103be306a0f3c1a1187a0bf40f387b083fb068461e80f70bfa358c61d81830e1230120edc68b0d12184a0d5c1a1031a060c5d08bf117de2fd441f8bec818b0a940ed8c8117761a2c346868f018a32fc26081ab004207c616685b283b72eec01f81db1922068463586890d1a0a5462b81f1214215c464485b10b7613cc6478c2503c2066a0f8c68b0cea19cc34488d883b706c45dd8c850373123403b41b18d161a242fc41ab990213645ee41a185522e5a0cfc4c10a3d067627987b082fb2ec45e185eb17a105ae645848f1909059e196863082cb05543e3410384de097c9df942080df1b64344806f20f224ea037c60f14f601dc28d86910782223400b89e314f22a0436c8a7d0206265c129823b0efa298c3ea87fd095a07c432c83e500dd040e95483c72625037e0808a8081831b44317916b02c61b141868313102e468c50484ad19f102e613781668163081c89483771aa90286350880f000e29ac1f880a080231a7c0088570814729ac050cab122162674558831f1485021e1e782ed01420bd2008c087017200441e792bf000a501c0588273018202e4369801128625112043c00101721b4c008943101821a7c06b81570c25004605c8005000201ec008807701461a8c40480df0206021c0b2930d1395059600080050d461b4c96d8ff115b5040e3698005002e059206fc001000a028c35186d301bd021e00280d700021a8c88a824f22a6111c4cc88070f96203c3d2800500ee1b4c7f8886515aa2b74869808720c5028e06080051535004600b800513ca040c0ad868b280e02e4002807b11f22a642e28645044e028c0d8892300220c9a0b2c2b713e5040e00b80050291030605c807b02061a8c40480c11e1e501c03d91050c1a001400b83cf218a3792081d1050da6001400080d70c5e45ac96381030d8a0eec2c98a2302f9030600280c111223c3ca03807b220a183405c80051afe3d4c07481bf029a059437d8d5d16dd059640b878b020a1acc991414d9e1e501c002834d0dcd030635188130f223c3ca03807b220a183405c8005000228ec06092d900be252c6bf40c18fbe2d0403b9311161d02e636980010172005c06083d12429030600b8005029a030450d414d81721a8c4048017000a24620a4c0d113ca23fc54b41038da618bc2959127033e0d140c940df80f628ec7f889b881b3005c06840b9802e001406c81a125e602e437e864481b3053c12780d1a22a279205cc0b9003e005c0028a1b003e0014060407b80f201ec00280ae810f1614230407b810e036403d87cf01a101ee34c8079000a036403d806d152d01ee06c80790da619cc03d907d105a053a03dc0df01b2021c03c8005222a1a8440487c100f6094c47689b081bf056c06cc0790d22001454e40d18d32034406bc0010269034603c800516e5021e03c800514f1021628d8076809720443eb83d90b0a146440783f110121dec2de910b06b2021c834831d049e012c4ce407b96122c8a03cc6910ae101c612282c680d700ac4cf4047808e0aba02acab304a627ba023c471005739d40458de31bf5000601586d5008e0002008d39b24f6379a000c06b005601540b58001002201e42e380710bc60ac4100804480e30674158401180d6004401586d507c61834302807100f64c5203cc055005605ac035801105621a2c00b8239008a097c09085591be901c6035802b00021b54306808480d700ac026801700022794015806b02d6171411c8001127a1a8c404877b000233b453c406b8056097c02a935900564154038942700aa00ac2e28ee9094e4154008888701ae00ac000801107463c943618593073e08c403540718056004400086d507463c9403886c300d616d46844071802200ac02a868b0b8a005c3438355024248cc77484a720aa1a7c72393270ae10156008802b0d16000436a8017059e015403c85c51dd224dc265823f074650b202ac02b00e218141f1860d00221b5402a807b81b21c82038c079000200ac167807100221a2c00b85c51dd250b402684ca802301e4008802b059e01ec035825f0d7e42f4792407b845e037a008c0df045e1a6436a80df005648546e7867b020600442f3806b854a)) (q (ReplayFast.packedGroup 6 0x1060208a3f000e2a7454c86a310261e4440887d700e224f40a38a9e80e32a6c0208a3f000e24f4103808300ee01c454e860f152d020e08f820700ee146c29e8a9c80e3146c29e406f930a079450d4041808201a60348a9c808301043088a9a808315bc003856f00ee01041d48a9f27c24b341b283e3212e1614313841f063a090a020c06900822a72034c001153d01062b780170082047c3078a1a8083047c020806900de182c0ac897480df047c020815912dd01a608f80690c1e2d82034c11f00d2180c54b4069953e15b40ae800b0ada1b64348807100ee001c08f80410782128c2c288b30ec20f9c307896f11ea2dbc461882b049e0e9a020c56d1682182c5a3806f153d00fe1b9801f1486002c034801101060dcc09a803f003e1a8c6ad88130f2220443eb80890a5601040a389408113005c40b833907a100fe9e4803e81070dcc0a7824f002e007c044403f86e6007c01f8aad06e604d488a824f029e007c0349253152d01a61b981a6807f0dcc3518017003e289c4998a25026a00fc0588006807f1a5c09a81570da6181c4c38ff113d900f608585b1211d002e5cb82ad0015009e085850125ed003e0e293688017002c01f868d0d12031c5e18077001e2f0424581df1795003e005800f220e2e92007c68b0d1a118c00580c7178601a40d08bb7001e1abc013803d09b2015c8098671179611a405e9015018a2eb45e384e703422edc01f800f0caa19d404192491766188c192814b0ef20a245df4083807e003c32a81a10d660b343a482ed045a076420a403d80161a2c3468463098206845db800f0caa2e7c01e8bd105fe1d6480a8bac807b2e7c345868d08c613040d08bb7001e1954359866509be10d465f8083175a1d6417d82f9176200f45d940278c0e003a005c00b004e0272063c00f025a00fa04ec00f03421abc8b48670804f031c005c077007e161434586890d1a002c0138491091a112465585b1216a156a013c0770d161a342318026801701dc01f86890d1a002c04e8491091a077c655409d80ee1a34013c03f0d12077c0d5400b89820684345868d0d1e002c639802709b22f942d982cd05aa43cc62340278d1a1a242b8800f03421abc338868d0d16163c03b803f0b6a30b40138ca9086a404c56f8cbf02262f945fd809d1e3606dc0fe40278b4a32ac00781a118e603dc345868d0982195424d84e7212a4b0c3dd842b0e3d002e345868d0b1e018c03b803f001e0684357848f109614ac2da912702124b0c659842b09de002c0138c4c801700cc61881a118ea00fc00786550d161a3c7b688e300163c6c64b4027834231d426080271fc9042661881a118ea00fc345868d086a404c56f8cbf17ce044c5ff8c4d1e3606dc8978c96818f0424007403f8d1a1a2c01f868902d6003c7f08462807f05ac0d88191033a05f400781a102de212c01f8c21030603dc3328c03186e07a417f84f9054a043460d403f8cca00fc03b848d0a56076c0f080f50a621694031811519620bfc27c818d021a031c5fd8c47035e06dc4858be4822b00fc0cd84f909e2045465b419b83c2066c0f382ff053631820f3c1e101ea0a020edc1e101ea06843328c7b09f20a040d09023053631520b7c6890d1a3f840b781db09f213c46538c9d08da18b447341db832230a40ed8665194d076e0f081a118de03dc17f810d054a310a0b7c191185207840d08c6f00c6326433284f5194e0a0c3978183181a15840c6816f17ed06760d8817d02d6003c0ce8183182906760c88c3503ba068463c866519760bfc07b8077033a328c01f848d050232bc2798115196906760d08c7905fe1a2c346846309a6136465a819d17d506c60be816b001e1a2c3468077109614ac2948463190212346428607090d05f65e7910702d62e94344868d0ae206c45e1856102fa2eea0d8c68d001e1a242b8852b0d16118c5e0837b00ee143c2378dc882fb2f0c27a806903422edc007868b0d1a14ac2dd846317522f040f0842d0cca2f44141879b08fa0a6c0be416b801e0684357867100ee45a40ed816b0d5e1a2434681b083b71abc344868d177606c62b881910b8106ae64c8c9f091e2f02062c2fb03b62ec205ec1a1205203fc5db400f80ee2e4c0078b9903560314345868d0922123c0d88c5b18ba118c8019137017a13045ec8c3b18c20bfc32b87588363123c24881b1054a32043469137190906c60d582fb0922031400781a10d161a241578613036202746219003017a46340c18bd718a6314460284ed03d21ec20d8c5e9034240a4508901e835706845ca40c585362e5a04eca15189900f630c809c801f1a2c3448613001e079c2c28b93043603140d085e9035630fc6128c6b1ac6324401e80f503c20bfc4ef82808357086c0d0829b030606ac61e8c2118f6315460484f9204608920d5c06301ee06ac60d8c531876078427c8283227a09aa0d5c1ab09f22e720d5c0f70356307460181e904d906ae07b81e104da318460382ff0449003e00781ab018a0684280917f137a1a2434685710756068435993bd07dd003e0f385850ce61abc3628b93043601dc0d580c503421a2c35986890d1a184c0d885fb0bd218ec4de800f18e6308462a848d09ea03d40f08c6f0602118c63184d905ea4372007c5850ce61abc362863b0bd2086c07b81eb1836311c61d81e109ea0bec00785610306) (q (ReplayFast.packedGroup 6 0x4402683cf025e025482a85c50c1a181405c825f1ca638f407180e719ba168401a8ce4809b01b455a80010d3e183437080448097032c0088095002e5172000c04b000201b4094804d156904a60008ac080bf005c0a4404b803e0046008804b02661a8c40487c100be04a4974809f0a9a111c9d6897c809704a409a882d009504d600881330c1a2b140088133026a01345604135826a00445254135802222b44d183730d46203c40983f10f2233a4834877319f60c241464133802204be0368ab4825300442b4412380da2dc206ec15b13e1032e0368aae812b025496782ba815b14fc00640838a7e150434081c303a101b603b86a310121f7c988806d067a1a8c40487df015a05f41e7806d1d3a29bc0e88082815b017c03686a31012004465e8a7480db1a8c40487c100ee1fd4056806d01ba1f7c54090d702625122056c06d1531029e7648f1c80db3f6c06e80a700da05f409186a310121dec34f88770ca61fec2eb8d75019638f405640cb8ad6346a056c1390c25029e091812900da05f434f8011025e293405682bf0756029c0a281511506032ca35412f80da04bc1d58011150e032e287807701ba1a8c40787a510121dec260817d059a113441d84930932003412a82510b6612b409980cb026e0d6a099d04109b2383a097c01102fa175c54f9093095a18ca055c4ad0019026604c84ad095604cc8d280ab09ae3c72091c07700da05f42eb83390c0e02640c883ab025e14ac08181a3103e04cc94a852301560b942b58bdb0ba2048c2348548825f01b4094817d0d3e15c41d583390132064494b86070ff604d41c28e3d025e4694693832a825f38f46ba800902e64dec0ca823303da04bc0d4413587560a7403f80810316060478b8e3d1aea09d41c9413385ea1ac49ba412982fa0f1c09a817d078e0cd417682bd00da1d2400081fb1eaa03a40948586815b499c11083cf015a0cfc09940dd802e03744f541919e1e1a6415a40dd802e27c435188090fbe00442ec81f30019013e027800c814f05f403687fb0d46203c1f888090fbe175c34f8655014e0d8c30940a78caa05f406280ad079e1a7c0ea86e10bb6093c94b927d05e60c7432d86610c4e143c0538025260a3d4c0eb81d300b603720c1c57b001905f60c1817d03ca01a42b44183a5b605f600b86a310121f7c3bd89a30022260c006853f0bb2333c1ad416f8a7e4b3c34c8513095a48847bc83d11b82472c8e38fd107561aec1cb416782ce138a0b5c52f0102234a0b3c6f511a505963a4814e82bf4e1c022415d931604f44df41578c1226ca005c00b02bd053600590a48297002c46041478016221209cc00b073904d600592128267002c1fa412d8016356a090c00b0409047e0058af8822b002c20641138016429a02cc00b00b1042e005910e8213002c93b4103801648ba07bc00b1d6103ce00582e681af002c7d540c780163eea062c00b20f902fe0059360817b002c8c840b180160482057c00b19b5028600586e4813b002c079406f801619aa029c00b2225011600586b4807f002c343401f803e0a9c025401f803e01bc86a892f003e01bc0298045013a00fc2b580a1108a13f467f40a1803e01bc0298045031a2ef403b801f00de014c022818d190e116c2468c82813b116c03b90b9214207fa037c04b003e17942b5803f0a66027400f8135009601dc03782a511a5027601f8533003e01dc00683bd11a6181421e40538096007c029905502aa39ec081801f0bca012a037cb7d1351012e025805381ae2b02025c01f0b8a08e48a984470022133a01fc60d003f005c025803f00ee007c098803f00da012c00886a310121dec1ad88da803f07d400f82230022014c9338e3500bf0044543405380da356435188090022278494889b68097012c01f806903e9012e0068053026a00fc00f81f50a7e494409992cf0d4e2024005801f026a27c494889a320fa0f3c88a824f25de3f3417a82bd28c100fe0298a43146602740378053156a005c02f86a110261e44404877b007e02840d78135133a2ac400389e9112e49d4535804b00190286981899c813b01bc029803f156a017c09a8077059a1a8440787a5013a4b1c1b5815319ba111c5458007155a4194006851314d50276029806f00be2ad409a803f059a003496785130141022631781cc80df2ad4034c0050019017e0088ab480a7014c0008ab480831c340cf400d8082003408f8a968087183c53e40418c1e0036021860d152e2a740208043153e0044981801700d200344d292db13e5003603b8a9d001a01040218a9f00224c0c368860d002e1a8c40487df2622017c0378a0313b621a4a038c39037e16440a686990325017e03b8a9d0d4620243ef931110261e44006804100862a7c008930325b621344c889cd13623c3c34c805e801b2a741b98077011201b4006844b14cd0226021860d152d01c605683cf02ce3a1c0b24043953202bc54e804325b6010454f80711332002c00883cf253204e48b781f50d461fec4048e3d0fbe020e9088cdc8087010c54b4071849e2a7488a824f153a010c00b86a3101e4b9450d4043802e01a454e804313e620b454e8041012a01c2021ca9d0082027c00b8a9f002202541278083008644544c2408380822a7404a824f017d010602080830ade2a72041c0710ad60102038c011153d0106020861100e1) (ReplayFast.packedGroup 6 0x1431780950672205c03480a31412058c33d861d093601dc3068001014a23dc03740a5800a028c03b860d0002181c04587a70051028e36880c5041102862af818b031a0aba04fc0050c0e419c3688f210cf6174c163409d9412104a04cc4b3001902460d78090812b1b740a6400180022aca048c00102bd015600080548117000455c408780022a42041c001149101c60008b1680df000458e406d80022cba02fc00113dd01360008ac6809700045c14029800229ca00fc001134100560008ac280230004542400980022522002cabf00030014306801100520134002801f002a000400b83ab009601c40088029009a053c02f845d08aa012c004801f07561a8c40787a500ee01b41478287010e46943e8405f802200a4026814f003e0eac03b8005002a000400b806f051e251402f816680df0044014804d029e012c00f83ab00ee001400a82af0c0e19bc4a2816680970044014804d029e007c1d5807f03160604037855f0096029a037c181002200a4026814f003e0eac03f818b1aea15ac0418e310e9a005437a8073001201bc351880f0f4a01dc000806d088e12544bb8da5134e005401486f50022013400f8001053a0aac1c9839900561a6443d4083801201bc014800100da20f445b8207120100260c78011005201340028015003e0eac0008017001201c6157866d07a20112004c0050c0e0044014804d029e007c1d5801500e2117464d884508aa1a8c40787a500ee000400b806d050e0a2c14c8087234a15ac10680090a5e27fc1e882c3025a022c4ea4071805201340a7800500e2181c4a24071805201340a78011000a3b2400f83ab00ee0054000816b02ce131c293818901c607bc2af406f8022007c1d58c2680bf0f44037404d8022007c026860d0009013635188090ef6093c00a8011002e01b4006835901064f5a002c011003e00a40088005009a435422d8d13001a424c1e5404d80be00040368005002a004400b812f02de2aba002c06d009a01c402f80051569017e00a805e80e30134014814f049e005c04a80dc809b00a40a7824f002a004400b8007009a036406e92df28b61a64440401580220054014814f04d2099c12d809100e201b400a8029029e09a454b4095800a0342048c029002a053c13480ca80e3200c23382a0802b0054134824f0d4620243bd835900da00d600b89e8802b004401a86a3101e1e9403b806d00e2021c3298014810f3b244748a2b076a243200ac011003e005414380910532021a048c01100524694849800c810f004400a80350ad601c434f8613002235d400f82871c7a0a74004852f014a345c04c870a802b004400f83ab00e2005401a86a3101e1e9403b80010d3e02447188087055e184c039818b03020a7c1c983990abe1a6422384990a1e237433881f708521fec3f0408780e200d434f80868123004400f83ab00e200d434f8d7503160abc043c3390c2501c60088035003e1a8c404877b0002005c036828f010e01c40488e311aea0eac098817b03160abc1ad8393063a218c4fa40918ca60042038c0110ca601c2043d195114101c6008801f002a181c147869b075615ac6078ec31a3605ec0c080e11aea0abc9f9824d05ba3f4200ac0350022007c793801508ba115471880710d360a3c00c809d07563b0a038c0350d3e184c008801508ba00d400c855d003e3c9c22a80290d62059419c92d105ea0bb493683ab001206043588011025a007c014806d0cc60a7478b83930c3a397c017907516e100261d5802900020abc14383f3001100563588035002201b40388087025a00545b84087806a5114008801f00e2000434f860706c6021c370407180521ac40b28011002e01c485084db230e01bc27e8d75042214ea038c07100521ac40b28091012a021c3038011003e02bc2af828f1e4e000434f86e10756469410c82af02824bba04ac011003e0a3c34d86810d0a17fc30387f10a02028429d40918022007c0c5855f030241b2038c6b1006a004400f80770d3e2514309806f0756234c14e818b03024f42025c287053d00d605480108053012c0368aaf0022007c014867d0cf61a640388034809f134c91b4035806a1fb402740718022007c014869b00961a7c03881030c2501c60148011003e00d434d804b0d3e01c42dd813b0c2501c633e8011003e1a6c03880950022007c0488034812b00d4025869f038d024633d85b1084a12b42538a1880e34944006404f8096048a014c011015a00d4008809508aa012c00f869f00520f3c74e88c700e2184a014c011003e00d404a845d0052013c04f4029806a012c351880f07e200040368091005222dc42b8a2b15ea143c83486651225027e0a38f66812b00440568cdc810f15ac00840838d32289a025c011006a0254137825f08b6055405340358022007c02580350d32020c04f809520aa171405c825f1c7a00fc7748e31096a0032041c03500d20034008804b0146020c66e8dc3079e3a7400f87fb018a00d412c8129240e165435c92ef0496099c0434129a4da12cc79f92ef05e9028e008801f006a1a6402580a322d60484963862f1e1e02248d583eb0a7e4fec5e48cdd19a249b46a38d3d102d028e01a8011003e012c1b1806d0d46203c3d2807700be14fc66e8447009a2cac5bf8b7b1bfa2d8a026c6a3101e0fc4000806d014500d6008856b0096)))) (q (q (ReplayFast.packedGroup 6 0x2e2413892d30f0606f412985b31745010e0218077010f09c40198097156901de0198099150d010e0028099006601dc5af809900ee00cc59f800101a6021403b8099006600545ab8009010e010a03bc077006a1e0c000860f0066012c080897a80ef000406986d924b6001400a80330096005c06c860f0de215343e287e30f4a037404a8077010a260206ec5d912cd03662aa803481a7000430780330182026453d81011701028e7e384471a6e028c0788e4d1f950346019804b006a02645af813d1301032e74a8e97231e02da051cfc91f8e06e469b4033813200cc051801d150502ee2f0813e814700d40ac80a28067044c0008033010a183c304803501460264034801d009626cc05d8a7d155e2a2c556813d002202543e18ad7195a2ff42c28a6b1ff6493c05240bb800218244d98033010a183c01a809900d2007402580170202037c4cb8a7f14ee094c04a8cad189214cc010886b015632fc27040a38096025c05181011281028e04c804b127501860518060806b000405d860f006903062b780008177040400b809913c502de671809d1d2102be0a18e0e815b021400340998ada000204bc60f0001020e4e7800080c3340c299404da11e463c633404b90020002014d0f518cd007e7fd855121d900563048000800b1844000c04d000a0054057804b003e000200ac5a5009a001400a8029003f09a4162401589820182002c061009a007c22d801500090136041804c81170bf407f8a30810f49043d140838002001404180ab254d020e00e861280c30004026405581c64332019c069000d009605584de803f01340348570802b02ac91285c50c460c5494985e68023153478f8009812a01da000c009010601a4003801d002a000400f80290a320c7c0088c7705523232008c069003a14ca004c6d500120f240224009803a00540148069000e1464000801f000a005c004827b016e2e9c02a8c4e801300040048097003a00540148069000e14642998be88003001400e80690002171430293ad004a08742998483011632b404a8086800300040148069003a001c00a803325a60042019c519015a159c2ec93090fca126c3eb93b50305009604c8178801718242f2805d0d2a002c341856d0179002e2f2802500ba1a5400c800a804b018485882950066096c3bb8f3f004a1744170804509be1b3c10540618bca0a5401980bb06a23cfc34a8685001603044a68061012103062b785e5052a00cc1a88f3f0d2a1a1400580c10aa6137c77b8ffb23760222060c56f0596034c07392c08177179402e8695003200fa05cc53309824e4c08880e703e20d22053c0a71d1d02d69d28249059102ce1bc83928163039406a80db080102be034804c812f007c04b80288153411c0dc904e814f338c0dc8e90814b02ac00640a38c82026403c912080ef124c03b40a188e601da04fc51d00ed02762478076812b11e403b400d8afe0032048c581001902262c1800c80fb15cc006407b8952003203cc595001901c62bb800c80df007498a40618256061202fc01d02c100ce34a82b2803b184400b801d0c1a000402f801f00aa22c200ec01d0da2024200ec03300de007400b926b07a204b200ec6070da201bc019804500c23934037862f00e2022496380330da2011403081ad003a1a04258401d80de00cc0388089003a0464368804500f2018496381ad00d245ac50580771e1e01f408384ff0b7e0274337862f1d76183416686551fe6334430d80b1007e0d841be8037042e4aec2858a0110520bfc9a3401d8da2011403c82e100de01c48b592c70066018404481ad00d20274337862f003a18749e1803f06fa132200ec6d1008a01e4037803300c24b1c0d6806900e2022450586810c3641d400e80bb00d22b2a03cc06f00661b440228061258e06b40348071011245ac50580771e1e01f408384ff0b7e0274337862f0c1a181c79082ef23464e643408295078a02cc03d855f0c9201e42b8407b8d020a94899805880c301c404492c70c5e205c03082dd0a0a468a03cc94308c601dc3568217032e142c75589d880e31a64019406f8c220012036c6ad1f25013e00b80f308d100ce3088069002e027c002860d0c5e4b1c000804f0066350c03686810cf6174c044916b2356165c85e80771792468c40b939d0936143c29a8a23022a0abc387824f124e216c038406d9a8601a4790806d1cde0b0c504881680db18bc30e84b31e42350c963860d00d208f4036916b0f0a03ac03c859717923fb4050406d9e420b04017862f0c3a350c03686c12786031a036c069011201e408d8ca11ee24a7a019c04f000a18bc368806d024219ec790861d00de01ec01992571ec612dc338878501ca4a0203dc069058642f467c878480df01a4600829727fa495a036c005258e18bc034806d0686300414b87f90a4e0d341b786cc80db013c002862f004a4b1c30680690da2005c05a84a700de19c41a283311792058c33d80791e423f4416183d1005e01b421d91791b5208540e7406f809e001405a86d1002e167402283d100db013c002815300d2337403d816319f20222027c005013e01a436880950672205c036806f018219f433d80791e42013c7e882e1014101be0348d3914120fb4505878480db001419c8077102e143c04a860d000218bc03480a31412058c33d861d093601bc387806c80df) (ReplayFast.packedGroup 6 0x1cc04b80991b16118c01a80b709824e5402086ff1c1a1e4c02b84d708d2412421584e70939000e0048113000a026400580551a5a463c0b0908f191a00440728505004635a40268d6b01a2025c23184c102861eb43d787b30e5e43ec389800302f605fc6718d230332147c6888ccd00ae02f402281c9238d000e00480970132118c26080d1000604e409b80bf052a0a646668d370dee355a001c00906e633f487c8d110132118c26080171a46065407e81dd15be4da40b681af038a000c04d8ccc8047002c0918181003e0022008c009000a34b48478c8d1a9a01540749167239205d40fc85ad053a00241b98d711a46359467e8d1109da03f418481e280170024002809900224a740119295005235bc04b802f02f605fc671800b006214ec3288ee1210a319c14582af21ea458402e811c806314041078006801705fc94a80990012044c8bf93390a02319c23180bd0982015c005402fa52a00246b484f5012e001404c837319fa07a42b08171151a1cb439780a10f5600bc8bf902d0a0235ac63380c3093900be00480051aca16b41458299135a19446ab8c8d0a0e022c6b54029801200140c0829d072605448bf401180220a9c0088d6f1ae2025c14a82a31aae00a40048c5705f6019c6b88d6f09f20dcc0bf8d2301f6078413082350f56065c8508d8b090a39346b58d670856033c6464011801200141b98011055634dc6b78d7101a20a6427c8c5700ce08dc183827f0ebe1d74851802f02fe348c0f0825d01fa03bc6468ccd0382037c1748044805f00241b98cfd072643e4186812f1a2100460048373002235c481090591f9e06040c58f0d1d32045c39990e313a2012a008c0970012044c1b980111ade0abc6ab84f905fe00a40bf838b071a348c08f8d6501f607844fc83fb04ae109c1ed4029800a026467e80291ace01b4017848723e602c2017c0091ace07a403284f906e6319c6b48533085a158426081710e5a1cbc3d58711093a33348138d6a805307a403282ff09f200241b98d8b08c635a42b081710e5e1c4412e8ccd09b20cea008c011059a02040c78181001200141b9829d18ae0e4c1838151000e14ec1098c8d1046365404f8085215900460c0800900520a74008402988e20024089829f01ae0e4a013c00902260514063401f853a16b2008cf170c3e2b02005cc8d006a002c04e8d6f041e0324666400ba09a38342d380c88013001408a800b002a007c060809902fe05ec0928097004e00bc93380111ff600243b1812722b600fc861806123760292008c00b012e034400a8011003e030404c8017191a319c8ad87271f8a04a4014815b01ba03845c240298016025c04c80150022007c6468c6722b605dc07280e302fe1c9c7e281290ca200d40148c57018208a49a7402f8016005400880c10132007c2998d4a804f025c01780970016005400880290182026400f8017004e0abc0bb80211ff632fc633402f80160054008801f0182026409f808702ee4e4c8ad8c668053005400581b50182026400f8097005e05dc0718ffb00520a4a017c097036a030404c801f005e456c14981c118cd009e00b8097131e0aba00fc181001500462428487006203940bb400b812e026400581190206007400a80c1004e32347fd81c1002204cc0a0909100c2007c0ca40278182001c013800b0182021400e801713fa2cec5b38bb504e227142aa814912d1009e00580150276025403b4011803a00f4013812a8017002c5b4809902022cfa005c099150e030403b8007000a2b14042800b002101de03b80150182034c0738017144a02640808a0e81cf026408c801d155a0386073827114f62d4c070808510e9039e45292c901c326ec062815e81a700545c2809902022d5a03bc0f300ee03fc0694077802a038404c807701d503860608099003a03ac08080e101ce02146468011088e03d4030c01d0a660464055806081ff026408080ea812b025464340df8222037a06ec0dd010a03fa0b0c0552499056e0038085145104de09b8392806b056c04e803482bf00cc4af40bb8a764e4c66c404fa6d202ec56f401f80b6013a005ca8704e22ad2004c009003d000600580008173002405c415b904e00020abc157000105660c3800082ab06ec0004153918600020a8c0090799053e004887a829b00242a84149929a000202fc05f0001051e4b68000828b00240e541418012232209fc009200904ee4d98000827300241194137801236e209ac00922d904ce00491708263332c000412f801221e2096cd0d000104ae5dc8000825322cc00041238012433a090c4750001046e00483d082331b3c00041158d520002089c6950001040e348800081ff002457140f580122ba2079c009147903ae0048a3a81cf002457540e180122b8206fc009069103760048af081b31ab400040d380122bb2068c6ab0001021e00490ae80ef00240808ae680db2e1c1388b5a8083000407a803b0c1e01d423180410e01012e14e8c5680870004356806d104e06e47c8403580da0002019c0010ade00240008a3b14f6081c3088a830002002432a85a50786021461385511919002600083bf00ee03040198097006a010c02580870011012e019810116d100262a680090f89010e00a803302022e12004c7a50fc617640048085170100d604b80430312063c10180050066012c01a80d11302)) (q (ReplayFast.packedGroup 5 0x24c06680db09ba14ec64684c31196021446a40038002055c00780090016319c001810701aa005400080690106007429980050226018402f8011016a01aa008c00100120fa408984e105de01f4085400f8012002c6338003020e00040348083003a14cc00283e902260a5476180610f2e003c4b0807b09c1003e0048001052a002c6338003020e01a4007809702263b0c087801d0a66005c0108001023200240898017008a138408d807d00e201640e7400f8016319c001801500020354034806100bd000e00a80090016319c002800100d200741bc804d0005002e002818100020024089807f01020a741bc8f17053e0e640968445026900160008009024245a400a800518ce060400f4005800201a408c801d0012044c0e0806100dd000e280812a8003030400a800906e602640028003012e002c0008c8d013a03e40088d8b08c63c14260800f209e0584826802709d607a403a82810dfe0bdc39587930ca205b42838013093a4122007c00300e6025c04c800b000200448ad90f51b16323404e8017004616140148037007600e423480191cd6032c706800f012100a60018009012e002c00080111b16008c64684ed0132118c260809d1e0a03e41b98075221a1bfc7ac87930092127c8244023991a13b4004809d1e0a03e404c8373209a07a40118027221a0a047ac8303029e402a013d15b21ea323404e8073002e00dc01d803908d2006473580b71c1a003c0444023991a13b407c809d001216b481c8295061204347e44011991a03e4078800900e6319c781848722d2463c2729047208a05440f485ad206e0a54184810d01450006005800301a2001472681c11ff646ec4d680010152008c0089027001a01140e491bc8047277c29984c100c601cc05c803901da467c37f87010e061cac386809b035e053402180231e0a413480c81e90505008e00483730372411478185612439004670581b91c19000629984d909a600046d68e0d00123fec8dd8e1303d20dcc0148561122a1eb2000c53309b213047fd81c1001202e42d98001059a009c015400b8012000c0398005013205ec0bf800b1c9a14cc260801109b2134c5648a370dfe1e4c0118029017216cc00082cd008d00a629984c1015d008e7488f9300823832008c00b001200140e089ad0a6613040ba91bb1c9a05fc0bd800300e6010c05393950dfe1c043c9870d0a3e0044011903f1c1a409c2179048804713040dc8e0b204e050c820401189ca277c29d81071c29002e0bf817b000601cc0048113191a03c407c800b18ce3a3c7c88487023e463c9ca84e507164ce4822870318ae099481b400b8006323404e817f02f6) (q (ReplayFast.packedGroup 4 0x4e00880010d86001c001809908c6002400a801d001a0fa4052864c80230004004800d000602648ad90f508c6001408c801d0226005c0908393053a0f549768011032a016c02780c51ecd0046001809908c60004094800d003a051c8488f5f004900360008079000204b40068007800602648ad90f50002046400e800902260554003812d00f2060c09581530d0a00640d28f310296015c062808700d5001e0008155000602648ad81a50002001c001809921ea0464062801103061a0400a8af700bd0046001809908c6000400380ab002a017a003c169000646340388007002a002404c8003087201444fc811300021a0c05e80570296042423184c121ea0014034801d06e6175426f850f010620bc05d819504f20e3409086270c2e0bbc01589c7001e00447488e8d1d263a042778262802306bc0198001003a005c09e815d0a062622007c003001e00446b280411c110046009827d002234da009c0031aae01046fd401184fa3f7c666400f9d1a39945e98e511fbe3a02003c099000201a4038800322b643d40028119003a00240898017007e1d6c0628f6d15ee005400585c300de0e1c00380bb0002007464680851579002e000800903020a7404080b2800b000c047801b005a024c04b801908d204c40444003800201a400e8003011a) (ReplayFast.packedGroup 3 0x6c8097000a0034001800b02f6001c04c8463098200240898001055e0e2c1c680bd00ae05fc6d2800f1ede37544e382d51f1100160048113000e000c04c915b21ea001407b8f3f0d0a0242006c1810015000600081190012044c005941302f60034003800500d200740d98159010603a46468105039e3694056894680170024009829f000e0244002800d0016004c000800900220de4001809922b643d408c81131e7e4cb415781b30329004e0008009002200540038003013243d4231801d02260a741c380bd00a6042402b801302560654848801700fa137a00bc009022600fc04880ab0ba9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34968 : (runProg 6 (evenMask 217) (s34968,get4 s34968 0) p34968).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [54] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6203 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6463 := (m.poolC false [20, 33] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6619 := (m.poolC false [33, 46] [60] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h76 h84 h93 h100 h107 h108 h110 h116 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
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
  have u63 := (R u62 (R u61 (R u57 Z3125 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s34968 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,Z7618,(R u1 Z4 1)⟩,⟨Z754,(R (R Z5362 u63 63) u100 100),Z754,Z754⟩,⟨(R (R Z1631 u28 28) u64 64),(R u61 Z6151 61),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2693 116),Z6985,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R (R (R Z4373 u29 29) u93 93) u100 100),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z940 u20 20),(R (R (R Z5547 u29 29) u53 53) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z6538 u28 28),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u121 Z2961 121),(R Z7118 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4652,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5679 u63 63) u100 100) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6757,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3352,Z7243,Z3352,Z3352⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5055 u63 63),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1373,(R Z5842 u63 63),Z1373,Z1373⟩,⟨(R (R Z2346 u110 110) u125 125),Z6869,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3931,(R Z7696 u28 28),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R Z5396 u45 45) u63 63),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1654,Z6306,Z1654,Z1654⟩,⟨(R (R Z2769 u118 118) u125 125),Z7017,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z287,(R (R (R Z4408 u29 29) u53 53) u93 93),Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R Z5566 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1897 u45 45) u53 53),(R u61 Z6611 61),(R (R Z1897 u45 45) u53 53),(R (R Z1897 u45 45) u53 53)⟩,⟨(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),Z7146,(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3092 u44 44) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4722,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,(R Z5725 u45 45),Z1198,Z1198⟩,⟨Z2052,Z6782,Z2052,Z2052⟩,⟨Z3412,Z7273,Z3412,Z3412⟩⟩,⟨⟨Z632,(R (R Z5233 u29 29) u93 93),Z632,Z632⟩,⟨(R u76 Z1423 76),Z5958,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R Z2452 u107 107),Z6900,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3651,Z7456,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4108 u53 53),(R Z7742 u28 28),(R u1 Z40 1)⟩,⟨(R u65 Z847 65),(R (R Z5514 u29 29) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),Z6366,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2865,Z7057,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z309 7),(R Z4490 u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1062,(R (R (R (R Z5583 u29 29) u53 53) u63 63) u93 93),Z1062,Z1062⟩,⟨Z1924,Z6715,Z1924,Z1924⟩,⟨Z3256,Z7179,Z3256,Z3256⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4973 u29 29) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1225 84),(R Z5762 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),Z6809,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3456,Z7327,Z3456,Z3456⟩⟩,⟨⟨Z680,Z5275,Z680,Z680⟩,⟨(R u76 Z1439 76),Z5998,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2504 u110 110),Z6919,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3708,Z7513,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z88,Z4271,Z7822,Z88⟩,⟨Z897,(R (R (R (R Z5531 u29 29) u63 63) u93 93) u100 100),Z897,Z897⟩,⟨Z1758,Z6446,Z1758,Z1758⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7083,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z4579,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,Z5632,Z1107,Z1107⟩,⟨(R (R Z1975 u110 110) u118 118),Z6737,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3315,Z7203,Z3315,Z3315⟩⟩,⟨⟨Z485,(R Z5017 u53 53),Z485,Z485⟩,⟨Z1319,(R (R Z5790 u45 45) u107 107),Z1319,Z1319⟩,⟨Z2207,Z6836,Z2207,Z2207⟩,⟨Z3505,(R Z7361 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5329 u29 29) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1585,Z6066,Z1585,Z1585⟩,⟨(R u116 Z2589 116),Z6945,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3778,Z7581,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3859,(R Z7644 u28 28),(R u1 Z11 1)⟩,⟨Z778,(R Z5372 u63 63),Z778,Z778⟩,⟨Z1635,Z6190,Z1635,Z1635⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6992 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4379 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z5552 u29 29) u93 93) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1817 u107 107),(R Z6546 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7123,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4666,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1149 7),(R (R Z5702 u53 53) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),Z6763,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z7252 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5203,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1379,(R Z5861 u63 63),Z1379,Z1379⟩,⟨(R Z2426 u63 63),Z6882,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3615,(R Z7434 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3955,Z7707,(R u65 Z28 65)⟩,⟨Z800,Z5409,Z800,Z800⟩,⟨Z1658,Z6318,Z1658,Z1658⟩,⟨(R Z2848 u53 53),Z7030,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z291,(R (R Z4415 u29 29) u93 93),Z291,Z291⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5570 u29 29) u93 93),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1902,Z6630,Z1902,Z1902⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7152,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4933 u53 53),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),(R Z5729 u45 45),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2064,Z6786,Z2064,Z2064⟩,⟨Z3418,Z7294,Z3418,Z3418⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5254 u53 53) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1427,Z5970,Z1427,Z1427⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6905,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3661,Z7463,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4200 u29 29) u93 93),(R Z7748 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z854 65),(R (R Z5519 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R u61 Z6375 61),Z1723,Z1723⟩,⟨Z2872,Z7065,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z316 7),Z4526,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1074 u93 93),(R (R Z5594 u53 53) u100 100),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z1937,Z6719,Z1937,Z1937⟩,⟨(R Z3260 u125 125),Z7183,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4977 u29 29) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1232,(R (R Z5767 u45 45) u63 63),Z1232,Z1232⟩,⟨(R Z2131 u107 107),Z6815,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3471,Z7336,Z3471,Z3471⟩⟩,⟨⟨Z686,(R Z5285 u45 45),Z686,Z686⟩,⟨(R u126 Z1542 126),(R u61 Z6007 61),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2542 121),Z6925,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3715,(R Z7524 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4284 u45 45),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R (R Z5535 u29 29) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1762 u100 100),(R u61 Z6463 61),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2914,Z7090,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z333 71),(R Z4600 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1116,(R Z5639 u53 53),Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z6742,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3320,Z7210,Z3320,Z3320⟩⟩,⟨⟨Z509,(R Z5026 u107 107),Z509,Z509⟩,⟨Z1336,(R (R Z5806 u63 63) u107 107),Z1336,Z1336⟩,⟨(R u108 Z2280 108),(R Z6841 u28 28),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3521,Z7380,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5334 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1597,(R u61 Z6083 61),Z1597,Z1597⟩,⟨Z2613,Z6960,Z2613,Z2613⟩,⟨Z3784,(R Z7591 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z7651 u28 28),(R u1 Z15 1)⟩,⟨(R Z783 u12 12),(R Z5381 u63 63),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1641,Z6206,Z1641,Z1641⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6996 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4392 u29 29) u45 45) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R (R (R Z5557 u29 29) u93 93) u107 107),Z958,Z958⟩,⟨Z1831,(R Z6566 u28 28),Z1831,Z1831⟩,⟨(R u121 Z3045 121),(R Z7130 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4683,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),Z5710,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,(R Z6769 u28 28),Z2035,Z2035⟩,⟨Z3378,Z7259,Z3378,Z3378⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5214 u45 45),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1386,(R (R Z5871 u53 53) u63 63),Z1386,Z1386⟩,⟨Z2435,Z6888,Z2435,Z2435⟩,⟨Z3619,(R Z7445 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4067 u29 29) u93 93),Z7713,(R u65 Z32 65)⟩,⟨Z804,(R (R (R Z5419 u29 29) u93 93) u100 100),Z804,Z804⟩,⟨(R u1 Z1672 1),Z6330,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2854,Z7042,Z2854,Z2854⟩⟩,⟨⟨Z295,(R (R (R Z4420 u29 29) u63 63) u93 93),Z295,Z295⟩,⟨Z1023,(R (R Z5574 u29 29) u93 93),Z1023,Z1023⟩,⟨Z1909,Z6650,Z1909,Z1909⟩,⟨(R u126 Z3203 126),Z7158,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z440,(R Z4944 u45 45),Z440,Z440⟩,⟨(R u84 Z1215 84),(R Z5737 u63 63),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2076,Z6792,Z2076,Z2076⟩,⟨Z3427,Z7299,Z3427,Z3427⟩⟩,⟨⟨Z653,(R Z5260 u45 45),Z653,Z653⟩,⟨(R u84 Z1431 84),Z5978,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u108 Z2485 108),Z6909,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3668,Z7471,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4227,(R Z7754 u28 28),(R u65 Z65 65)⟩,⟨Z873,(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),Z873,Z873⟩,⟨Z1729,Z6390,Z1729,Z1729⟩,⟨Z2876,(R Z7072 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z320 71),Z4532,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5615,Z1079,Z1079⟩,⟨(R (R Z1950 u46 46) u54 54),Z6725,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z3292 126),Z7193,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4990 u63 63),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1276 121),(R Z5778 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2160 u41 41) u44 44) u58 58),Z6821,(R (R (R Z2160 u41 41) u44 44) u58 58),(R (R (R Z2160 u41 41) u44 44) u58 58)⟩,⟨Z3489,(R Z7343 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u110 110),Z5292,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1547 u93 93),Z6026,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2550 121),Z6933,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3758,Z7534,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4306,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z908,(R (R Z5539 u29 29) u93 93),Z908,Z908⟩,⟨Z1767,(R u61 Z6503 61),Z1767,Z1767⟩,⟨(R Z2928 u118 118),(R Z7097 u28 28),(R Z2928 u118 118),(R Z2928 u118 118)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4618 u63 63) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1126 u118 118),Z5644,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1992 7),Z6748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3326,Z7220,Z3326,Z3326⟩⟩,⟨⟨(R Z518 u12 12),(R Z5031 u45 45),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1340,(R (R Z5827 u45 45) u63 63),Z1340,Z1340⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z6847 u28 28),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3545,Z7402,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5339 u29 29) u63 63) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1602 u93 93),Z6126,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6965,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩,⟨Z3821,Z7606,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7690 u28 28),(R u65 Z19 65)⟩,⟨Z788,(R Z5390 u45 45),Z788,Z788⟩,⟨Z1646,Z6266,Z1646,Z1646⟩,⟨Z2761,Z7003,Z2761,Z2761⟩⟩,⟨⟨Z268,(R (R Z4399 u29 29) u93 93),Z268,Z268⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R (R Z5562 u29 29) u45 45) u53 53) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6602,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z3057 121),(R Z7136 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4702,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1174 71),(R Z5716 u63 63),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2044,Z6776,Z2044,Z2044⟩,⟨Z3385,Z7267,Z3385,Z3385⟩⟩,⟨⟨(R Z620 u29 29),(R (R (R Z5227 u29 29) u45 45) u93 93),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1391,(R u61 Z5935 61),Z1391,Z1391⟩,⟨(R Z2448 u107 107),Z6894,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3644,(R Z7450 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4094,(R Z7734 u28 28),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),(R (R Z5510 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R u61 Z6347 61),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2860,Z7048,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z302 7),(R Z4453 u53 53),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5579 u29 29) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1920,(R u61 Z6679 61),Z1920,Z1920⟩,⟨Z3245,Z7166,Z3245,Z3245⟩⟩,⟨⟨Z457,(R (R Z4968 u29 29) u93 93),Z457,Z457⟩,⟨(R u84 Z1221 84),(R Z5751 u63 63),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2080,Z6797,Z2080,Z2080⟩,⟨Z3443,Z7313,Z3443,Z3443⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5269 u45 45),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 Z1435 84),(R u61 Z5987 61),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 Z2497 108),Z6914,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3689,Z7494,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4238 u53 53),(R Z7767 u28 28),(R u65 Z69 65)⟩,⟨(R Z888 u20 20),(R (R (R Z5527 u29 29) u93 93) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1746,Z6414,Z1746,Z1746⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7077,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4554 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5624 u63 63) u107 107),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1963,Z6731,Z1963,Z1963⟩,⟨(R u126 Z3303 126),Z7197,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z481 76),Z5009,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5783 u53 53),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2166 108),Z6830,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3498,(R Z7355 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z705,(R Z5311 u63 63),Z705,Z705⟩,⟨(R Z1574 u29 29),Z6050,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z6938,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3763,Z7551,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4342,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,(R (R (R Z5543 u29 29) u45 45) u93 93),Z917,Z917⟩,⟨Z1773,Z6522,Z1773,Z1773⟩,⟨(R u121 Z2953 121),Z7102,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4636 u45 45) u53 53),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5655 u45 45) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z6752,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3335,Z7230,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z574 76),(R Z5043 u53 53),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R Z5837 u45 45) u63 63),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2339,Z6853,Z2339,Z2339⟩,⟨Z3550,Z7412,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z746 71),(R Z5351 u63 63),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1606,(R u61 Z6139 61),Z1606,Z1606⟩,⟨(R u116 Z2645 116),Z6976,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3826,Z7612,Z3826,Z3826⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,Z7622,(R u1 Z5 1)⟩,⟨Z758,(R Z5365 u45 45),Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6174,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),Z6986,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z194,(R (R (R Z4374 u29 29) u93 93) u100 100),Z194,Z194⟩,⟨(R Z942 u20 20),(R (R Z5548 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1814 u100 100),(R u61 (R Z6539 u28 28) 61),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u121 Z2962 121),Z7120,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4654,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R Z5684 u45 45) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),Z6758,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3353,(R Z7249 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5194 u29 29) u93 93),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1374,(R Z5852 u63 63),Z1374,Z1374⟩,⟨(R Z2347 u125 125),Z6871,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3579,Z7418,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3935,Z7698,(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R Z5402 u63 63),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1655,(R u61 Z6307 61),Z1655,Z1655⟩,⟨(R (R Z2770 u118 118) u125 125),Z7019,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4411 u29 29) u93 93),Z288,Z288⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5567 u29 29) u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1898,Z6618,Z1898,Z1898⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z7147,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4923 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5726 u45 45),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2054,(R Z6783 u28 28),Z2054,Z2054⟩,⟨Z3413,Z7275,Z3413,Z3413⟩⟩,⟨⟨Z638,(R (R (R Z5234 u29 29) u63 63) u93 93),Z638,Z638⟩,⟨Z1424,(R u61 Z5959 61),Z1424,Z1424⟩,⟨(R Z2453 u107 107),Z6902,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3653,Z7460,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4110,(R Z7743 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),(R (R Z5515 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),Z6370,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2866,(R Z7058 u28 28),Z2866,Z2866⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4510 u63 63) u100 100),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1070 u93 93),(R (R Z5584 u29 29) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1925,Z6716,Z1925,Z1925⟩,⟨Z3257,Z7180,Z3257,Z3257⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4974 u29 29) u93 93),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u84 Z1226 84),(R Z5763 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),Z6810,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3458,Z7332,Z3458,Z3458⟩⟩,⟨⟨Z681,(R Z5276 u63 63),Z681,Z681⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6002,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3710,Z7515,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4274,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,(R (R Z5532 u29 29) u93 93),Z899,Z899⟩,⟨(R Z1759 u100 100),Z6450,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2909 116),Z7084,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4582,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,Z5633,Z1108,Z1108⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z6738 u28 28),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨Z486,Z5018,Z486,Z486⟩,⟨Z1320,(R Z5796 u107 107),Z1320,Z1320⟩,⟨(R (R (R Z2210 u41 41) u44 44) u59 59),Z6838,(R (R (R Z2210 u41 41) u44 44) u59 59),(R (R (R Z2210 u41 41) u44 44) u59 59)⟩,⟨Z3506,Z7370,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5330 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1586,(R u61 Z6071 61),Z1586,Z1586⟩,⟨Z2596,(R Z6949 u28 28),Z2596,Z2596⟩,⟨Z3780,Z7583,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7645 u28 28),(R u1 Z12 1)⟩,⟨(R Z779 u12 12),(R Z5374 u45 45),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1638,(R u61 (R Z6195 u28 28) 61),Z1638,Z1638⟩,⟨(R u116 Z2703 116),(R Z6993 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4383 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1819,(R Z6550 u28 28),Z1819,Z1819⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7127,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4670 u63 63),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5704 u53 53) u63 63) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),Z6764,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z7254 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),Z5205,(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1381,(R (R Z5865 u53 53) u63 63),Z1381,Z1381⟩,⟨Z2429,Z6884,Z2429,Z2429⟩,⟨Z3616,Z7436,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3963,Z7709,(R u65 Z29 65)⟩,⟨(R u76 Z801 76),(R (R Z5414 u53 53) u63 63),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1659,(R u61 Z6319 61),Z1659,Z1659⟩,⟨(R Z2850 u63 63),Z7038,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z292,(R (R Z4416 u29 29) u93 93),Z292,Z292⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5571 u29 29) u63 63) u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1903,Z6634,Z1903,Z1903⟩,⟨(R u116 (R u108 Z3114 108) 116),Z7153,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u65 Z430 65),Z4935,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1210,Z5732,Z1210,Z1210⟩,⟨Z2070,Z6787,Z2070,Z2070⟩,⟨Z3422,Z7295,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),(R Z5256 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R u61 Z5971 61),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6906,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3663,Z7465,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4218 u107 107),(R Z7749 u28 28),(R u1 Z45 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5520 u29 29) u63 63) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,Z6378,Z1724,Z1724⟩,⟨Z2873,Z7068,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z317 7),Z4528,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u93 93),(R Z5604 u53 53),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6720,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z3261 u125 125),Z7188,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z472,(R (R (R Z4978 u29 29) u63 63) u93 93),Z472,Z472⟩,⟨(R u121 Z1265 121),Z5768,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,Z6817,Z2136,Z2136⟩,⟨Z3472,Z7338,Z3472,Z3472⟩⟩,⟨⟨Z692,(R Z5286 u45 45),Z692,Z692⟩,⟨(R u126 Z1544 126),Z6010,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2544 121),Z6926,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3716,(R Z7526 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4286,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5536 u29 29) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,(R Z6494 u28 28),Z1763,Z1763⟩,⟨(R u116 Z2921 116),Z7092,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z334,(R Z4610 u107 107),Z334,Z334⟩,⟨Z1119,Z5640,Z1119,Z1119⟩,⟨(R u7 Z1986 7),Z6743,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3321,Z7212,Z3321,Z3321⟩⟩,⟨⟨Z512,(R Z5027 u107 107),Z512,Z512⟩,⟨Z1337,(R (R (R Z5813 u53 53) u63 63) u107 107),Z1337,Z1337⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6842 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3522,Z7398,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5336 u29 29) u53 53) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1598,Z6090,Z1598,Z1598⟩,⟨Z2632,(R Z6961 u28 28),Z2632,Z2632⟩,⟨Z3789,(R Z7592 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,Z7653,(R u1 Z16 1)⟩,⟨(R Z784 u12 12),(R Z5383 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1642,(R u61 Z6215 61),Z1642,Z1642⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z6998 u28 28),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4394 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R (R (R (R Z5558 u29 29) u63 63) u93 93) u107 107),Z969,Z969⟩,⟨(R (R Z1839 u44 44) u52 52),Z6570,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z3046 121),(R Z7131 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z386,Z4684,Z386,Z386⟩,⟨(R u71 Z1169 71),(R Z5713 u53 53),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,Z6771,Z2038,Z2038⟩,⟨Z3380,Z7260,Z3380,Z3380⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1388,(R u61 Z5875 61),Z1388,Z1388⟩,⟨Z2437,Z6890,Z2437,Z2437⟩,⟨Z3620,(R Z7446 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4068 u29 29) u93 93),Z7715,(R u65 Z33 65)⟩,⟨Z808,(R (R Z5425 u29 29) u93 93),Z808,Z808⟩,⟨(R u65 Z1689 65),(R u61 Z6331 61),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2855,(R Z7043 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z296,Z4442,Z296,Z296⟩,⟨(R Z1044 u29 29),(R (R Z5575 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1911,Z6654,Z1911,Z1911⟩,⟨(R u126 Z3206 126),Z7160,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z446,Z4946,Z446,Z446⟩,⟨Z1217,(R Z5739 u53 53),Z1217,Z1217⟩,⟨(R Z2077 u100 100),Z6794,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3428,Z7300,Z3428,Z3428⟩⟩,⟨⟨Z654,(R Z5264 u53 53),Z654,Z654⟩,⟨(R u76 Z1432 76),Z5982,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u108 Z2486 108),Z6910,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3670,Z7474,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4230,(R Z7758 u28 28),(R u65 Z66 65)⟩,⟨Z882,(R (R (R (R Z5524 u29 29) u45 45) u93 93) u100 100),Z882,Z882⟩,⟨Z1735,Z6398,Z1735,Z1735⟩,⟨Z2877,Z7074,Z2877,Z2877⟩⟩,⟨⟨(R u71 Z321 71),Z4542,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,(R Z5616 u63 63),Z1082,Z1082⟩,⟨Z1951,Z6726,Z1951,Z1951⟩,⟨(R u126 Z3293 126),Z7194,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4992 u100 100),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1277 121),Z5780,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),Z6823,(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3491,Z7345,Z3491,Z3491⟩⟩,⟨⟨(R Z702 u110 110),Z5301,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1553,(R u61 Z6031 61),Z1553,Z1553⟩,⟨(R u121 Z2551 121),Z6935,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3759,Z7541,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4311 u63 63),Z141,Z141⟩,⟨Z909,(R (R Z5540 u29 29) u93 93),Z909,Z909⟩,⟨Z1768,Z6506,Z1768,Z1768⟩,⟨(R u121 Z2949 121),Z7099,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4627 u45 45),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1127 u118 118),(R Z5647 u53 53),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1993 7),Z6749,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3327,Z7222,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5032 u45 45) u53 53),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1341,(R (R Z5833 u45 45) u53 53),Z1341,Z1341⟩,⟨Z2332,Z6848,Z2332,Z2332⟩,⟨Z3546,Z7403,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z740 71),(R Z5344 u45 45),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1603 u93 93),(R u61 (R Z6131 u28 28) 61),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u116 Z2640 116),Z6966,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3823,Z7607,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R Z7691 u28 28),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R Z5391 u45 45),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1650,Z6294,Z1650,Z1650⟩,⟨Z2764,Z7004,Z2764,Z2764⟩⟩,⟨⟨Z269,(R (R Z4403 u29 29) u93 93),Z269,Z269⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z5563 u29 29) u45 45) u93 93),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1871,(R u61 Z6603 61),Z1871,Z1871⟩,⟨(R u121 Z3059 121),Z7138,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4711 u53 53),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5717 u45 45) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2047,Z6779,Z2047,Z2047⟩,⟨Z3386,Z7269,Z3386,Z3386⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z5228 u29 29) u93 93),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1392,(R u61 Z5943 61),Z1392,Z1392⟩,⟨(R Z2449 u107 107),Z6895,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3645,(R Z7452 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4098,(R Z7735 u28 28),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R (R Z5511 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z6350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2862,Z7052,Z2862,Z2862⟩⟩,⟨⟨(R u7 Z304 7),(R Z4455 u53 53),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,(R (R (R Z5580 u29 29) u63 63) u93 93),Z1050,Z1050⟩,⟨Z1921,Z6706,Z1921,Z1921⟩,⟨Z3247,Z7173,Z3247,Z3247⟩⟩,⟨⟨Z458,(R (R Z4969 u29 29) u93 93),Z458,Z458⟩,⟨Z1222,(R Z5758 u107 107),Z1222,Z1222⟩,⟨(R Z2081 u100 100),Z6800,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3446,Z7320,Z3446,Z3446⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5272,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u76 Z1436 76),(R Z5990 u28 28),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u108 Z2498 108),Z6916,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3690,(R Z7502 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4246,Z7777,(R u65 Z70 65)⟩,⟨(R u84 Z891 84),(R (R (R (R Z5528 u29 29) u53 53) u93 93) u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1755,Z6418,Z1755,Z1755⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7079,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4566,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5626 u45 45),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1971 u110 110) u118 118),Z6732,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u126 Z3304 126),Z7199,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z482 76),Z5010,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R Z5785 u53 53) u63 63),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨Z2171,Z6831,Z2171,Z2171⟩,⟨Z3500,(R Z7356 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z707 7),(R Z5319 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1578 u63 63),(R u61 Z6051 61),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z6939,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩,⟨Z3764,Z7560,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4358,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z928,(R (R Z5544 u29 29) u93 93),Z928,Z928⟩,⟨Z1788,Z6530,Z1788,Z1788⟩,⟨(R u121 Z2955 121),Z7106,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4640 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5669 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z6753,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3337,(R Z7238 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5046 u63 63),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5838,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6855,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3564,(R Z7413 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z748 71),(R Z5352 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1614,Z6142,Z1614,Z1614⟩,⟨(R u116 Z2646 116),(R Z6982 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3827,Z7613,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,Z7624,(R u1 Z6 1)⟩,⟨Z768,Z5367,Z768,Z768⟩,⟨Z1633,Z6178,Z1633,Z1633⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6987,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4375 u29 29) u93 93) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5549 u29 29) u93 93),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z6542 u28 28),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u121 Z2963 121),Z7121,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4662,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5686 u45 45) u63 63) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6759,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3355,(R Z7250 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z583 76),(R Z5200 u45 45),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,(R Z5856 u63 63),Z1375,Z1375⟩,⟨Z2401,Z6873,Z2401,Z2401⟩,⟨Z3611,Z7422,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3939 u107 107),Z7705,(R u65 Z26 65)⟩,⟨Z798,Z5403,Z798,Z798⟩,⟨Z1656,(R Z6310 u28 28),Z1656,Z1656⟩,⟨(R Z2771 u125 125),Z7021,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z289,(R (R Z4412 u29 29) u93 93),Z289,Z289⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5568 u29 29) u53 53) u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1899,(R u61 Z6619 61),Z1899,Z1899⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),Z7149,(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4929 u45 45),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1205 u20 20),(R Z5727 u45 45),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2058,Z6784,Z2058,Z2058⟩,⟨Z3415,Z7278,Z3415,Z3415⟩⟩,⟨⟨(R Z646 u93 93),(R Z5239 u45 45),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u84 Z1425 84),Z5962,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2454,Z6903,Z2454,Z2454⟩,⟨Z3656,Z7461,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R Z7745 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z851 65),(R (R Z5516 u29 29) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R u61 Z6371 61),Z1706,Z1706⟩,⟨Z2868,Z7060,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z314 7),Z4514,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,(R (R (R Z5585 u29 29) u63 63) u93 93),Z1072,Z1072⟩,⟨Z1928,Z6717,Z1928,Z1928⟩,⟨(R Z3258 u125 125),Z7181,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4975 u29 29) u53 53) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u84 Z1227 84),(R (R Z5764 u45 45) u53 53),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2126 121),Z6812,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3469,(R Z7333 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z683,(R Z5282 u107 107),Z683,Z683⟩,⟨(R u126 Z1539 126),(R u61 Z6003 61),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2538 121),(R Z6922 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3712,Z7517,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4278 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),(R (R (R Z5533 u29 29) u93 93) u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u100 100),(R Z6454 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2910 116),(R Z7085 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4590 u45 45) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1110,(R Z5634 u53 53),Z1110,Z1110⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨Z3318,Z7207,Z3318,Z3318⟩⟩,⟨⟨Z491,Z5019,Z491,Z491⟩,⟨Z1326,(R (R Z5801 u63 63) u107 107),Z1326,Z1326⟩,⟨(R (R (R Z2212 u41 41) u44 44) u59 59),(R Z6839 u28 28),(R (R (R Z2212 u41 41) u44 44) u59 59),(R (R (R Z2212 u41 41) u44 44) u59 59)⟩,⟨Z3517,Z7377,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5332 u29 29) u45 45) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1588,Z6074,Z1588,Z1588⟩,⟨(R u116 Z2602 116),Z6950,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3782,(R Z7589 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3861,(R Z7646 u28 28),(R u1 Z13 1)⟩,⟨(R Z780 u12 12),Z5376,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1639,Z6202,Z1639,Z1639⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6994 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4384 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),(R (R (R Z5554 u29 29) u93 93) u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,(R u61 (R Z6551 u28 28) 61),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4676,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5706 u63 63) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6766,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7256 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),Z5206,(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1384,(R Z5867 u63 63),Z1384,Z1384⟩,⟨Z2430,Z6886,Z2430,Z2430⟩,⟨Z3617,Z7439,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4054,Z7711,(R u65 Z30 65)⟩,⟨(R u76 Z802 76),Z5415,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u1 Z1663 1),Z6322,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2852,Z7039,Z2852,Z2852⟩⟩,⟨⟨Z293,(R (R (R Z4417 u29 29) u63 63) u93 93),Z293,Z293⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5572 u29 29) u93 93),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1905,(R u61 Z6635 61),Z1905,Z1905⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7155,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4936 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1212,(R Z5734 u53 53),Z1212,Z1212⟩,⟨Z2071,Z6788,Z2071,Z2071⟩,⟨Z3424,(R Z7297 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5257 u63 63) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u84 Z1429 84),Z5974,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6907 u28 28),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3665,Z7467,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4224 u45 45),(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨Z859,(R (R (R Z5521 u29 29) u93 93) u100 100),Z859,Z859⟩,⟨Z1726,Z6382,Z1726,Z1726⟩,⟨Z2874,Z7069,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z318 71),Z4530,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,(R Z5609 u45 45),Z1076,Z1076⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6721 u28 28),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z3263 u125 125),Z7189,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z473,(R Z4987 u53 53),Z473,Z473⟩,⟨(R u121 Z1270 121),(R Z5770 u53 53),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),Z6818,(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3475,Z7340,Z3475,Z3475⟩⟩,⟨⟨Z695,(R (R Z5288 u45 45) u53 53),Z695,Z695⟩,⟨(R u126 Z1545 126),(R u61 Z6011 61),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2547 121),Z6931,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3756,(R Z7528 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4294,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),(R (R Z5537 u29 29) u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1764 u100 100),Z6498,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2922 116),Z7095,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4614 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1124 u118 118),(R Z5642 u63 63),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1987 7),Z6745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3323,(R Z7217 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5028 u63 63) u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1338,(R (R Z5815 u63 63) u107 107),Z1338,Z1338⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z6843 u28 28),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3524,Z7400,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5337 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1600 u93 93),Z6102,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z6963,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3818,(R Z7594 u28 28),Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,Z7668,(R u1 Z17 1)⟩,⟨(R u76 Z785 76),(R Z5387 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1643,Z6222,Z1643,Z1643⟩,⟨Z2757,(R Z7000 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z247,(R (R Z4396 u29 29) u93 93),Z247,Z247⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5559 u29 29) u45 45) u93 93),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6574,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z3048 121),(R Z7132 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,Z4686,Z387,Z387⟩,⟨(R u71 Z1171 71),Z5714,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,Z6773,Z2041,Z2041⟩,⟨Z3382,Z7262,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5224 u29 29) u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1389,(R u61 Z5911 61),Z1389,Z1389⟩,⟨Z2441,(R Z6891 u28 28),Z2441,Z2441⟩,⟨Z3641,(R Z7447 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4078,Z7718,(R u65 Z34 65)⟩,⟨Z811,(R (R (R Z5427 u29 29) u53 53) u93 93),Z811,Z811⟩,⟨(R u65 Z1692 65),Z6338,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2856,Z7046,Z2856,Z2856⟩⟩,⟨⟨Z297,Z4443,Z297,Z297⟩,⟨(R Z1046 u53 53),(R (R (R Z5576 u29 29) u63 63) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1914,Z6662,Z1914,Z1914⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),Z7162,(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨Z447,Z4947,Z447,Z447⟩,⟨(R u84 Z1219 84),Z5741,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2078 u100 100),Z6795,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3430,Z7301,Z3430,Z3430⟩⟩,⟨⟨Z657,Z5266,Z657,Z657⟩,⟨Z1433,(R u61 Z5983 61),Z1433,Z1433⟩,⟨(R u108 Z2487 108),Z6911,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3672,Z7478,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4231,(R Z7760 u28 28),(R u65 Z67 65)⟩,⟨Z884,(R (R (R Z5525 u29 29) u93 93) u100 100),Z884,Z884⟩,⟨Z1743,Z6406,Z1743,Z1743⟩,⟨Z2878,Z7075,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z322 71),Z4544,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,(R (R Z5617 u45 45) u107 107),Z1088,Z1088⟩,⟨Z1954,Z6728,Z1954,Z1954⟩,⟨(R u126 Z3294 126),Z7195,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4999 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1282 u93 93),Z5781,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6826,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3495,Z7346,Z3495,Z3495⟩⟩,⟨⟨(R Z703 u110 110),(R Z5302 u63 63),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1558,Z6042,Z1558,Z1558⟩,⟨Z2556,(R Z6936 u28 28),Z2556,Z2556⟩,⟨Z3760,Z7547,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4316 u29 29) u93 93),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z910,(R (R (R Z5541 u29 29) u63 63) u93 93),Z910,Z910⟩,⟨Z1770,Z6514,Z1770,Z1770⟩,⟨(R u121 Z2951 121),Z7100,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4628 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1128 u118 118),(R Z5648 u53 53),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1995 7),Z6750,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3328,Z7224,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z525 76),(R Z5033 u45 45),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1358,(R (R (R Z5834 u45 45) u53 53) u63 63),Z1358,Z1358⟩,⟨Z2334,Z6850,Z2334,Z2334⟩,⟨Z3547,Z7406,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z742 71),Z5346,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1604,Z6134,Z1604,Z1604⟩,⟨(R u116 Z2643 116),Z6970,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3824,Z7609,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,(R Z7692 u28 28),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R Z5392 u45 45),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1652,Z6298,Z1652,Z1652⟩,⟨(R (R Z2766 u118 118) u125 125),Z7009,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z270,(R (R (R Z4405 u29 29) u53 53) u93 93),Z270,Z270⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5564 u29 29) u45 45) u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1893 u45 45),Z6606,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R Z3069 u107 107),Z7140,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4712 u53 53),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1182,(R Z5723 u107 107),Z1182,Z1182⟩,⟨Z2048,Z6780,Z2048,Z2048⟩,⟨Z3388,Z7271,Z3388,Z3388⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z5229 u29 29) u93 93),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1421,(R u61 Z5951 61),Z1421,Z1421⟩,⟨(R Z2450 u107 107),Z6896,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3647,Z7454,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4100,(R Z7736 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6358,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2863,Z7054,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z306 7),Z4458,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1053,(R (R (R Z5581 u29 29) u53 53) u93 93),Z1053,Z1053⟩,⟨Z1922,Z6713,Z1922,Z1922⟩,⟨Z3254,Z7176,Z3254,Z3254⟩⟩,⟨⟨Z459,(R (R (R Z4971 u29 29) u45 45) u93 93),Z459,Z459⟩,⟨Z1223,(R Z5759 u107 107),Z1223,Z1223⟩,⟨(R Z2082 u100 100),Z6807,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3452,Z7324,Z3452,Z3452⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5273 u53 53),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R u61 (R Z5991 u28 28) 61),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u108 Z2499 108),Z6917,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3691,Z7504,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4259 u29 29) u93 93),Z7800,(R u65 Z71 65)⟩,⟨(R u84 Z892 84),(R (R (R Z5529 u29 29) u93 93) u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1756,Z6422,Z1756,Z1756⟩,⟨(R (R Z2902 u54 54) u64 64),Z7081,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4570,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1104,(R Z5627 u45 45),Z1104,Z1104⟩,⟨(R Z1972 u110 110),Z6733,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z3305 126),Z7201,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z483,(R Z5012 u107 107),Z483,Z483⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z5786,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u108 Z2177 108),Z6833,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3501,(R Z7357 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5327 u29 29) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R Z6062 u28 28),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6940,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩,⟨Z3775,Z7577,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z4370 u29 29) u93 93),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z935,(R (R Z5545 u29 29) u93 93),Z935,Z935⟩,⟨Z1791,(R Z6534 u28 28),Z1791,Z1791⟩,⟨(R u121 Z2956 121),Z7107,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4642 u45 45),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),(R Z5670 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),(R Z6754 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3339,Z7240,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5053 u53 53) u63 63),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1368,(R Z5839 u53 53),Z1368,Z1368⟩,⟨(R (R Z2344 u110 110) u125 125),Z6857,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3566,Z7414,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5354 u100 100) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u61 Z6143 61),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2649 116),Z6983,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3828,Z7615,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨Z774,Z5371,Z774,Z774⟩,⟨Z1634,Z6182,Z1634,Z1634⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6989,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4376 u29 29) u93 93) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R (R (R Z5550 u29 29) u63 63) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R u61 (R Z6543 u28 28) 61),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7122,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4663,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R Z5692 u63 63) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6761,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3357,(R Z7251 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z584 76),Z5202,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1378,(R (R Z5859 u53 53) u63 63),Z1378,Z1378⟩,⟨Z2406,Z6875,Z2406,Z2406⟩,⟨Z3613,Z7425,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3947,Z7706,(R u65 Z27 65)⟩,⟨Z799,(R Z5407 u63 63),Z799,Z799⟩,⟨Z1657,(R u61 (R Z6311 u28 28) 61),Z1657,Z1657⟩,⟨Z2825,Z7028,Z2825,Z2825⟩⟩,⟨⟨Z290,(R (R Z4414 u29 29) u93 93),Z290,Z290⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5569 u29 29) u93 93),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1900,Z6626,Z1900,Z1900⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7151,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4932,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1207 u20 20),(R (R Z5728 u45 45) u53 53),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2059,Z6785,Z2059,Z2059⟩,⟨Z3417,Z7293,Z3417,Z3417⟩⟩,⟨⟨Z647,Z5241,Z647,Z647⟩,⟨(R u76 Z1426 76),(R u61 Z5963 61),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2463,Z6904,Z2463,Z2463⟩,⟨Z3658,Z7462,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4199 u29 29) u93 93),(R Z7747 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5517 u29 29) u53 53) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,⟨Z2869,Z7061,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z315 7),(R Z4518 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u93 93),(R (R (R Z5586 u29 29) u63 63) u93 93),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1931,Z6718,Z1931,Z1931⟩,⟨(R Z3259 u125 125),Z7182,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u76 Z469 76),(R (R Z4976 u29 29) u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1228,(R Z5765 u45 45),Z1228,Z1228⟩,⟨(R u121 Z2128 121),Z6813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3470,Z7334,Z3470,Z3470⟩⟩,⟨⟨Z684,(R Z5283 u107 107),Z684,Z684⟩,⟨(R u126 Z1541 126),Z6006,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2541 121),Z6924,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3713,(R Z7523 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4283 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),(R (R (R Z5534 u29 29) u45 45) u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1761 u100 100),(R u61 (R Z6455 u28 28) 61),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2911 116),Z7088,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4594 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3319,Z7208,Z3319,Z3319⟩⟩,⟨⟨Z493,(R Z5023 u107 107),Z493,Z493⟩,⟨Z1331,(R Z5804 u107 107),Z1331,Z1331⟩,⟨(R (R (R Z2213 u41 41) u44 44) u59 59),(R Z6840 u28 28),(R (R (R Z2213 u41 41) u44 44) u59 59),(R (R (R Z2213 u41 41) u44 44) u59 59)⟩,⟨Z3519,Z7378,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5333 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1589,Z6082,Z1589,Z1589⟩,⟨(R Z2611 u118 118),Z6954,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3783,(R Z7590 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3862,(R Z7647 u28 28),(R u1 Z14 1)⟩,⟨(R Z781 u12 12),Z5377,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1640,(R u61 Z6203 61),Z1640,Z1640⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6995 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4391 u29 29) u45 45) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),(R (R (R Z5556 u29 29) u93 93) u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1825,(R Z6558 u28 28),Z1825,Z1825⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7129 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4682,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R Z5709 u45 45),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨Z3375,Z7258,Z3375,Z3375⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5207 u63 63),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1385,(R (R Z5870 u53 53) u63 63),Z1385,Z1385⟩,⟨Z2431,Z6887,Z2431,Z2431⟩,⟨Z3618,(R Z7444 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,Z7712,(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R Z5416 u63 63),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u1 Z1666 1),(R u61 Z6323 61),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2853,Z7040,Z2853,Z2853⟩⟩,⟨⟨Z294,(R (R (R Z4419 u29 29) u63 63) u93 93),Z294,Z294⟩,⟨(R u84 Z1017 84),(R (R (R Z5573 u29 29) u53 53) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1908,Z6642,Z1908,Z1908⟩,⟨(R u126 Z3200 126),Z7157,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z436,(R (R Z4938 u29 29) u93 93),Z436,Z436⟩,⟨(R u84 Z1213 84),Z5736,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2072,Z6790,Z2072,Z2072⟩,⟨Z3425,Z7298,Z3425,Z3425⟩⟩,⟨⟨Z652,Z5258,Z652,Z652⟩,⟨(R u76 Z1430 76),(R u61 Z5975 61),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6908,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3666,Z7469,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4226,(R Z7753 u28 28),(R u65 Z63 65)⟩,⟨Z864,(R (R (R Z5522 u29 29) u93 93) u100 100),Z864,Z864⟩,⟨Z1727,(R u61 Z6383 61),Z1727,Z1727⟩,⟨Z2875,Z7071,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,(R Z5613 u53 53),Z1077,Z1077⟩,⟨(R (R Z1949 u46 46) u54 54),Z6723,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z3291 126),Z7191,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z476,Z4989,Z476,Z476⟩,⟨(R u121 Z1271 121),Z5777,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R Z6819 u28 28),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58),(R (R (R (R Z2159 u41 41) u44 44) u46 46) u58 58)⟩,⟨Z3488,Z7342,Z3488,Z3488⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5291 u45 45) u63 63),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 Z1546 126),Z6018,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),Z6932,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3757,(R Z7530 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4302,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R (R (R Z5538 u29 29) u53 53) u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1765,Z6502,Z1765,Z1765⟩,⟨(R u116 Z2923 116),Z7096,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4615 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1125 u118 118),(R Z5643 u53 53),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1990 7),Z6747,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3324,Z7219,Z3324,Z3324⟩⟩,⟨⟨(R Z515 u12 12),(R Z5030 u45 45),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1339,(R (R Z5824 u45 45) u53 53),Z1339,Z1339⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z6845 u28 28),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3528,(R Z7401 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5338 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1601 u93 93),Z6118,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6964,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3820,(R Z7596 u28 28),Z3820,Z3820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R Z7689 u28 28),(R u1 Z18 1)⟩,⟨Z787,(R Z5388 u107 107),Z787,Z787⟩,⟨Z1644,(R u61 (R Z6255 u28 28) 61),Z1644,Z1644⟩,⟨Z2758,Z7002,Z2758,Z2758⟩⟩,⟨⟨Z267,(R (R Z4397 u29 29) u93 93),Z267,Z267⟩,⟨(R u84 Z1002 84),(R (R (R Z5560 u29 29) u45 45) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6582,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z3055 121),(R Z7134 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4691 u63 63),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1172 71),Z5715,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2042,Z6774,Z2042,Z2042⟩,⟨Z3384,Z7265,Z3384,Z3384⟩⟩,⟨⟨Z599,(R (R Z5225 u29 29) u93 93),Z599,Z599⟩,⟨Z1390,(R u61 (R Z5915 u28 28) 61),Z1390,Z1390⟩,⟨Z2443,Z6893,Z2443,Z2443⟩,⟨Z3642,(R Z7448 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z35,Z4082,(R Z7733 u28 28),Z35⟩,⟨(R u1 Z814 1),(R (R (R Z5509 u29 29) u93 93) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6346,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2859,Z7047,Z2859,Z2859⟩⟩,⟨⟨Z298,Z4448,Z298,Z298⟩,⟨(R (R Z1048 u29 29) u53 53),(R (R Z5578 u29 29) u93 93),(R (R Z1048 u29 29) u53 53),(R (R Z1048 u29 29) u53 53)⟩,⟨Z1919,Z6670,Z1919,Z1919⟩,⟨Z3242,Z7164,Z3242,Z3242⟩⟩,⟨⟨Z450,(R (R (R Z4967 u29 29) u93 93) u100 100),Z450,Z450⟩,⟨(R u84 Z1220 84),(R (R Z5749 u53 53) u63 63),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2079 u100 100),(R Z6796 u28 28),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3441,Z7302,Z3441,Z3441⟩⟩,⟨⟨Z663,(R Z5267 u63 63),Z663,Z663⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5986,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2489,Z6912,Z2489,Z2489⟩,⟨Z3677,Z7482,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4232,(R Z7762 u28 28),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5526 u29 29) u93 93) u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1744,(R u61 (R Z6411 u28 28) 61),Z1744,Z1744⟩,⟨Z2888,Z7076,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z324 71),Z4546,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5621 u53 53) u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1957,Z6730,Z1957,Z1957⟩,⟨(R u126 Z3302 126),Z7196,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5000 u100 100),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1288,(R Z5782 u63 63),Z1288,Z1288⟩,⟨(R u108 Z2164 108),(R Z6829 u28 28),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3496,(R Z7354 u28 28),Z3496,Z3496⟩⟩,⟨⟨(R Z704 u110 110),(R Z5308 u53 53),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1559,Z6046,Z1559,Z1559⟩,⟨Z2560,Z6937,Z2560,Z2560⟩,⟨Z3762,Z7549,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4334 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z915,(R (R (R Z5542 u29 29) u93 93) u107 107),Z915,Z915⟩,⟨Z1771,(R u61 Z6515 61),Z1771,Z1771⟩,⟨(R u121 Z2952 121),Z7101,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4630 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,(R (R Z5649 u53 53) u63 63),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z6751,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3333,Z7227,Z3333,Z3333⟩⟩,⟨⟨(R Z545 u107 107),Z5042,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R Z5836 u45 45) u63 63),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,⟨Z2336,Z6851,Z2336,Z2336⟩,⟨Z3548,Z7411,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z745 71),Z5350,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1605 u93 93),Z6138,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2644 116),(R Z6972 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3825,Z7611,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R Z7694 u28 28),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R Z5394 u45 45),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1653,(R u61 Z6299 61),Z1653,Z1653⟩,⟨(R (R Z2767 u118 118) u125 125),Z7015,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z285,(R (R (R Z4407 u29 29) u53 53) u93 93),Z285,Z285⟩,⟨(R u84 Z1007 84),(R (R (R (R Z5565 u29 29) u45 45) u63 63) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1895 u45 45) u53 53),Z6610,(R (R Z1895 u45 45) u53 53),(R (R Z1895 u45 45) u53 53)⟩,⟨Z3071,Z7145,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4719 u53 53) u63 63),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,(R (R Z5724 u63 63) u107 107),Z1197,Z1197⟩,⟨Z2049,Z6781,Z2049,Z2049⟩,⟨Z3390,Z7272,Z3390,Z3390⟩⟩,⟨⟨Z629,(R (R (R Z5231 u29 29) u53 53) u93 93),Z629,Z629⟩,⟨(R u84 Z1422 84),Z5954,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2451,Z6898,Z2451,Z2451⟩,⟨Z3649,Z7455,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4106 u53 53),(R Z7741 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5513 u29 29) u45 45) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R Z6362 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2864,Z7055,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z308 7),(R Z4470 u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1056,(R (R (R Z5582 u29 29) u53 53) u93 93),Z1056,Z1056⟩,⟨Z1923,Z6714,Z1923,Z1923⟩,⟨Z3255,(R Z7178 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4972 u29 29) u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1224,(R (R Z5760 u63 63) u107 107),Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z6808 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3454,Z7325,Z3454,Z3454⟩⟩,⟨⟨Z679,Z5274,Z679,Z679⟩,⟨(R u84 Z1438 84),Z5994,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2500,Z6918,Z2500,Z2500⟩,⟨Z3696,(R Z7512 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4260 u29 29) u93 93),Z7816,Z87⟩,⟨(R u84 Z894 84),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1757,Z6438,Z1757,Z1757⟩,⟨(R (R Z2903 u52 52) u64 64),Z7082,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z4578,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5628 u45 45) u53 53),Z1105,Z1105⟩,⟨(R (R Z1974 u110 110) u118 118),Z6735,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u126 Z3306 126),Z7202,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z484,Z5016,Z484,Z484⟩,⟨Z1317,(R Z5787 u63 63),Z1317,Z1317⟩,⟨(R Z2187 u110 110),Z6834,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3503,(R Z7359 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5328 u29 29) u93 93) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,(R u61 (R Z6063 u28 28) 61),Z1584,Z1584⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6941,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3776,Z7580,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4371 u29 29) u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z938 u20 20),(R (R Z5546 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1803,(R u61 (R Z6535 u28 28) 61),Z1803,Z1803⟩,⟨(R u121 Z2957 121),Z7110,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4650,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5671 u63 63) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z6756,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3351,Z7241,Z3351,Z3351⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5054,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1372,Z5840,Z1372,Z1372⟩,⟨(R (R Z2345 u110 110) u125 125),Z6860,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3570,Z7415,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z751 71),(R Z5361 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6150,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2665,Z6984,Z2665,Z2665⟩,⟨Z3829,Z7617,Z3829,Z3829⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34968 ok34968)
