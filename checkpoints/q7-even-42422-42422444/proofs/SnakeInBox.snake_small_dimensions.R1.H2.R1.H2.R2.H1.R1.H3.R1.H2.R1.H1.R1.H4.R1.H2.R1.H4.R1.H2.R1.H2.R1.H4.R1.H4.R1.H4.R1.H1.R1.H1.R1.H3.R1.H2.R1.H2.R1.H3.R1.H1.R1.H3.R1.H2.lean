import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s14412 : Store4 := (node (node (node (node (node (lf 155659) (lf 106115624304816) (lf 2040053) (lf 810742498040643628)) (node (lf 10182836931262867980292) (lf 5302214727) (lf 3227927) (lf 8486511185782886891584)) (node (lf 1368103) (lf 1558297154224275530) (lf 3391835) (lf 15033417824)) (node (lf 1482931) (lf 13134550210374361710628) (lf 12214255627) (lf 130849266253856))) (node (node (lf 2483200005) (lf 1613893) (lf 16577781975) (lf 1008900881645305900)) (node (lf 14698143899) (lf 53331750363153) (lf 3244321) (lf 868424)) (node (lf 15637815461) (lf 14832804045) (lf 3178861) (lf 2007062)) (node (lf 1499191) (lf 1071984270166999206) (lf 963886874261880843) (lf 130853024677926))) (node (node (lf 81000833945388945089052676) (lf 44535120453701) (lf 1720444884563640414) (lf 1008905279691817012)) (node (lf 2214846487) (lf 14295916739) (lf 3408183) (lf 136353133035596)) (node (lf 846773498580123812) (lf 122610245099727) (lf 3187075) (lf 134705744511046)) (node (lf 104466222497946) (lf 876645) (lf 123153758814219) (lf 130854635290686))) (node (node (lf 2214731789) (lf 5167996941) (lf 3383707) (lf 123157516910646)) (node (lf 2885984291) (lf 47834326425623) (lf 3162443) (lf 125358687682646)) (node (lf 12819226795) (lf 17248821471) (lf 10469212171) (lf 573462)) (node (lf 69823350956087) (lf 16040706222) (lf 98966515908636) (lf 1044957166320730182)))) (node (node (node (lf 548883) (lf 140750441906352) (lf 8523817079) (lf 105564659515436)) (node (lf 10256777031044682629126) (lf 7449731143) (lf 3162395) (lf 12885770304)) (node (lf 10847144907794593103878) (lf 12765570287405265141786) (lf 3318163) (lf 136354743648356)) (node (lf 12282388643) (lf 1099004218327990436) (lf 105561572507659) (lf 11006427172))) (node (node (lf 581639) (lf 125907840311491) (lf 206716307161192) (lf 11543593004)) (node (lf 18143888236565) (lf 123709085573325) (lf 3309863) (lf 116561923440716)) (node (lf 1400875) (lf 53332690034775) (lf 3359091) (lf 16443015204)) (node (lf 11437512784544503578646) (lf 1908841) (lf 116556688949259) (lf 96768432144426))) (node (node (lf 112160656171146) (lf 1663051) (lf 17249018049) (lf 12080463924)) (node (lf 4228112411) (lf 14430134419) (lf 3375425) (lf 1008922871877861460)) (node (lf 1433647) (lf 1008928926708973726) (lf 3383707) (lf 91268860657676)) (node (lf 1548469) (lf 827437) (lf 15435874311) (lf 130855037943876))) (node (node (lf 5436088337) (lf 112713566560397) (lf 3260685) (lf 1035927978309894198)) (node (lf 15235063971) (lf 12618104419007622332438) (lf 3244369) (lf 136353804124246)) (node (lf 1450033) (lf 6913040483) (lf 864790088797028363) (lf 15972810774)) (node (lf 12953575599) (lf 811059) (lf 10469572636) (lf 12953575599)))) (node (node (node (lf 1335435) (lf 5033746499) (lf 8523800679) (lf 8265060173910305767468)) (node (lf 85232590831888008332066826) (lf 16040730831) (lf 3375389) (lf 14227767368)) (node (lf 15503646887) (lf 999920078253801626) (lf 3490145) (lf 15436071014)) (node (lf 1482805) (lf 61029942616103) (lf 589835) (lf 96768163708966))) (node (node (lf 352267) (lf 125358017388738) (lf 1153058410315284712) (lf 105565196386356)) (node (lf 1279038238836817932) (lf 1728595) (lf 3211569) (lf 119860458373196)) (node (lf 783720904639398026) (lf 53332690001951) (lf 3252619) (lf 16443277380)) (node (lf 135252682399922) (lf 66527500738633) (lf 117656200593419) (lf 114361021104176))) (node (node (lf 81605370723245044590002182) (lf 120410416455883) (lf 3227907) (lf 12214403126)) (node (lf 12819095707) (lf 46734814781461) (lf 3522881) (lf 14227947604)) (node (lf 7449485359) (lf 1843297) (lf 3539327) (lf 114358605185036)) (node (lf 12953559213) (lf 69826438324327) (lf 1138794) (lf 15972810822))) (node (node (lf 1812127763) (lf 990906280989769924) (lf 3244303) (lf 12885491776)) (node (lf 1351717) (lf 1843415) (lf 3391829) (lf 126458467762266)) (node (lf 1369121227842879504) (lf 15504023779) (lf 963869282075574283) (lf 11006148640)) (node (lf 864796144030826654) (lf 2007267) (lf 117658213859356) (lf 864796144030826654)))) (node (node (node (lf 1597603) (lf 15235326147) (lf 7986798647) (lf 116559775957036)) (node (lf 120407060603027) (lf 1071978771065200842) (lf 3490077) (lf 1035953265466703944)) (node (lf 1450151) (lf 14832853149) (lf 3457383) (lf 16644030584)) (node (lf 169328347742228) (lf 108203214782563847118798886) (lf 1008918473160097803) (lf 111061815083046))) (node (node (lf 1400971) (lf 47834058006599) (lf 2007261) (lf 112162266251316)) (node (lf 990895282651873420) (lf 6107619411) (lf 3424565) (lf 1026932873683042380)) (node (lf 24741897609229) (lf 69825364451407) (lf 3449251) (lf 16443490398)) (node (lf 12819194011) (lf 16712016101) (lf 1026943867054456843) (lf 12751257662))) (node (node (lf 1433759) (lf 981896882577490058) (lf 3326211) (lf 117659958689846)) (node (lf 53330676293661) (lf 186922681532436) (lf 3227975) (lf 119861129461846)) (node (lf 7449600047) (lf 1585320401457250336) (lf 963856087935844363) (lf 15972810772)) (node (lf 12684992669) (lf 13503584176538181550126) (lf 7895981168451274506268) (lf 130855843250256))) (node (node (lf 46731190509587) (lf 1695823) (lf 3195157) (lf 116561118134336)) (node (lf 12148121765) (lf 2040033) (lf 3359063) (lf 125359358771296)) (node (lf 3691421747) (lf 15504007331) (lf 12080021515) (lf 573472)) (node (lf 175926223028256) (lf 1859795) (lf 10469851164) (lf 175926223028256))))) (node (node (node (node (lf 286731) (lf 1153027620231151792) (lf 2007269) (lf 98967589650476)) (node (lf 10182981046450943836164) (lf 6375989323) (lf 3277079) (lf 123158187999296)) (node (lf 30239724199971) (lf 1558297154224275482) (lf 3440987) (lf 126459138850916)) (node (lf 12148170915) (lf 128108474179749) (lf 954868679756480523) (lf 91270471270436))) (node (node (lf 4630683653) (lf 46734412161093) (lf 16577781943) (lf 123156845821996)) (node (lf 14698111123) (lf 101553310987325458780586000) (lf 3277089) (lf 16643981384)) (node (lf 1908901) (lf 14832803997) (lf 3285391) (lf 134705744510998)) (node (lf 30239992635415) (lf 1108013067185963174) (lf 981901273039798283) (lf 999890383050162214))) (node (node (lf 81000834017446539126980612) (lf 57729259987013) (lf 1720444884563640382) (lf 123157382692916)) (node (lf 4228128799) (lf 14295916691) (lf 3424567) (lf 13691240524)) (node (lf 846773498580123788) (lf 122610245099679) (lf 3219847) (lf 1103509466014089296)) (node (lf 103366039781530) (lf 876621) (lf 15301640199) (lf 13153910852))) (node (node (lf 3288473613) (lf 44535388872717) (lf 3178765) (lf 1026920777712959542)) (node (lf 6644080675) (lf 52232641372183) (lf 3195211) (lf 126458199326806)) (node (lf 12819226791) (lf 15101305041) (lf 85770362912779) (lf 13959299094)) (node (lf 69823216672815) (lf 131407076245678) (lf 100066027552796) (lf 1071978764487606342)))) (node (node (node (lf 548899) (lf 1597507) (lf 8121147495) (lf 918828887084433452)) (node (lf 10256777044239291965446) (lf 7449862223) (lf 3195163) (lf 136352327729216)) (node (lf 10847144912193109417990) (lf 122610245001371) (lf 3375457) (lf 15301853284)) (node (lf 12282388627) (lf 1099005867796758692) (lf 119852807815179) (lf 114360215797796))) (node (node (lf 1138699) (lf 125908377182403) (lf 206716307161192) (lf 136350985551916)) (node (lf 18143888236557) (lf 14027440332) (lf 3326247) (lf 963882477557563468)) (node (lf 10994466657705893576714) (lf 69825498701915) (lf 3391859) (lf 16443031590)) (node (lf 11437512780695877238806) (lf 66527500755045) (lf 981902372551442443) (lf 114360618450986))) (node (node (lf 112161729912970) (lf 99739700883462732043010058) (lf 17248821441) (lf 136351522422836)) (node (lf 4228112407) (lf 14698569923) (lf 3408193) (lf 123159530176596)) (node (lf 3288719403) (lf 1008928926708908190) (lf 3408255) (lf 93467883945996)) (node (lf 1548461) (lf 630829) (lf 15435874315) (lf 13959299142))) (node (node (lf 5436219409) (lf 121509793849485) (lf 3326221) (lf 12214681654)) (node (lf 11476983971) (lf 135254830145746) (lf 3342673) (lf 14362329174)) (node (lf 35737416622125) (lf 7181492323) (lf 98960878764043) (lf 91269800181786)) (node (lf 12953575583) (lf 679987) (lf 918820093004709916) (lf 12953575583)))) (node (node (node (lf 1597579) (lf 5570617411) (lf 8523800663) (lf 918828889097732140)) (node (lf 10404368998033136959498) (lf 14966972619) (lf 3391773) (lf 14362001480)) (node (lf 127005875298467) (lf 990912328639266970) (lf 3514795) (lf 1117019159881777254)) (node (lf 29140480991253) (lf 57731273252903) (lf 1138760) (lf 104464745218086))) (node (node (lf 614411) (lf 125358554259650) (lf 2105589) (lf 12080185396)) (node (lf 1279039888305586188) (lf 5839167571) (lf 3244337) (lf 1008918473831350348)) (node (lf 1417261) (lf 69825498701903) (lf 3375481) (lf 2007110)) (node (lf 135252212596902) (lf 136904835916005) (lf 1008926169741606923) (lf 127555160834096))) (node (node (lf 1302667) (lf 120410282221763) (lf 3260675) (lf 8412634131997808754742)) (node (lf 14966579355) (lf 186922681647172) (lf 3547567) (lf 1117009263874359380)) (node (lf 4228243499) (lf 53332689952801) (lf 85766739034123) (lf 130851279847436)) (node (lf 12953559197) (lf 61030076833839) (lf 16643981323) (lf 114362765934666))) (node (node (lf 14161240211) (lf 990906280989769868) (lf 3260687) (lf 918839884214009920)) (node (lf 15369281699) (lf 2040023) (lf 3424597) (lf 14630600794)) (node (lf 1369129474381430800) (lf 15369789635) (lf 1026919677798285319) (lf 11140382752)) (node (lf 1581121) (lf 2023651) (lf 119857237147676) (lf 1581121)))) (node (node (node (lf 106663500726410) (lf 14161633475) (lf 7986667575) (lf 9150539918246993887276)) (node (lf 14698127515) (lf 1712209) (lf 3522845) (lf 15301640264)) (node (lf 15637815463) (lf 15101305045) (lf 3391851) (lf 16442818572)) (node (lf 1098981675319574692) (lf 108203214755541699262988326) (lf 1026932871938015239) (lf 114360350015526))) (node (node (lf 1663115) (lf 56630687899719) (lf 2007229) (lf 116560312827956)) (node (lf 120958896808076) (lf 102157552558725185994768402) (lf 3506485) (lf 126457528238156)) (node (lf 26941055082509) (lf 69825364451359) (lf 3473785) (lf 16443572328)) (node (lf 12013887643) (lf 136355080093924) (lf 15033171975) (lf 114361960628286))) (node (node (lf 1695903) (lf 981897982089117834) (lf 3350935) (lf 119858981978166)) (node (lf 10625756950164884652048) (lf 14295916741) (lf 3260743) (lf 8412724221582542372950)) (node (lf 12819243183) (lf 193520556703776) (lf 1008892084880637963) (lf 11006148630)) (node (lf 1564735) (lf 16040902862) (lf 774704904928591900) (lf 127558247841886))) (node (node (lf 46732801122323) (lf 5436465223) (lf 3227925) (lf 117660629778496)) (node (lf 15369347237) (lf 136354475983060) (lf 3424599) (lf 126458870415456)) (node (lf 3557187619) (lf 1876069) (lf 12080734260) (lf 13959299104)) (node (lf 175926222913568) (lf 1859763) (lf 136349911810076) (lf 175926222913568))))) (node (node (node (node (lf 548875) (lf 140750441922748) (lf 2007253) (lf 100067101294636)) (node (lf 47832447049751) (lf 7449731147) (lf 3293463) (lf 125357211287616)) (node (lf 56628540203047) (lf 1558297154224209946) (lf 3490139) (lf 15301689444)) (node (lf 12148170899) (lf 1099005867797004484) (lf 981890277923356683) (lf 93469494558756))) (node (node (lf 188423) (lf 55531042054213) (lf 16577650871) (lf 125355869110316)) (node (lf 8043492070650799079562) (lf 12396576851988690042896) (lf 3227943) (lf 1032264)) (node (lf 1908913) (lf 14832738461) (lf 3309935) (lf 2007072)) (node (lf 34638307581975) (lf 1108016365787996326) (lf 14227767303) (lf 8560289140584953397286))) (node (node (lf 112711552966797) (lf 57729796874311) (lf 1720444884563509310) (lf 125356405981236)) (node (lf 6375612447) (lf 14698602707) (lf 3522871) (lf 117661971955796)) (node (lf 846771849111306380) (lf 1008928926708973774) (lf 3416479) (lf 1103512766159634536)) (node (lf 104465551409306) (lf 876589) (lf 15301640203) (lf 114362363281476))) (node (node (lf 5435957261) (lf 114912724082885) (lf 3195149) (lf 125356540198966)) (node (lf 11476967587) (lf 65426780905495) (lf 3342667) (lf 1035945570495938646)) (node (lf 16040452263) (lf 17248821457) (lf 11543085067) (lf 14898937878)) (node (lf 69823216672799) (lf 974931) (lf 864776897476165660) (lf 8781695136252470034526)))) (node (node (node (lf 77978150488493595035746308) (lf 4765294659) (lf 8121147479) (lf 94565114118188)) (node (lf 1269787) (lf 14027448523) (lf 3244315) (lf 112157300195400)) (node (lf 12282290339) (lf 999920078253867210) (lf 3408225) (lf 15435907174)) (node (lf 1466531) (lf 1892455) (lf 123151745351691) (lf 130852890460196))) (node (node (lf 106507) (lf 125908377247941) (lf 25233924214) (lf 11543756844)) (node (lf 18143888187405) (lf 15034097870) (lf 3244331) (lf 117661435084876)) (node (lf 11745468587) (lf 53332690001999) (lf 3424627) (lf 16443113520)) (node (lf 104465887019174) (lf 57731273498697) (lf 1008923970718318603) (lf 107763951239216))) (node (node (lf 385041) (lf 99740291179273090748661770) (lf 141303889002688) (lf 12080627764)) (node (lf 6375596055) (lf 14698569875) (lf 3440961) (lf 125358553464916)) (node (lf 3288719399) (lf 1008928926440472734) (lf 3441023) (lf 96766418878476)) (node (lf 1548445) (lf 1639368545190641708) (lf 868359) (lf 14898937926))) (node (node (lf 1543675923) (lf 114912724033677) (lf 3162383) (lf 136351656640566)) (node (lf 15235113123) (lf 16711868629) (lf 3277139) (lf 123159932829786)) (node (lf 35737416605713) (lf 7181459523) (lf 918833285130780683) (lf 107762474844186)) (node (lf 12819292335) (lf 1666396739890462770) (lf 112160655638556) (lf 12819292335)))) (node (node (node (lf 1335443) (lf 13624713411) (lf 8523800631) (lf 112161729380396)) (node (lf 10671595675) (lf 16040714443) (lf 3440925) (lf 14630469704)) (node (lf 1035927981531652258) (lf 14832853205) (lf 3539297) (lf 16643981418)) (node (lf 169328347856932) (lf 61029808136231) (lf 8456306699) (lf 107763280150566))) (node (node (lf 1155211) (lf 125358554316997) (lf 2105565) (lf 8412634130898297126964)) (node (lf 120958896808090) (lf 6107603027) (lf 3375413) (lf 123158993305676)) (node (lf 26941055131685) (lf 69825498701855) (lf 3408249) (lf 16443326538)) (node (lf 135252682399910) (lf 15638257893) (lf 14630469643) (lf 130853695766576))) (node (node (lf 1433739) (lf 927853687049044106) (lf 3293443) (lf 112162400469046)) (node (lf 14966841503) (lf 186922681647124) (lf 3162439) (lf 136353669906516)) (node (lf 4228243495) (lf 193520556818512) (lf 918820090991050763) (lf 11140382740)) (node (lf 12685058221) (lf 69826438324303) (lf 1032203) (lf 122059750096976))) (node (node (lf 115460667555987) (lf 990904631520952460) (lf 3293455) (lf 112163071557696)) (node (lf 125905692565667) (lf 1843413) (lf 3490133) (lf 136354072559706)) (node (lf 12953460909) (lf 15369789603) (lf 1026919677798285323) (lf 96761721258016)) (node (lf 35738356162593) (lf 2023635) (lf 125354795368476) (lf 35738356162593)))) (node (node (node (lf 1409392645) (lf 15235375299) (lf 16712130791) (lf 117659287601196)) (node (lf 10671579283) (lf 53331750412361) (lf 3178785) (lf 1117018059967332424)) (node (lf 1908903) (lf 15101305037) (lf 3441003) (lf 2007060)) (node (lf 134153036538034) (lf 1108016365787996386) (lf 1026932871938015243) (lf 122056931524646))) (node (node (lf 1155085) (lf 98530627489893313900199942) (lf 1810621) (lf 117659824472116)) (node (lf 1302559) (lf 14430150867) (lf 3522869) (lf 13691076684)) (node (lf 3288703013) (lf 69825364418639) (lf 3506553) (lf 16443621486)) (node (lf 104466222563498) (lf 7181459531) (lf 15033171979) (lf 122058542137406))) (node (node (lf 1695919) (lf 1679437) (lf 3514795) (lf 8412724203990356328502)) (node (lf 1335331) (lf 1098999269653364932) (lf 3293511) (lf 123159664394326)) (node (lf 16040468655) (lf 15101321437) (lf 1026906483658555403) (lf 11140382742)) (node (lf 35738356211759) (lf 16040902830) (lf 94568469331996) (lf 130856782774366))) (node (node (lf 29139004465157) (lf 6376005711) (lf 3162391) (lf 119859653066816)) (node (lf 15369412773) (lf 1794139) (lf 3490135) (lf 15033253984)) (node (lf 3557187603) (lf 57731139018789) (lf 98964502642699) (lf 15570108448)) (node (lf 106115691421873) (lf 1728691) (lf 10470015004) (lf 106115691421873))))) (node (node (node (node (lf 286739) (lf 140750441922736) (lf 2007221) (lf 864785693569187884)) (node (lf 10256632915856606773254) (lf 6375989319) (lf 3326231) (lf 126456722931776)) (node (lf 10846928735012479320070) (lf 1558295504352788506) (lf 3539291) (lf 125352782151780)) (node (lf 1499315) (lf 1099005867797004452) (lf 12885426187) (lf 96768029491236))) (node (node (lf 319495) (lf 117111747289283) (lf 2039929) (lf 126455380754476)) (node (lf 1286173) (lf 12396644407632502292496) (lf 3260711) (lf 8412670172889455689804)) (node (lf 127555161342116) (lf 1826911) (lf 3482023) (lf 134705744511008)) (node (lf 11437512784544503578662) (lf 1108016365720846502) (lf 14227767307) (lf 8781650069469870669862))) (node (node (lf 94568470126730) (lf 57729796874309) (lf 17249018081) (lf 126455917625396)) (node (lf 2080595991) (lf 14430134467) (lf 3350935) (lf 119860995244116)) (node (lf 846773498580074636) (lf 8265145767599913156766) (lf 3359103) (lf 90169349013516)) (node (lf 1581245) (lf 827469) (lf 15301959780) (lf 122058944790596))) (node (node (lf 3288604689) (lf 114912724082829) (lf 3244301) (lf 126456051843126)) (node (lf 12013838499) (lf 12618104422856248672326) (lf 3178833) (lf 14362165334)) (node (lf 16040583343) (lf 1859683) (lf 11543863340) (lf 15570108438)) (node (lf 12953575607) (lf 974899) (lf 105563585773596) (lf 12953575607)))) (node (node (node (lf 1204363) (lf 5033730115) (lf 8121147447) (lf 11543314476)) (node (lf 10404098780955983101962) (lf 14966989007) (lf 3277083) (lf 13690830920)) (node (lf 12282355879) (lf 999920078253867162) (lf 3440993) (lf 136354877866086)) (node (lf 1466515) (lf 61029942616135) (lf 589831) (lf 93469628776486))) (node (node (lf 221195) (lf 116561924366530) (lf 25233924200) (lf 100067638165556)) (node (lf 1279039888305635340) (lf 15034097868) (lf 3178801) (lf 8412697194487219961932)) (node (lf 11611234467) (lf 69825498701911) (lf 3506547) (lf 1103509463866605616)) (node (lf 1107989974220161190) (lf 66527500755017) (lf 14362001419) (lf 11811733552))) (node (node (lf 385031) (lf 113813212455107) (lf 3195139) (lf 8265006136212335362102)) (node (lf 6375858207) (lf 1744981) (lf 3506497) (lf 126458065109076)) (node (lf 4228259887) (lf 1004422578034032798) (lf 3506559) (lf 111060070252556)) (node (lf 12953559221) (lf 1957999) (lf 868363) (lf 15570108486))) (node (node (lf 1812111379) (lf 121509793800333) (lf 3211535) (lf 12214845494)) (node (lf 8338730055520019054755) (lf 1761493) (lf 3375445) (lf 125358956118106)) (node (lf 11215908654132681342992) (lf 7181459491) (lf 954862082686615563) (lf 114359544709146)) (node (lf 12819292319) (lf 2023669) (lf 116558702215196) (lf 12819292319)))) (node (node (node (lf 1597587) (lf 14161584323) (lf 7986798679) (lf 954857686116761644)) (node (lf 10537361555) (lf 16040845519) (lf 3473693) (lf 15033172040)) (node (lf 1368229) (lf 14832853197) (lf 3391845) (lf 1032298)) (node (lf 169328347856916) (lf 108203214782563847118798918) (lf 963882476215304203) (lf 11140644902))) (node (node (lf 1269899) (lf 47833655337027) (lf 2105533) (lf 918833287144243252)) (node (lf 990895282651873420) (lf 5704933443) (lf 3391797) (lf 125358016593996)) (node (lf 26941055131661) (lf 69825364451415) (lf 3424633) (lf 16443375696)) (node (lf 12819259547) (lf 16712016103) (lf 119855223881739) (lf 107764890763326))) (node (node (lf 1695883) (lf 981897982156300426) (lf 3318163) (lf 116560447045686)) (node (lf 53328528777233) (lf 1531270608053633044) (lf 3211591) (lf 14228111444)) (node (lf 7449468967) (lf 193520556818464) (lf 954848888546885643) (lf 13959299092)) (node (lf 12685058205) (lf 69826438324271) (lf 6641602571436743295004) (lf 127557308317776))) (node (node (lf 29139004465171) (lf 990906280989720716) (lf 3326223) (lf 954868681233039424)) (node (lf 125906229436579) (lf 2040021) (lf 3539285) (lf 14630764634)) (node (lf 1466419) (lf 15504007363) (lf 12080021511) (lf 13153894432)) (node (lf 175926223028272) (lf 2023603) (lf 126454307012636) (lf 175926223028272)))) (node (node (node (lf 2483134469) (lf 1017928978064244931) (lf 16712130743) (lf 119858310889516)) (node (lf 120407194820755) (lf 53331750395977) (lf 3211553) (lf 15435874376)) (node (lf 1450149) (lf 15101304989) (lf 3457387) (lf 134705744510996)) (node (lf 134153036538020) (lf 9076870068535266394278) (lf 13690830859) (lf 127554489745446))) (node (node (lf 80999653353768227677749252) (lf 98531217821735768159698950) (lf 140753864720572) (lf 119858847760436)) (node (lf 2214846491) (lf 14698586323) (lf 3359031) (lf 112158642618444)) (node (lf 97318390292621) (lf 123710025195727) (lf 3539321) (lf 1103509465208782916)) (node (lf 104466222563482) (lf 13355938164155175485482) (lf 1117015860944044043) (lf 127556100358206))) (node (node (lf 113261375897738) (lf 44535388921869) (lf 3547567) (lf 8486511180285328752694)) (node (lf 2617548835) (lf 1761367) (lf 3342663) (lf 1026938369899003990)) (node (lf 11745452199) (lf 15101321425) (lf 10469212167) (lf 13153894422)) (node (lf 35738356211743) (lf 131407076245678) (lf 774704906270769180) (lf 130857453863016))) (node (node (lf 46732801187861) (lf 7449747535) (lf 3211543) (lf 8412724209487914467392)) (node (lf 125906229502117) (lf 52232909840411) (lf 3359067) (lf 136354475212896)) (node (lf 3691405347) (lf 6778560549) (lf 1008906378532012043) (lf 15972810784)) (node (lf 141300197744817) (lf 1108019663920054450) (lf 7527082324569524437036) (lf 141300197744817))))))
set_option maxRecDepth 524288 in
private def p14412 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17441e285668b8f171c1e085d0915b0ab413948ab86560c0a454c035006e0c7c05b44fb89f61532445c1d11115229e02581d9009122960388850819f0554067847091470ec434f48a1875e0eac34d45478a8e14ca44fc84d0fd912a642b8302801b12a40064447888e10fa44ec03902c2017a428c02510a1226e1bb889988460ffa44bc1e7030e06f244ac325008a02ea449c7f1088122460ed8204911f0cbc42a8357111b13f42a7488b82ea0822444c449087d221e162830e87c705840f84297852e0f8a442c26911070854117488186560d5a184c337061121fe15984f105a521f615f82dc90f703fc0cd40b9813602e243cc22d05b921de21282ea90eb0cbc1ab41cf839e03f40cf487382f207840d4487187f20e1410b822e90df08b41c4486d884a06c2435c1db037d21a6278832f0a1b14341aa486786ea006a432c32b0609218e18b885e90c30dd41b9801a90bf100c21f484f839610fa426c4cd03f102c603f80b0908f05d410147ff805e00b43fec0d9015d1fbe29b842c89bb0ad41834003804e1374258845708e2000c0844549862e0c4a2a1c01d004a01842a181730a8b11f42314543815a00fa1efc29107bd0d061a082c50619149601f852501b5150606581a5010d14e6191843e836b06d4117452f83e207342974531864210fa297c187038507ae0f5805e8a5b03542904529841a08f2293c0db00821496232849e8a4706d4119452182ce1ff228fc47b08cd14660ca84b7099607da289c0891002113a24ec46d0939144623688468433059c1f141b58432085c1ff416f82ce07c2031c4bf0969007e031801f027605ba0d6c1ad07ee06d20b7c02d02dd010e01680428a13009c42644e3804e138a055c061015514160a7885e82e703040b9408f805e023a083c027020d02460178090812700bc049403f805a00fa126c033049908f6014823c847f00a411f410b804e042a044c0250111022e012808a810f0094043424b8066092a020c02d008113ee29c852c89c314e427d44c38a72130a249c5450925101e298840688f714c423d446d8a8211b2269c54109c1134626984d0897b134c25e449b89a6126a27ec5130a2113d6289850489db144c27e44e58a2613d224cc51309311366293851e8947149c28c44518a92114222cc5090a490aee29182ba88a7148c25141c98a8607221f6c52f07d9114629483ec879b14841e642bb89da0aea006c4590019113e229800c880f114400641c9889e00320cec1c90339057e01c815e809700d4025438788060e1a12ac03b04a9096601d8258826300e40984049806a01221c5c40307150e26201838885bb101416e419f880e067a0cdc407033510c62008430898f00dc3f740a5806e0292103c4070ffd08061038437040112a626384e4891315042444455801a1154254417380da021a028c17300a10426013810888e711cc028404389b2010a1a7c2df069d138e427805089af135c2a184e284af00ec12b485180a22144044425b8076096a423c4e7054911b6236805082e7211c0b9484d909a0422295c5450a560fb242fc1f502e5213e427810a88df0034028846f089d217602e82ac89bf131c26f415d82ba0f8226cc4d900a1216e26681fa89d70ae41948302825700c4095446b89d6131c23544cd8a6e133222dc45b09d51156284845488bb117427a4859881210aa42bc54b0a03151428045378a7214da23ac47500a113c62a284f0907720ec0ca485588260cbc22245478a92151c41f44a58a621292429c83b085520f641e842a88cb150c2324849909205c2427c84f094902ae05f80ab00a2010426cc46d0a82118a23bc063027605c2023c035008d116e028845b08ed11c62388050896314c426c416f807e05bc23285430961135626a8050890314c424048518902213e298847089ab11cc400808688fb150423e448f8a46123a245c5430915129e2a084d488df150c237449d893a036a241c4830a46129a23cc49f0a8611e222bc4570951146e2a2851a909b12a4028845708e9212e0b7884980a2211e257854108d9201e3f984288fef03f440344c588121fda22fc45f0989211616a884389ea10b422ec45d0a792106204883f08c311842a3483f8812111241ec197107714d425bc545096d20e629a842c88c31184299842c906f0acc16a4835882e08ec173483380ba0d32418c3eb032d20be204842c81d303a400d482d81b20d5a415c2b5060520a620a8444904f07340ce44c983f206a426484bf8a9212fa0cec40103020672412c0d903f1208e15c83029043151c2a484b4903f05e40cb452d8a5a0fb240ec49509e714e427944ff89fe1524248481b89de20662a484fe902f0b9c27784f98a9213e225cc539097120560e9843e82bf057c0984813885220461aa85370a72143a1c2c4030709203e20a81e1034d203615982d29017039c07281c2901306fc0e1803901ca05840984807880e073c0cd48058396070a401c4db1003148c24147ff839206040cd40e981ce03a41ff47fd852e017a1a4c28f05590d161a4805b068903de07b801a8ff70c9421f45178a8a145a3fcc31d087d0ce619c8309050a1102039c07301691fde21587f588861fce29987f18a92151a3f7c07301491fb6207842c8fd70b04161801a8fd31fa41e280fd0c911fa607d80fd0c051f9e075815f02290c0619482b90601) (q (ReplayFast.packedGroup 6 0x93e0bc840f034d087e4cb81e91316267404a8037071203cc4c282c7049e087c1338325133f073405d424f864a09c4127805e933b00dc369c37506e626120b0c3fb06ea058230dc61b0da5266e01b898681db03b44c24999831a06f24cbc44d12f1265601b801102c1264e07989848cd31024207840b0cd126461ba80f30711262e17d88c5918a262a4c7c9790c29143627583290a192636496864c8c83188c320498b8c2a262619182dd07f221bc0918384930f06fc0e08039031926160e6818d08f3006c04b8160831b06340c7801a84b7096c13a4083810611e406d462d8e2e0f1431648c5845a185646283c3078a18524c1c29f0d41260637983c50c3d18ae38a83c50c5525fe1e186b092fb0f14302497b8c461bf22a8c551088518461e283c30c2125e620187fa92ef24e40f0855092eb0cbc0af4623878a188a075c1e7112e10940754879862a0afc43c49738e0a0ec435049718e0a0f24314496f8d660f2c310496d83c221524b5c42306f20ffa0b0c1c3037e05840984969853e0d52492c0d91249259e1ba80f3070d259621083fe90d7019c3f246538786194a41fc83f011a21aa4b1c401030e107c1ff461b878a186a4b0c81110b114660f08518810f009c043495f844a0b4a4aec54f08830f442088440907305e429588388c6f044431b495b87de0fc41ce48b191620b620d7c41f035d256611d83af085a14ec2518396925705e420c845092470dac1e8892290cf219c1c344e589fa13b4272841305660cbc4954951830e108c0d942d585660b5440f48fb86e2108c4a8483b90761fb2075c0eb11f5255e0bc81949113071c44445ff878a0f0c2ff40b9839a02e24aac1c7030e079c0df4637884623ea300c601079618da4a9c07f1201253e0bc894e8d4f0f0c1e086a692a304441d1490187ca24024a7c0f103292536024814692970b34051830e906300f40a342d790620b5a4a4c0fb028120ee0bc883a928f173c1e085c4928b0a34156491d83a22472496c92d0989096e12d828d04ed250e02d81f0928310243f7493f8d420f0434d491992321c5244fc1e1113d1436280850c927b0f04377493b87821c2a223c401088d216e42d842c927310540f0844289b70dac20584da81db03b4072838681af035c2884901885a22be29a84b709e2240216ac8af05a924de11083888a6f14dc21740b381b202ca474c3b311d124d62fc807f0da124ce1e8869e92630f4437d492f87a21b3a496c3d10c8d0e961d2853492570b4c173824106a924a616483fe90370ad426e881b05a5249e0ed8546924b07ec266842a908b0acc422488988022222491c23b072d24861b583d1077d247e112880c923b05d40a3484580fe211248dc3b5070d24661e08708908b1034422491787821b82400c8010fd924562fd807f0da9244e07d8388922303ec1c348e580fe239416c490f92161a22345c0d90d15243648485f892170f043424909878217d2483c3c10df124161e086cc9207191c1e8864c920320c416a48a38c8a0f04324452580c2149201fc067007d149e0308526819f009c06742e9881a0ba2290c0350a410eae1d588a286130ae4184450580ce141247ec31911f923ae00e88ea91270c9444948ff83c220a20b9c02502e522e60ea88b891fb026c18848fb830e06ba450c7130e0a0f1c35e471387860f0435b42e985660ba234ec417081a104c38946998d3a228434c408b8906022a47cc0df02aa041a403c2bf061d0f761bc801a82bf1024403844081d703ac0af43db87b601741ee403f815a00fa47bc32105b923d615a82d288c311842204527803a149a479c0c100ce2142081c42f056a1172043c01d005a01b406088eb00c2119c2318481080e11b4081808691e303341718088807f04ec01f48ef819a021a476c2cf045d0d960e680b486c70d8c1b248eb815a01840204527815a149a28fc01d00c2147a005c3f905b9000e1c9814d00ce000c11f8005001623421b2c365087d23a61b8838488b7116c15348e781be041a472c4f7097a066222ec45d05a5151e2a3885891c7103c470c853103d237e04d8187037d200629a84b7103d136e21484510a65000626d84b1100211c40008088815700bc05543a5896e06621d0c3a507e60e8228fc0ad0a3d236622e880c914b10242204893808a09da3f2c0df11a1031e01780c702a22292125c21104951f8e25b81948a3f010428f80828fc3073446c47a7856620d23d2c41f117914660bc85188f471f843d287a3071e1e9a3f0c7e50fc20e443f147e587260e543f2450b9126142a46ec1870365236e0f088290aa307dc2688550912b076444a48d98632235e04d80b491ab0c6421f48d386e20e8a468c14d0a11132606380c90991233e1fc83fd01dd23360c388cb839606fa3fdc1cd0ff5232618b825106812136426842e918f0f0c32a48c58d7a0f2c31448c387861aea354c3c30d5123061e185ec912f071c44b44ff89fe02ba459c1c7087d0f9e21283fe87cb0f941f388b2917f220c1c24185830a066a0a1c1d9008a050a45ec449086122ee11d87ca917300d401c80ff028922b607c819e8e9704ec3a54475842211ba22cc057007600d445643ed87da139416943d9864a09ca142c28507b2116423a48b787520e1a45ac2b505a912ee25d84e5106d22ce16a88b1832e22be25e84f68ba300d401c81448acf) (ReplayFast.packedGroup 6 0xb1c37b43f58df60cac3884203838e08120c0c0d3030106be1fa83fd0361046e22487a5035e046c10149b9905e202615c8808936f019c42449b584422362425c0d506991a6607d830e8907019c425401f815a007a0ebc06d034a075a085c1a502e6120c08540bb886a02ea1d5c69907561a8a425c15108e1041e0d28106847b07d44254001800208f24b2c2410a5122a6061814f08d9001e0038106887b072c21e446b85be0d4417d42a588d60a92244c85100020026004823c887b201406881bc80e301c42318489011d0af615e8964838b073445480ea806f00ec01c80370382071421e83fd062526ce190822d130900d601a8039086e05124d8c3f707f60e724d7c4370f0911d6140847491f700e401b81871009211e1d488fa8b8f171c01c80370752159c48883fb10091f8e0e888468a2f00e401b81cb0381067e1af834881f303e40cf400b864208b4005886e87d3072c0cb812f1331065e00d80a3130d05f61ba80f510dd01de0be8077032d0e9e1d383ba8703145c3f183e90701214e207885312ad26b6133849e9357037c084c14d021126a61368048934f0da4495405180d6014229cc40503b214e244cc8990035269620f84309263034c498401f83ea053c00f49a3857e061c051807491f3101447c48a586562292409c40d0652204a041c06d0182020a40bc80d0566205a4d0c7b907261e4a085c155021526760e980b6893f0a34155448b8916127a028c15100a1212e018814b026a212a48dc37107660e1a1aac28b04fe0d52187c371123506ae0128027035507ae0e3830f06260a4c10a81eb130d266e1fd838684ab0fe41878313043a095227dc4fb0889236646c882e80c7105403147cf872a0e443e740918502084411e406f80de02fc0484807862a201a46bc31903a6235a082c105073106fe0e681be932f01fc40f499585660b9a4c9c07f05b123e618a843e88ab002c1c441d781be115447c403f803a00fa0cfc1d7033d148606a8520850b00cc14244d5804a1352264c0bf099100060128000931f0304044498d8e2a0f0c360498b865620a24c2c035007609d24bdc03700760c4a44cc877113114be116838480ab073401b803900a60154297899a8593063400d8097059201d24b8c38b070e0dcc117410d86ea03cc086818901dd25be1fd83f30361257608680ee92830dd407a83868d3b006c04b898682431094090440b8d3a102a3fac32b0fe90d2e1a582ea8f5308ac16082dc8ce70f2c1e286728f0b00dc01c81c2817710dc05d474b8f521d2c3c24929807624a2498c0d5037d0a3e147834c87cf0b141f34929842a006a044c06d011121ce20a887291fb094c13848c584aa0c4a031c95700c621ca45fc09700e922ae211887707fd2266212892890ef06240c5801a836f10240db4461881211820c2c29f06b5060e0c2819b0306006a438c4250592062c1ff43d9808a0f62434c87705f51b96261854c8817102c37241eb83d207aa42bc10d0365210e1d6870e907f19a4214483983c207da19fc1ed03de07344ca80eb00be094419f88fc85530aa402f482b877a1892413c1e109512046195884087bb0ddc1ee4809866e1fd23fbc22705b91fd629a85330a021fc441f83028da721544a0854c8c830ddc1d1416782ce058c1d04629884a06ca1e4c3c9078218a2312c40f1071186e0ed84a988260ae419b84a90889184649887008a17023405a40eb81d60d5e4b883c5078218921a3c50b06ad0b1e195832f0db1064647f882112ad0606149834682c3064441540ed86520d5a075c0ed01360604075881102c20606076809b039a06044048206836f1fd4216416182c217fa07bc29304ad03b607680eb03021fdc07b4121858e0ffa07bc0ed132e1852076c3b902c206dc19284590c3608a40768641118a057c0db832508b2186c1108981056a0b4c27788190c5a0ed4046812081db03b40e681810386025c07b8206836f05840db44f590d220320dbc8270bfd064628184f311e905860c880eb02c211244c74161918a073442181b70632026c0908160836f210c0db86150c22210c4bd88c50242023427a461b8da60e12308c8430c2225ea0dbc61506e20c941c28459036d18463088615118a0484046815f0c5a260419583b510ae186a308c1cd030e18440468995118a057c3168981076a140c36984f3070a088447a43e383860f8c0df44f582be18b44c083c5076a0cac31384f512b9186e33588ff0d1105860b0861a90870ee407548118772048619284590241095614982548c47088c406461b917e21c41894619881e210c47a4601902210b22ffc5ff0c0118460b08809070d11762018371113103ae0758614876b0ad445543838c2225ba0dbc229036d087e1148388836f0ed44c9838682bf1b441e2861881d70c940758364824307340b08385070e08a40c6880881d700dc4ce80eb070e0e14114899281d70ea404d8997131623144ce81b7024208841da80eb0c56057c33484290a6a13c447a898082bf087c31686d1125e057c19586c6843f188c36441218712048410041b7933a0ea401b8997118a076c0dc81b7043e08841148383076a2614080845d0c922634315445d83ce06dc0dc81db0136186c3158669085214cc25f845d049e0ad432d498581de261230dc61b006e261407781011341117622e842e934310bc29984bf0cae))) (q (q (ReplayFast.packedGroup 6 0x192227fc9050da112ee35883c30de512d634c8614815f023405744b38caa0f0c3354489856617c2216c42d078a1772216c15f078a01fc400860487630ec432b442583a205d427f43b192a6178a1d7c6ad07861b9a0b7c0d102dd02760e580171332261c096809d00bd022621383a901120ebc1d5848912220fec43d43af81120ea421283af127e0ec407d88c307150ec61fa83af81120ebc1d88703084a0ea421680fb071608b443844258112122425988670d22022449f80fb07520e2c11084250bd222544084425884a05e425a44b3891202241d483b1075e1c0c323894101f624441c5836706e6088425944b580fe22c2259c09f0cce05e420786cf0b8e10841f682b305921b8a244c3f5085b0ebc0448626884b027c3284421884a1b3a044c4210d32022449f43cf879e182c1e1860c879f0f141e5868c8113022417a83ce884318541d4808906ae0dc429743cf879e1a641d483cf01120dc42978614879f0ec404f86650df20d5c1e786850266170c2e282a112a217d2150c7ed0a7e134429e84fd081e209406c81dd03be216c1ad82a1053a21221e7c3b102ea027c332840f110e191421681790a6a14cc25b84bf129e0ea40938101034e0dde0ed82008113022434c837701e2022404f87e9073f20ec4be866a86ef22dc044424f896a12fc40740e980fe12ea044c089013e109c49f874707621c2c37086cd0cca17142e183570266093c34281e10fe603a4420424f927e07440ba89e509fe1be20dbc8950e2502260448171910e0d5a074c3d70fda14fc26887f30516227c41c80c5136d026611186b6811302244f3870a81130d5c09982df13c20264074882f0a6a14cc29f84b70fe212fc268868511fe1fcc145889f10720314033815102e212cc24080890aea15cc4244089903e022443940e9813e199204cc1cb0842027c2e383a902ea13fc37c86450cca1b34417853312a61fc425f85f5040212240ed81b7049e262c1e781010dde0ddc1cf812701320b14074496f8036218409048c3845a204643883af102121c6461870c90cf18cc1d78646902325bc350409f90ce20441d786a50d420f44349809f08c20bd434b48119022027c4ed870d10e208b446148719022276c4f680fb0c4d219e177809e908f0f143014815863e205204fc811013e211c36783af0d21211e4238871075e1a4c43386a092df0f0c347486793b60ea41e288670c1d21c637189db0752189c433c0fb136a0e2a40ac44b1029211e38883af0d49204642389da8c830444469462990ce18e2212c9530bed027e4ed809f01f6190431383af07eb1a841e2860e813f276c1d4838712de076c32082f106e60fec1c58967084a100c2e381b50036027c1fa83af0d2e1a94408869487eb1c4437883f51081027e4ed83a9070e0fec314810f0b8e0c5c464809f00bd190620183a906e2044432088710b8e0ea44b3801a93db0ea41c546278e1a0f1431348b786e222da433c3c30c910e1611483848e0f0e2c114886687ff101415f83fe8d731c1c35c49eb83da07bc02f49e9869a034c189460188120cac30049e787621a924f2c82f09ca14f24f1c0d500bd27861d8893e93bf0f0437349dd831606ca4edc107084e0eaa4a8c8951141041e088895081330264083463783ce18da230c32f08c11fbe2fa86cd12a6191227fc44b04110c1e27f8306828b07640a2450f81da143c20687ee882f0acc20b836907d90516022814493b30f0435049d7839a23524b9c32b060521f618a887c91bf073446f44c7857e131a3bac18b10d91d1e4b9871480a309fc0284489886610ec1044135826a1d1a002c06b0ee90006244800500011dd6034877493ab072c0de42dd8fd60b7244cc1211131274616689d093a70c7c1ce49d18596006a460c8c10bf10d1e2088346939f0ee44d248ad8df21b84197870a8117037c045488783aa22b2308c6110df9041e16680748117032c0d2808b020d016e02d82ac8a63101429847f38fda1fcc49c409f813e0d0e1a188868f9f1f7c3e7879e89af00c40a5847087ef271438c40918496135c048439f87ee0fec1cf4273808e09ca4e6c6a90da125ae19388688ecf0d9c1c444cd83f2133442c475f878618e23adc7670eb60df43af493b92761c5a345c665078219aa0a9c15502a61e3a2fdc6ff0d1617ea4b2c32f12d124f649e86f2873310441cc410782aa041a15ec4050579092e140824a92b309ec4b2437788420dda3fbc3210fed1906210864080df02a4037405580260152205c42708151a760e6869c91fb10344ac489d862e23f2205c409081515060c4896a83030c2c0c044a585de2212003c481094a001c2a04231842a09a411841ff81a222720fec1fd03fe10fa261c4c3034d2236197896d111a20b2077c11301dd142e09781c286070ad428583029397100c3fc49c9863a213a4a4c1d102ea25224e3c1630fce06f24e2c70f07a21c524e1c291055911de25284b308ed0e661b583d1073127060808169024d1e961dc87a482c7058c08a431b8636111a4dfc1e71167061c43641378182036a01ec03d026e1d2a00cc0150032219c1194843889622ca23ac03308e91c1e1e383c30e0d0d1e195834687570eac42183b1075e1c0a421c8430e11087610e82589043255c4108938830707540c1439d83b202d21bbc377073921ee0ea887a937b0ca437549bb8dda) (ReplayFast.packedGroup 6 0xafc3048215062502be44d83dd1155010e021866b008602bc0c180f912fa075407f4183830a010c3178043015e060c44a83b0830b010c4be4183808603e44be80af011f26cc1168321011d03e6021868a815f231c021c183015e060c07c8043081e022432481850336214c21580f10a6a002c25b815f132e17e20c2c0430c9203e40c2818303361a242078089085614fc2688533097e1fc429a850102f220f442980f100160c7c0e281cd0fc202d4046809710c20e244c0862d02be088415a84dd03c224e4439883911b20ce403d803303f20544479419b81f218520c2c185015e060a0c2c04301f2060c324840f011210ac29a84b712ae03c407581850a7a13f40cd83cb027a068c00585f9132e249436441a381120e0c49285ea833718842ed895301b2185c0058477079d061630385e512a619dc005867283070d5c07cc887030603e4021840f011219240bc8185033624d441e419b8a5e20ea0c2c0430c9205e407c840f01121a2441e89350bf20bd4324808902f2103c2158533097e06ac29a8493026624fc3a386fc8307221c2078089085614d425b80430c92061417a8182830b06144cb89cc830b010c07c85f88307060c02180f90d7a17e437e840f011210ac29e84fd01b2061435040f9912a060c2078089085603e402189d306a214fc26885330fe2029c2e685cf0e2e026c0f0893911fe20e437981f90516019c0a8833b093903e607c88a10336010c04484270c92214c07881b703ba068c37941b785de27320cdc1830086103c044842b0a661fc40cd8089075e1bf44c187e110261bca0cdc6b30d7e25b4355418380861a22047c17d05b9010e0c180af0336023c02182ef078a10b4301419b80860bc404780ea83070d5c047c08f0396066c07f80890086060c0cd82ef036e103c21585330fe2087c16f82070d320e6a103c40f085614fc2688533097e1fc429a84b7103e265c03d85610bfa078441c84cd127221cc1eb8206843f0b7c2f7840f085614fc2688533097e1fc429a84b70b4e1b5c31d81e11072133449c887307ae01dc103c3d511e5077615a86190c4a08843b3419b8336221c0db840f011210ac29a84b71212265c451419b80860bbc482418385d2023c0ee81cb121603fe07f819b03060fec10f418381fe22e40c141dd85d2010c04482ef0bce06de44a808e8353113442f408f80860bc430a808f0d1a1c4a047c08f05a20bbc021408f81f21d7c0448043011e0bbc3f6853509e214cc213885301e227341e181a906e20e2411088f503461ac20d4c42710e20dac49581a3056a1ac2047c04305de171c3f68535096e022435383c3078218d40bc8853103e008403d83c10b36167405387ed0a6a1404299840f0fc21abc15a845106da0dbc1de840709ba1234264808e8347100c22689d68087010c07ec171015f03f4103407990c224da021c043108e06a402180af0d32022403c863a8087010c0d480af0c26022442980f1036e057c1878953034506de0db89530d32068e207842b0a6613e429d84a30be217a40d185f6836f1a641e9409380ce127203cc40f085614cc27c853b094618f431981a30c8d010e02180790126103c044842b0a6a225418e8501078a07343f0861d0c3e0c0c19b862c812701e4057889502bd01e60d4861301121854207842b0a7e134429987f102661a641e184550d85010e0578613011206dc19682a1108e0974099840f085614f427e853509e2124c2bb85e10c8618f431d857901b220b441b880d109a216c1ad850f04fa0cc4011807903ba01ac2398043091e024c3fe42a1865a02bc0d48613011210b4207842b0a6a14cc24985170266103c25f817903561a64210836b12560a844a98488854317bc36582a10d210cb60db889501d506de05781b705a31d7c1e189cd12a617b20dbc1b70ebd077e1b382d10c4902be17a80af0352103c3098089085614f427e875f045a077c2f086430c7a20b4194887d0c7d077e3af822d131102be17a8613011206a442980f10016077c0448853081e10ac29a84b7103e008429984bf02f206ac29f84d10a7a13f424983c507860ebc2f686b5010a20b4492882501b20c9c196832903ba0d6c358806b100e010c05741df811206a442980f1001606de2078089085614d428083c3075e1ad43f086b1057220ac18041a98cea06a41e087ee83530bd41ab88a3081e184c044842b0a6a14cc25f8179035604cc24981b7127e241c3a38908810b077c04281a88e8f1ffc15046138c260ba2346c0ff040d184e44386130112242c2f38631081e10a429a84b712ae03c400585c68ca7076c1f445e78c62103c2158535096e179c4cb86788c27171c44a82e88c130afc46288068b930f04329457384522272297c0f100150af61b882bc8a2f16f43ff856087b3224c49483d888ef18840c2861288ab23fc3f98573113e20e41ea83d7018a172c2e489b687a71b5c2b986ce873714bc49c864c85d30f1430441a38566103c1b584db04760e6c0d182e8820b0dac1e98104813b04bc467401986461152007c00f01390046008801881730c6405c438586e60e12160c2c10fed11d60a6847683af009c0eb41eb92f607aa064c02908e901c60648070807b05a401e419780ce22a201bc037032d0fa628b83e88ceb25441ab460d82ea1852305c4370281171e1e186748ae70f443f9452f9206)) (q (ReplayFast.packedGroup 6 0xe2c201843f03460c5c2e889cb035224441f98035086206fa01ac043023200d20dfc699112a0fdc16d41a983a205d40d1408b911603ec00586990772070c0df837507e60fec1fc84030396213c4e5831705f606a41ed83f705be072c4e381fb04de0d2c02e808a85b70d1c37f408b8f1a1e843b4808b0f8109be06982ea83f7072c46583e301aa0baa0e1c1cb01f617440df83f310c204744ee888b008500360148033001906fe20180fb071204940e581a2837b245432541a3887e09bc0a34195825e006a059c0d909a2126c0fd81c3016506163ee81850ed101d61fc83fb00e905de16d8232827b19b40a1866482530bf41a240b5803621dc42b409781e22702048c091016a02243514095827a07ea049c40312dd0246352893f012619c41c285e90806205404883850bd203ec0754091816a1a8c02a83850bd20c9412e8403012619c442c85330fe214ec25185350a3613c420488430d2e02541b383710d3e068c35080eb072e22942308145012204a41df4095870a17a405a86a300aa21bc1c48691044223d446b8694812702d435183850bd2164c0bb893f0126076c0f08651030e07340de81bf012e02540ca805507ea04b409782a907b106561c285e903b607843288187037e025c46f8695039a06f420180b50d46164c0728861113226e43494093870a05dc1a880b50d46216429f84d10b22163c2628547099a07dc0a8828b018a024a0bbc0b503e6113434b86a310b214d425b83850bd224fc07e8633071e06541f58177039a1f843fa8694871f02d435183850bd203c44bc8054870b0e1405a86a3071e074c34783c707961a6c07d860e871f02d435183950d220ba405a86a3072a027c1c78650872b029c4ec80ff0d350e3e348807f016a200435140b5927e0e3c05a81db083e061c0d840b585e60e3c05a87a50ce102d61c789cf0d4a0be434b869310aa153c27e854b0a020cbc21a843705ee1a4441685e912e602d404d8694871f19441c786a502d20e5433880fd0c660e6c179869305f20cbc34b439b8d4a07840bc81a70322040407883b9024d0e562248391838e08221c7c3f501f60e3a1adc41d06b50e3e328838f1236068c1ed81750f690e3e07e86330d4a105433881e10a321544078891b0345069e20a81a70dca20a21c2c0fd0c650e0e27884b703ad0dfe07a801a86f301b44774289872a0a244684377805200cc1408470850f053447341138d0a17d406c86f8813b1504089809c801311f425382e3050e0024478436d85160a243e6435b876610c2077c12f01dd06a617989bf03960d6c19281a886b70bcc37f82f3137e1a640e5844d07ee217c18b83478e321bd438785fb068d0cee00d83850452048c1c443398016015218fc253063d0cc620f83b30c810cb61148876863f0b2c44e8317051e0c3213ac275055d046e0c381e7038e046a181c29f09e9066e37f819b0d45003e4f5800e85af02a427540af880a0afc0c380ae8027004c119898485a30dec48742558286010a100c17504aa0802164c0970169050e0f5822b07920114192899d059206e40ba814285930f24100c175040109560dc814284570dec45041eb808602240f5837b127507ae1e080fd0792216429a84b706f619242fc81eb0d16265c36886fd05de05d437383770da507ae21283c883b3178431f863b0c8622d41da80a91101075e03f819906fe0b5a0e9c055114106960c48644820b10640824007834a001a077c37901dd055601081d6800f05540034189878e18e20bec1d311a9015625a8018806b0fcc4ee8860803307ac12a8189006a015400c80ea80ab07ac0448055081610bc29e84fd0a76128c181833080ab109c0f58189011210bc29a84f104aa0154226861503b205f4196822107120dd41b982c883d70bd40f54019830e015400c822b031a0dd4097895c80e707340c3809700e601d20f5c18904aa015430a831f03d60b441c441eb85e2102c044842b0a6a13c411081ea86631ab436186bd0d1e248c35d42d1873a025c430425585a20624044825508060cc436188710c2a109c226842f0a661fc419c8315109d0ce635e83d10d6a2294358433185a20224217853d09fa0954177830387860c0c1d786a112ca1bf2168c2f504ab03f404489cd0c520ba446041eb939a20341d741898c1a07aa077c18901dd07ae01a80f983ce080201ac4b305a2185402180f90069077e4c186fc806b077c29c8035003208ac0c6812f129106360c687eb117e006a0efc40f01fa0224215853509e218a447080fd0c522734196822103be0e2207cc2d100860c6404d8255071203e4117821703d50cb64e688f509750c0e1e1871685d301fc1f288af08510b46021861500922472125c6cf0d8a08ec34840a5887a0292006c211001a092a163c6050796195207fc87901fd070e0b4883081a306f406881c284eb251413a405d80ba250a150c6d7125e1b4212dc4150886130c2a641cf863a111a0b8c1cf02e1026604c86cc843f1d8c3dd81a50f35081e1b182ae83bb0c8c19282348347068c35041d5864209d20e2c1c507220e4c3e841c58f2e0e3c3d041b78f7a1d940d2879c8213037c23a8108830b0b8c3e84183830606120d5c4131245068e49986a483370a7c36041858dba1c0419b89ba83070b1c4de89ba82fb0c6442f40ff936608b419087a904b60b740be804681f3) (ReplayFast.packedGroup 6 0xcc26e83010b41039e05585bf0b66170408d857f01ce0bcc2d640e7882a00bc01982b9066e0c2428184f309c20bdc173858d0d9608ec406891f0b96088447485b8815700bc01685d30802112407e80ab0c860bcc17b85ad0b1a1b2c444817d062e156c2cc80b1103a188a055c0fd08921004073888902fa0c5c07685630aaa0bcc2ac80ab0aa503b618c83150aad039e0e38449111223e418b80e70b4e00bc016807f0162125427982d9106e01be179806f0b2d039e2be856f0ada0bcc2b880ab0ad5039617b85a681c7011413a8892814b029400d40dd8eee1df41be877081b71ebc3dc81f50ef1035e4c688950c55034e38e843e814b039c07280a5101502fe1d68090816f0b5c07640b3842e05da055c223060502a60e682c8814f00e4325408588360212050c0b309ed02760e6878508f1024e04f842e811703c419c403581f600d402a4083813e2162040c449040901c60ba80f880c3018412889ea80df088c3494065838a1f3a030c1cb0a920ff428589d0809706543054049912a022a01cc64900c20124044842f0a7a13f429a850109e2012c3af803903b21932030c089009618fc0308043030e211c0e5864d10b22024178863c80c3228c20181c708961fe43af404b9146013c0258054809f022432483171146097420180490c7615dc2bc857b009a178402788430c8619341e2860300c218bc038863d00ca02841a1406591920194037805e80e3216429e84fd0a661fc442a832f12ea21d427281e303ca25841aa80d680df071c09681e90381019605181c708060c5c421806507d20dfc0fe81b90281019618b82290ae6094c18f83410559018620183171086061c4aa889703ce028c050812f07d2024c114831e809f228c32483170806109c2bd8043108e213c226864d009e02840f788cc809f072c0c3804f13aa04bc09682a90ae600da027c1870112192418b840303b607b42a3892d05520c9c22e8573129627441bf809c809b100c44a80eb102a010c0c3833f11bd012e07d85fe809301242ff804b0c8a0124045404b83120126451803901fd00ee14d85728073192444a8846804707441928045040202da00ec31d03a500664d087be80031dcc3aa803b018a00643cd801d00d20d4c3a4800104ba012405380db09421204152879680031d743aa806d007600643cd835300d200043cc8283054e13a43cb848111e1006600c803b018a00043cc87550f2e008c1bb848104de07fa011c04b0f2a00043cc803b05061d540338791024a1d743cf806d0486019200cc0190f2e09bc01d40198eba013c0a480010f32012c3ca820f0eaa008c01d80c5006601b428980a90e92006401c87908033037408f878301c200643c7403980021e640a7814b02a21e4c3c787a100720a441a882ac80971d743aa803b037e263c24084a100960184026813706a200043cc80a90e9209b4157406180761d740df875500da00043cc8283018a00cc395885100c21d2413688a7040d012e3aa80a7015a26a43a4403b8f3a00043cc80330eaa1e5c01482810422024401d879b003a01a4122874903521e7c09281230f221e0c3ae802100da012c3c985210f42054426a88f308de106c11d82e102fe038c27d8284809700043cc80330a0a065c257403b833e1e7200ec755015a007200cc13f026100264f48344800300043a487730eaa02b400e828d00de127a000c7970ee6012c133879b04ba00643ca80010ed600bc05f8081010601c4004803b0292017c06a879302a6053c3c8813f008d020e000804b04d60d92040c24104f600a403485108003002401d807101a6017c0a4830b0096099c3cd80190f2a090413d877300d21d74060834f000101c602582670f3600643ca824104f61dcc034825d0f3a0d4c15184e9096201c2004c04b04ce1e6c00c8795048209ec3b9806904ba0a4c3ce83530546139c004875c80971dcc24f879b00d2012c14980808097127c3cd877300321e543aa804b05be1e5c3ae827b048214a4401898e8097020c024804b01560d741ce830b01ed02ae0258049010606041ce831904ad020e3b9849f0f3601a4040c79d018a0d4c04080db014e0122040c79700321e5425084b10f3a01c6137895880cb23c4171848709be14a200cc75500321d24132801d015a1dca020c29502b90066134804b042a08bc11882f505ee1a6407d849f0032066c3cd401d8eaa0074036875c803b070c110879b00ca1d543b9875d0f2e09ec0408799042a00741308040803b030400e852701060974476404180761e6c032835106a61e7414981810ed6010414f8090808300943aa801d008202ac038814913c61e4a040c27b004a019400e802d04be0844020851f08ce118c23d8481080e134c040898f02f6093417082e506de0fb20e1c79b0f2a1d5400e879704f6098c12081c284cb099424f4261842a0b7c3aa84a505de08bc3a4877304ba23ac3ae84670902263a054c755131e11fc232826111d501be3aa826700de1d242348061015a114c05482ac83ff263c3ae40a986a20d7c06d80c50f3901be3aa825d04ce23ac3a44039807214b43ce875505221dcc0ff8067018a1dac05482ff01b6122c03742a58eba01b4478426f85c61d72127c245012107ee0bc824f103d070e03282a5008106fe1718796835303043ae41a38e3e10fa045c0fb00a900d60e580fb0116)))) (q (q (q (ReplayFast.packedGroup 6 0x1bd2016c2f9005900de1128090806317cc018815d0d8d00c617a802d8dda17cc01b803901fa18fc018867d005a078437b402d81b207e426584b7132e00b201bc0370cb500e6018803700861bd201bc0370dea00e4198893c807300c433e86ed0be6036437b86f10de60f6c1e8877e806f17cc21380fd130200c422681cb014e254c37986c70a6225fa018c031130100ce00989c8806300c4019844b03ce1f8a019c6ed006600dc379403380660d440c14037806200dc37a80930a661fc437b84410c6e1bc2019c0370dea03f401c82ef006e00cc37a4037823600c601b80310dea07ac3774031806e1bd4027865b0be602240458030809f03f431f403781fa18fc179802d0db2196c01b85f2805b0bdc3634013805a013c0cf801312b605dc2198439080610ec200840501220eac3a287230e5e1d0c3a0815104fe009403582410e7e08d412e87270346030403680b108d602e2016c0cd005a1cea066c40308020eec1c68123002605dc08e87290e7a1c8439c872d00020a2c06680e90e49013e00983ef0802047407c40138026013c39d89c30e661cdc2008091080a00a417d82df0e42034c120873081a710e4201843b08661014119820b02460474069872900021c9401080df00da05d2027c0130802024421c8403087610cc202873304860914398873705f608d406982df0e4a1c8412e817d131e1514475401380261cdc048804f048a1cca027c1770e5a004c39b806b0806100439d83bb023a048c1c680010e521ccc0a680df04f6013c39280c10e41004e14881770e5a100c20082ab0026048c1dd87290e6604741c68001021226ac38d817d095626b410684df0e6a0a041af8157047d004e202840308720a44155801304ba0d441f883ef087610cc200873b075605ec0be83a302ca017c05e80d30a4e1c920bdc73b0122090c399402d8802100c01640d581aa07c20bbc11902f60ea420183f107de10040bb417d8e6209b438d417b824a1cea0bbc3a30755055e39c82e30e4103b638283d10e1502160f084c10996152c407808503ee23fc49c815700ce0cf4076417581820052045c08b10a5057604480fd05d200e209ac0fd007100ae01585fe805f1d2c01781350e9905564c088f502bd054e2fa803905d21b3209cc143034a20ec09c41498112074c078885302731724331413781e203f40964131878a17e2096c427073e029a02bc1791161014e029805706990486049883e819f002c17d40c5927223fc14581e102f2134425e845f03ee07e44ab880f00ce031406740f58f520632077c7eb01ea03ba07cc3f108060e9a00ac0150a2503de00a828881db005424e40e9802a21aa073c0150905039600a815480a3005402840cf802a1f9205cc01511e502c600a845a81570054067409b802a214204ac015089d020e00a81c881030054236406f802a11c2030c015080d013e00a8508807b0054271403b80ba212a01bc0e9132d00ce2f9803192a61b1a017c74b007a04e43c3402d81122462015c83b058d005e3ed83930f99005600a83c10b9d00562e780150112005c29b851c802f005c00a802b03e6010c01685cb084600bc01985c50baa0dc404185350a02061c22e80310b6a137418485a7057a16ba018c015058a01341ff85af0ac2169c07e8845009d00b6019803112421752015c02b002a10bc04480148057161c4a380fd0a6a140425b8493005615e42c080e7002a00bc016895701e2015444a800b0ac202c42d3402b880600ac0178033030e225c4aa81e70af2173c1e28565025e00dc2b0881501361a742de85b506e604840768304806f00bc01680b10b4e023c00b401580de161c01b80150ac900de07e8579010216f403085d30ffe125425c8037033201fc072403780c21ffc24c84cf01b2025200ac0370102005403080ab00761b2a055c5b30ba600bc019802d09ba141c24d80b1033a190a01bc06100de00542e9802f006600b401b85b70b12036418382b5057216a417685b0806f03f400a802f006600dc3ff8491103221942da4037802a174c037802f006600b42b4858510ca141c24d8036802b00542ea40618172158201dc2f70ba500de05882f70b05005600a80aa802f0f0c2cf401580de161c2e983170396111c00a82cd059603da00ac0f90076072c037802b002a005c0c780a3006e24c403083e2807703e419385d3062e072c22380b90ac216f42e7851701ee036424d83c10a2a171401d835881f3174c18b81cb088e252c186825301ef174c05c802b006600c42e78517092e0f0426c85c512420dfc07b40b98ba601bc17c80b901d503b62ea832f0b5d039e2b283c50b9d02e644a80e7006600b43a780b9043a096410d82f312c602e407685d48173039c05c40f79236172a076c587005e16d42c088270b5d039e02280ab8b3e0f0c2e7406f80de020617c85d280df02ac07385d301fa01bc17b85a30b160bcc2d584490b6e13942a7885503b6080a037c2f705e61124200802f006600b40768507093603dc04085a1103602c403787fb0ab1020622482f7038e00bc04085a9112212a2040c3290572112417982f701da141c0e3849b0a061384279802f006600b440d80b1044203e42e588350b2a186c04040f9880223a4048895f0c4615743fd859c81ef03b428184e109e615c42b5856f05720ca44af87a70aea0d6c2e540ed805e) (ReplayFast.packedGroup 6 0x21436b80910d9619e444686568133002c17c86d70d9602540058091030e19e406c841f111e076c0d8409580561b12049c9df0dc10246048800b0892222c45e83f3038e082408f838706ad02460058449024a0e42047c41108261b8a045c32f0df502261dc800a810b0be4005405981fa1932015c2f30015008e3e487d9009a1f4200dc2f70015003e005841d0766234a006c3b70017006c006800f01fe002a00ec0591065002e007801d0d32008c00680fd00160f6c015875880ef01dc3e94081806e105a03ec1dd133d01e63a887b102761e2a03bc7d505fe1dba03ac6e3017e1b82039c05d055901c611b809080ab08e4048404d84820242025c247012101261218090808708ec048402d862200b201cc313005900d6051802c802b009400a403383c2132c04281f88017002c0de402b80162712011c00b0e310076005862a8037002c4c6400f80162462006c0d70017003c006800b045a264403e400f8c2a002c0078022802703b4381400d801a0d5c005800f859e003c00d400d8046002e0068427002600d4015800b137e0bc4226400b801a004c0058089026a0ba402489010be200340098699081603ec01a80750a6a13c40058135012210dc21382b3101a088448983670a560bec01981930f1609043c44013802625440064013811203f4007815280170034009802b001e002a009c00f0d990036044800d012614d400e80f102be12dc09a8013033201fc075804a803b18b41ab8013084e00741c483f907f600e443681db12d6151a01cc35700aa004c21380ce803b0d5c02a8013084e033c1ab80550026057c1108103005a0c5c049853509e20b4c158897b065a18b4213803910c221a419389270ee9003609b800c8027007402180130c290076316808910b214d425b815f06ae04d400e80f101e6066403f818706ae18542b3831d00960274039837306750076316808910b214d4278815f06ae04d402a801d05d2159c025804d02aa01cc03c404b82621772009c31d0025003e115800f026a0954049853509e212dc1bd804b078224340eb86d0809722541e4400f8792095403883c904aa23ec0e5809f012614d409a808b04420e040788081028e089c298804b001e09b4134842700ee11341ed8361053102060b483c904aa23ec04f80930a6a04d40458221070203c404083c105de0dec48686e700e2103416882f5124a1bf2040c3210101022e19083c90396095404a808b008a023a04ac3c9112a0f240e5825511f60254160887d11ee0b0c05240958792072c0a0812f00f9023e0c381cb011604fc40280d1098e23da045c1d504ee0a3401982ac8103072c0a2812f0102224c01980e28103089c0c6407d8642261416e404f861a00b2018c7e10059006e00d800b0d9a0bbc370809100621c0c11d836b11420bd4027870901da23f2027c7030236013c1ed80ed0f0100c617a82f70061013e44a811280630bbc37081cb030e1c240498031005a202438540318e12024c29987f10df20bbc3708187057e00c4027893a8017006c00581cb012201f434c86cf06d6020436a80890dae0a8426288fd03b622cc3624081839e1aa203ec00b00e201f434c83db05420bcc12587d080fb1b2c0e586d501261a6429986d7054211344e687f1114a218c016400b81f601f417782f701220ce400582f50dd21c3c0cd82af1175006e38286d1003604bc086401b811e01f417781cb00360c6c38686e7012208ec35e82af03be1f2a00dc2ef0dce23ec38a80fd014e015404980f10a6a14f428084fd0102022c2fc82f50dfa02dc016831513461ea400d408b864603d2040c3a5012501f647d818701de117203bc3c100ee01f417b86d080fb0f040e58077039e1bf408d82d1012203f4112864900fa22542fc407d91ca01fc4c980f1014101de1e0837b123201f4368889500ed01f61bd88fb1232024c1e081cb030e0bbc373893b101200b44d180ae80ef0f042fc80930a6a0dec1c180fd114501d6049800c80d701d443040138026210a034c0130a45018600981b48073004c1f3403380260d8a018c013113500ae07d800c8047008c015803101fd00ae011800d01e203f407d802a8063008c0248615001a03c407e8895025900360118055001a22540758013008601541928842801b008c19c809101fa008c044830f001a109c09085330fe214ec2518535096e0a8433480a70da21b3c2f786d70b4a195c1b581ab073201dc4ab881f00fa18941cb86c501be084c04a82f105762294365400d80460c3c044805504ba03f433484290a76128c29a851b084e029c17485f90bc617dc2fe855f02f2214c471836b020a0f441cc84db004201ec1cb80df056e0ad4030800d095a0f1409583be8047010c1ab81710046074c0788138804705c4011803102861fba018c14300661be412e8023006202440358069007200b2034c06b028601a2035c1430e1501a641785330fe20b041778069009e1b7a034c917009f194c42a4039905e14f427e85330fe214d428084b7081204cc0a184270656220430088a5088a01a414e8159018617d409e85c3103e020405b83cd05de245a011c02302861ae40448033055e02440a188590a7a13f437c86b712d20a7c45682ef046a02643e24033889600c40198143029100c60b881430c8900b601680310c3e225425d403182662602016c02d0062)) (q (ReplayFast.packedGroup 5 0xfe01f804580561baa01fc01b0cde1b5c02c8179007e0204385403f801a1c42019c02b007d00b615980fd06d200dc406802d125613ba00ac17903c2064446d8097034d00364508015010a01240068021086a0d5c022807d01c5005600a802b00da00cc2fa86650dc222343854033921a00ac345893b078222343734015810a006c3658661005603f432180570d9601fc38081790b76005437c86dd006e21fc019405781fa190c04a803700ae198204ac65d05aa1b6a045c08b0e2102463e880990f85021e3db87ad03ea1dda041c0270e2207843334079803a0a5a027c05b051e0ab4146804e80ef208c039c329066e1c02038c09100e5002e4d2800a8077024401d405d81220172037c9cf001501b6048890e80ab107c0054049883a002a020c0910d0100fe048867a807b02443424039812219fa016c0910c61009e0488686804310c4005401f8122193a00ac0910d05004604a85ee8007002c00f8003083e2372001c01f0002004401e802702461d8c3ab877b00060e3408587bb0742059c1f04003801602443b1877b0182004409187d7007a1ec401c801f00020be4179802d0fa61f2c140839300060054010403d823e0042013c09104f21ec4013805d0f75009e01c801f00020534013803d00de001c3b1403d81961d8a01cc0670ef5008600f8001029a087c01e401f822e004200ac2e300761f52008c091003e1f4c3c5801101be009c3b187570ef60304010806d00721f2c10880e5010600543dd847f05c6056c0b987d50342035201cc7630eae01b43c580210ef6030400f87d30022037c3d8814d00ce03243e5401f8f961e2c00880df0202007c01681250f621d8c3bd80c100ce03dc1ed87d8805b002c17987cb05ee1f5c04f839300921d4437187c50ec61d5c3bd888300aa01c412e8086803f002c1db812700820e82008c00b0f160bcc07e8001023204743b187570ef61ec43eb80c10042004420e8431086e00b404f875100f202ec0a3801f015a150c2eb85df0a4a17640bc832f034d00b608e80110fae04643d8809d001602443e9811d083a10c421a811112361dec0338763018200943c582f7016601a43e589b1050200b40b781bb0f7608f43d5402d80160be41798039025201da008c00b02321ec43bd80670ec603043ab806d004a04743eb878b002206844d2810f02e610d423f848108ca00fc3a8809f0fa61f2c140837701ce135c0a787d90f561eec14b81b90059027e00582f7110a02763e280490f95004600580670f1600843eb82f70fce1eac3e580e10296012406487c50fa6004444281630ea2007c3dd4099802600dc150402d80ee00b204ac0950132) (ReplayFast.packedGroup 4 0x34044805d043201940454017802a0b7c0068089010a005c01d87db049e1f3200bc00d0022045c08f801505be0224042801700f20194013808301b6093c3df40178022045c000800d01121ef400b8082803f0f7c032862680230034044838707e6008421a838b061e259c1fc801505be0f6c4cd80850036018422c806b011a004414d805b10ba01c4147804f022a01cc28681b70f46197a008c00d01120e1c1c5808507e6008421a899b0036018422c806b011a21841108015005a2254008880d09de206400f402d801a02241c3838b010a0fcc01084351336006c030845900d6218411080eb011a09cc1248011103600d200fc07700690056019801b005600b4006801f061e03c404486990092021407e88d30cb218f436e86c50c3a04040fd801500c614640b6816b00f60cd4199809a805b007c00686990c59007e00f802b0dc5007e022802b001a022407e86590c7a007c1e886e6803f05e40f089771042025c12d400d8056024c042803f00ae0034015808f01fa007c32186fb0cc205e404086f8803f007c197802d0086205c4ca803709da19942a7896c805b1c0c15980fd006e203427784f70c8e0164333401f803e009c197804300da00f200fc041007200b400f406d806e205a02cc7f1134e031202bc01b09fd013606d804d010d))) (q (q (ReplayFast.packedGroup 3 0x2641b68091037204743ad80dd000e1db43e382e300ce031a00ac02500521d82008c7b300961eb2007c00f000a0154305800b023a2372007c357001b001402a801b011201bc4cd8435086e0e2c1c381b112e208844d7870700d602340dc80a9006a0504023802f001a18441508161065618b2006c00503421da43ac877f0a861d4a003c7b30f5a0df43c34005802200340028117001d00160068011002a0224042811f022e001c42e80030042000400b827d0009001e0068011022e047c07d80150112000400f8003002e09f40108005804e010c00c8761000a001c0554027802a02140454021802e004408b8015010a) (ReplayFast.packedGroup 2 0x14c00e805f109602f40d781b1035a00540c58119023a02d40058435001208540118011009a0142000c3db000a0154000811711b90006000800500aa046446e4001800a068400680070f6a1f743c687690eb20de42428457050e000408e87df030a01d2003c00d000a015400d800f030e01a40d881b30026)) (q (ReplayFast.packedGroup 1 0x41c002400180560004002805500f2000c14983490252006c0c380310366046408b811d001a002c0348435086e09c44a686148007001402a83490006) (ReplayFast.packedGroup 0 0x850002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14412 : (runProg 6 (evenMask 217) (s14412,get4 s14412 0) p14412).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h68 h76 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u84 (R u76 (R u68 Z181 68) 76) 84)
  have u72 := (R u84 (R u76 (R u68 Z184 68) 76) 84)
  have u100 := (R u84 (R u76 (R u68 Z187 68) 76) 84)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u75 := (R u108 (R u76 (R u68 Z581 68) 76) 108)
  have u74 := (R u108 (R u76 (R u68 Z587 68) 76) 108)
  have u80 := (R u108 (R u76 (R u68 Z590 68) 76) 108)
  have u92 := (R u108 (R u76 (R u68 Z592 68) 76) 108)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s14412 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1653 u80 80) u92 92),(R u126 (R u121 Z2992 121) 126),(R Z5204 u117 117)⟩,⟨(R Z461 u12 12),(R u7 Z1990 7),Z3425,Z5633⟩,⟨Z917,(R (R Z2316 u46 46) u61 61),Z3735,(R (R (R Z5851 u56 56) u120 120) u127 127)⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z2584 u58 58),(R (R Z4359 u56 56) u120 120),(R (R Z7473 u80 80) u99 99)⟩⟩,⟨⟨(R u1 Z43 1),Z1712,(R u121 Z3058 121),(R Z5294 u117 117)⟩,⟨(R u93 Z641 93),Z2048,Z3471,(R (R (R (R Z5702 u56 56) u100 100) u117 117) u120 120)⟩,⟨(R u84 Z1009 84),(R u126 Z2391 126),Z3810,(R (R (R Z6194 u28 28) u75 75) u92 92)⟩,⟨Z1341,(R Z2662 u99 99),Z4555,(R (R Z7596 u28 28) u92 92)⟩⟩,⟨⟨Z269,Z1819,(R (R Z3232 u61 61) u64 64),(R Z5399 u117 117)⟩,⟨(R u7 Z710 7),(R u121 Z2117 121),Z3574,(R (R Z5750 u56 56) u120 120)⟩,⟨(R Z1124 u118 118),Z2438,Z3866,(R Z6646 u99 99)⟩,⟨(R (R u93 Z1497 93) u125 125),(R u62 (R u54 Z2777 54) 62),(R Z4671 u127 127),(R (R Z7740 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z336 7),(R u54 Z1934 54),Z3341,(R (R Z5491 u56 56) u120 120)⟩,⟨(R u1 Z817 1),Z2204,Z3661,(R (R Z5804 u56 56) u120 120)⟩,⟨(R u71 Z1169 71),(R u108 Z2486 108),(R (R Z4111 u56 56) u120 120),(R (R (R (R Z7250 u28 28) u75 75) u92 92) u99 99)⟩,⟨Z1560,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4949 u56 56) u120 120),(R Z7830 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1658 u80 80) u92 92),(R u57 Z3019 57),(R (R Z5244 u56 56) u120 120)⟩,⟨(R Z515 u12 12),(R u7 Z1996 7),Z3441,(R (R (R Z5647 u56 56) u117 117) u120 120)⟩,⟨(R Z940 u20 20),(R Z2321 u61 61),Z3756,(R (R Z5860 u56 56) u120 120)⟩,⟨(R u121 Z1276 121),(R Z2611 u118 118),(R Z4467 u127 127),(R (R (R Z7524 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1744,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z5307 u56 56) u117 117) u120 120)⟩,⟨Z653,Z2058,Z3505,(R (R Z5714 u56 56) u120 120)⟩,⟨Z1023,Z2402,Z3833,(R (R Z6362 u28 28) u92 92)⟩,⟨(R Z1364 u28 28),Z2666,(R Z4587 u127 127),(R (R Z7633 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1871,(R u126 Z3303 126),(R (R (R Z5412 u56 56) u117 117) u120 120)⟩,⟨(R u7 Z719 7),(R u121 Z2125 121),Z3614,(R Z5770 u117 117)⟩,⟨Z1129,(R Z2450 u127 127),Z3881,(R (R Z6961 u28 28) u92 92)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R u62 (R u54 Z2790 54) 62),(R (R Z4697 u56 56) u120 120),(R (R Z7747 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z343 7),Z1957,Z3376,(R Z5502 u127 127)⟩,⟨(R u65 Z847 65),(R Z2213 u44 44),Z3691,(R (R Z5814 u56 56) u120 120)⟩,⟨Z1182,(R u57 Z2509 57),Z4263,(R (R (R Z7256 u28 28) u75 75) u92 92)⟩,⟨(R u93 Z1581 93),(R u57 Z2946 57),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u93 Z1581 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u1 Z1672 1),(R u57 Z3029 57),Z5261⟩,⟨Z621,(R u71 Z2013 71),Z3451,(R (R (R Z5669 u56 56) u100 100) u120 120)⟩,⟨(R u84 Z952 84),(R Z2345 u125 125),Z3762,(R (R (R Z5867 u56 56) u120 120) u127 127)⟩,⟨Z1288,Z2620,(R (R (R Z4503 u56 56) u100 100) u120 120),(R (R Z7578 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1761 u66 66) u100 100),(R Z3119 u92 92),(R (R Z5349 u56 56) u120 120)⟩,⟨(R (R Z677 u30 30) u46 46),Z2083,Z3546,(R (R Z5729 u56 56) u120 120)⟩,⟨(R Z1072 u117 117),Z2408,Z3854,(R (R Z6538 u28 28) u92 92)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2680,(R Z4619 u127 127),(R (R Z7692 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z317 7),Z1899,Z3321,(R (R (R Z5451 u56 56) u100 100) u120 120)⟩,⟨(R u71 Z745 71),Z2145,Z3619,(R (R (R Z5783 u56 56) u117 117) u120 120)⟩,⟨(R u7 Z1139 7),Z2454,Z3886,(R (R Z6996 u28 28) u92 92)⟩,⟨(R u126 Z1541 126),Z2836,(R (R (R Z4712 u56 56) u117 117) u120 120),(R (R (R Z7753 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u1 Z398 1),(R Z1971 u118 118),Z3385,(R (R (R Z5595 u56 56) u100 100) u120 120)⟩,⟨Z864,(R u108 (R u76 Z2275 76) 108),Z3708,(R (R Z5829 u56 56) u120 120)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u121 Z2535 121),Z4279,(R (R (R Z7401 u28 28) u80 80) u92 92)⟩,⟨(R Z1604 u127 127),(R u121 Z2951 121),(R (R Z5026 u56 56) u120 120),(R Z1604 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u65 Z1695 65),(R u57 Z3033 57),(R (R Z5274 u56 56) u120 120)⟩,⟨Z632,(R Z2024 u99 99),Z3456,(R Z5693 u100 100)⟩,⟨(R u84 (R u68 Z1002 68) 84),(R u126 Z2384 126),Z3789,(R (R (R Z5872 u56 56) u120 120) u127 127)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z2635,Z4527,(R (R Z7591 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1770,(R u126 Z3205 126),(R (R Z5370 u56 56) u120 120)⟩,⟨(R Z703 u74 74),(R u57 Z2095 57),Z3566,(R Z5742 u127 127)⟩,⟨Z1082,Z2415,Z3861,(R (R Z6558 u28 28) u92 92)⟩,⟨(R u93 Z1487 93),(R u84 Z2707 84),Z4651,(R (R (R Z7734 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1922 u117 117),Z3327,(R (R Z5478 u56 56) u120 120)⟩,⟨Z774,(R (R (R Z2162 u44 44) u46 46) u58 58),Z3645,(R (R Z5793 u56 56) u120 120)⟩,⟨(R u7 Z1149 7),(R (R Z2478 u46 46) u64 64),Z4087,(R (R (R Z7136 u28 28) u74 74) u92 92)⟩,⟨(R u126 Z1546 126),(R Z2850 u56 56),Z4928,(R (R Z7762 u28 28) u92 92)⟩⟩,⟨⟨Z447,Z1977,Z3413,(R (R Z5614 u56 56) u120 120)⟩,⟨(R u84 Z901 84),(R u108 (R u76 Z2287 76) 108),Z3716,(R (R Z5840 u56 56) u120 120)⟩,⟨(R u57 Z1239 57),(R u121 Z2548 121),(R (R Z4303 u56 56) u120 120),(R (R (R (R Z7446 u28 28) u80 80) u92 92) u99 99)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2961 121),(R (R (R Z5051 u56 56) u117 117) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z1654 u92 92),(R u126 (R u121 Z2996 121) 126),(R (R Z5205 u56 56) u120 120)⟩,⟨(R Z462 u12 12),(R u7 Z1992 7),Z3427,(R (R Z5635 u56 56) u120 120)⟩,⟨Z928,(R (R Z2318 u46 46) u61 61),Z3737,(R (R Z5854 u56 56) u120 120)⟩,⟨(R u121 Z1270 121),Z2602,Z4431,(R (R Z7491 u28 28) u92 92)⟩⟩,⟨⟨(R u1 Z44 1),Z1723,(R u121 Z3059 121),(R (R Z5295 u56 56) u120 120)⟩,⟨(R u93 Z644 93),Z2052,Z3472,(R (R (R Z5705 u56 56) u100 100) u120 120)⟩,⟨(R u84 (R u68 Z1012 68) 84),(R u126 Z2393 126),Z3823,(R Z6226 u75 75)⟩,⟨Z1355,(R Z2663 u99 99),Z4559,(R Z7615 u99 99)⟩⟩,⟨⟨Z270,Z1821,(R (R Z3233 u61 61) u64 64),(R (R Z5400 u56 56) u120 120)⟩,⟨(R u7 Z713 7),(R u121 Z2119 121),Z3575,(R (R (R Z5751 u56 56) u120 120) u127 127)⟩,⟨(R Z1126 u118 118),Z2440,Z3868,Z6682⟩,⟨(R (R u93 Z1498 93) u125 125),(R u62 (R u54 Z2780 54) 62),(R (R Z4681 u56 56) u120 120),(R (R (R Z7741 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u7 Z337 7),Z1937,Z3372,(R Z5495 u117 117)⟩,⟨(R u1 Z821 1),Z2207,Z3663,(R (R Z5808 u56 56) u120 120)⟩,⟨(R u71 Z1172 71),(R u108 Z2491 108),(R Z4119 u127 127),(R (R (R Z7252 u28 28) u75 75) u92 92)⟩,⟨Z1571,(R (R Z2876 u120 120) u127 127),(R (R Z4963 u56 56) u120 120),(R Z7831 u99 99)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1659,(R u57 Z3020 57),(R Z5247 u100 100)⟩,⟨(R Z518 u12 12),(R u7 Z1997 7),Z3443,(R (R Z5650 u56 56) u120 120)⟩,⟨(R Z942 u20 20),Z2336,Z3758,(R (R (R Z5861 u56 56) u120 120) u127 127)⟩,⟨(R u121 Z1277 121),(R Z2612 u118 118),(R Z4483 u100 100),(R (R Z7526 u28 28) u92 92)⟩⟩,⟨⟨Z194,Z1746,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5310 u56 56) u120 120)⟩,⟨Z654,(R (R (R Z2079 u72 72) u100 100) u120 120),Z3506,(R Z5721 u117 117)⟩,⟨(R Z1044 u29 29),Z2404,Z3835,(R (R Z6410 u28 28) u92 92)⟩,⟨(R Z1365 u28 28),Z2668,Z4591,(R (R Z7647 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1893,(R u126 Z3306 126),(R (R Z5415 u56 56) u120 120)⟩,⟨(R u7 Z722 7),(R u121 Z2126 121),Z3615,(R (R Z5771 u56 56) u120 120)⟩,⟨(R u7 Z1132 7),(R Z2451 u127 127),Z3882,(R (R Z6972 u28 28) u92 92)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R u62 (R u54 Z2792 54) 62),(R (R Z4699 u56 56) u120 120),(R (R (R Z7749 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u7 Z344 7),Z1959,Z3380,(R (R (R Z5503 u56 56) u117 117) u120 120)⟩,⟨(R u65 Z849 65),(R (R Z2241 u75 75) u99 99),Z3696,(R (R (R Z5815 u56 56) u120 120) u127 127)⟩,⟨Z1184,(R u57 Z2518 57),(R Z4267 u100 100),(R (R Z7322 u28 28) u92 92)⟩,⟨(R u93 Z1582 93),(R u57 Z2947 57),(R Z5008 u117 117),(R u93 Z1582 93)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u1 Z1674 1),(R u57 Z3030 57),(R Z5264 u117 117)⟩,⟨(R Z625 u29 29),(R u71 Z2018 71),Z3452,(R (R (R Z5677 u56 56) u100 100) u120 120)⟩,⟨Z958,(R Z2346 u125 125),Z3763,(R Z5868 u127 127)⟩,⟨Z1296,Z2623,(R (R (R Z4504 u56 56) u100 100) u120 120),(R (R Z7588 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1762 u66 66) u100 100),(R u126 Z3200 126),(R (R (R Z5360 u56 56) u100 100) u120 120)⟩,⟨(R (R Z678 u30 30) u46 46),(R u57 Z2086 57),Z3547,(R Z5734 u117 117)⟩,⟨Z1076,Z2409,Z3858,(R (R (R Z6542 u28 28) u92 92) u99 99)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2694,Z4623,(R (R Z7695 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z324 71),Z1902,Z3323,Z5458⟩,⟨(R u71 Z746 71),(R (R (R Z2157 u44 44) u46 46) u58 58),Z3620,(R Z5784 u117 117)⟩,⟨(R u7 Z1143 7),Z2463,(R Z4075 u100 100),(R (R Z7000 u28 28) u92 92)⟩,⟨(R u126 Z1542 126),Z2838,(R (R Z4723 u56 56) u120 120),(R (R Z7754 u28 28) u92 92)⟩⟩,⟨⟨(R u65 Z431 65),(R Z1974 u118 118),Z3386,(R Z5604 u117 117)⟩,⟨(R u84 Z894 84),(R u108 (R u76 Z2278 76) 108),Z3710,(R (R (R Z5832 u56 56) u117 117) u120 120)⟩,⟨(R (R Z1207 u20 20) u56 56),(R u121 Z2541 121),Z4289,(R (R (R Z7413 u28 28) u80 80) u92 92)⟩,⟨Z1606,(R u121 Z2955 121),(R (R Z5033 u56 56) u120 120),Z1606⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R u65 Z1703 65),(R u57 Z3034 57),Z5275⟩,⟨(R u93 Z635 93),Z2030,Z3458,(R (R (R Z5695 u56 56) u100 100) u120 120)⟩,⟨(R u84 Z1003 84),(R u126 Z2386 126),Z3803,(R (R Z6062 u28 28) u92 92)⟩,⟨(R Z1336 u92 92),Z2637,Z4529,(R (R Z7592 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1773,(R u126 Z3206 126),(R (R Z5379 u56 56) u120 120)⟩,⟨(R (R Z704 u74 74) u80 80),Z2105,Z3569,(R (R Z5744 u56 56) u120 120)⟩,⟨Z1088,Z2417,Z3862,(R (R Z6562 u28 28) u92 92)⟩,⟨(R u93 Z1490 93),(R (R Z2713 u100 100) u120 120),(R (R Z4661 u56 56) u120 120),(R (R Z7736 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1923 u117 117),Z3328,(R (R Z5485 u56 56) u120 120)⟩,⟨(R Z780 u12 12),(R u108 Z2164 108),Z3647,Z5796⟩,⟨(R u71 Z1163 71),(R (R (R Z2480 u44 44) u46 46) u64 64),Z4095,(R (R (R Z7205 u28 28) u75 75) u92 92)⟩,⟨Z1553,(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4933 u117 117),(R (R Z7766 u28 28) u92 92)⟩⟩,⟨⟨Z450,(R u7 Z1984 7),Z3415,(R (R Z5622 u56 56) u120 120)⟩,⟨(R u84 Z903 84),(R u108 (R Z2289 u100 100) 108),Z3719,(R (R Z5844 u56 56) u120 120)⟩,⟨(R u57 Z1244 57),Z2560,(R (R Z4304 u56 56) u120 120),(R (R (R Z7448 u28 28) u80 80) u92 92)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2962 121),(R (R Z5054 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1655 u80 80) u92 92),(R u126 (R u121 Z2997 121) 126),(R (R Z5219 u56 56) u120 120)⟩,⟨Z512,(R u7 Z1993 7),Z3428,(R (R Z5640 u56 56) u120 120)⟩,⟨Z935,(R (R Z2319 u46 46) u61 61),Z3739,(R (R (R Z5857 u56 56) u117 117) u120 120)⟩,⟨(R u121 Z1271 121),(R Z2607 u118 118),Z4439,(R (R Z7502 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1726,(R u121 Z3060 121),(R (R Z5300 u56 56) u120 120)⟩,⟨Z647,(R Z2053 u56 56),Z3501,(R (R (R (R Z5706 u56 56) u100 100) u120 120) u127 127)⟩,⟨(R u84 (R u68 Z1015 68) 84),(R u126 Z2394 126),Z3824,(R (R (R Z6310 u28 28) u80 80) u92 92)⟩,⟨Z1358,(R Z2664 u99 99),(R (R Z4577 u56 56) u120 120),Z7630⟩⟩,⟨⟨Z293,Z1824,(R (R Z3234 u61 61) u64 64),(R (R Z5405 u56 56) u120 120)⟩,⟨(R u7 Z714 7),(R u121 Z2121 121),Z3579,(R (R Z5758 u56 56) u120 120)⟩,⟨(R Z1127 u118 118),(R Z2448 u127 127),Z3875,Z6710⟩,⟨(R (R u93 Z1499 93) u125 125),(R u62 (R u54 Z2781 54) 62),(R (R Z4683 u56 56) u120 120),(R (R Z7743 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z338 7),Z1951,Z3373,(R (R Z5496 u56 56) u120 120)⟩,⟨(R u65 Z843 65),Z2209,Z3670,(R Z5810 u127 127)⟩,⟨(R u71 Z1174 71),(R u108 Z2497 108),(R (R Z4243 u56 56) u120 120),(R (R (R Z7254 u28 28) u75 75) u92 92)⟩,⟨Z1572,(R u57 Z2940 57),(R Z4987 u117 117),Z7852⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u1 Z1663 1),(R u57 Z3021 57),(R (R Z5254 u100 100) u117 117)⟩,⟨Z599,(R u71 Z2007 71),Z3445,(R (R Z5659 u100 100) u117 117)⟩,⟨(R u84 Z945 84),(R Z2342 u125 125),Z3759,(R (R (R Z5863 u56 56) u117 117) u120 120)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z2613,(R Z4487 u100 100),(R (R Z7530 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1755,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R Z5311 u56 56) u120 120) u127 127)⟩,⟨Z663,(R (R (R Z2081 u72 72) u100 100) u120 120),Z3521,(R (R Z5722 u56 56) u120 120)⟩,⟨(R u93 Z1051 93),Z2406,Z3837,(R (R Z6494 u28 28) u92 92)⟩,⟨(R (R Z1388 u75 75) u92 92),Z2669,Z4595,(R (R Z7689 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z305 7),Z1894,(R (R Z3315 u120 120) u127 127),(R (R (R Z5416 u56 56) u120 120) u127 127)⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),Z3616,(R (R Z5776 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R Z2452 u127 127),Z3883,(R (R Z6982 u28 28) u92 92)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R u54 Z2795 54) u56 56),(R (R (R Z4709 u56 56) u117 117) u120 120),(R (R (R Z7751 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u1 Z389 1),Z1963,Z3382,(R (R Z5506 u56 56) u120 120)⟩,⟨(R u65 Z856 65),(R u108 Z2271 108),Z3703,(R (R Z5820 u56 56) u120 120)⟩,⟨Z1196,(R u57 Z2524 57),Z4271,(R (R Z7354 u28 28) u92 92)⟩,⟨(R u93 Z1590 93),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5009 u56 56) u120 120),(R u93 Z1590 93)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u65 Z1692 65),(R u57 Z3031 57),(R (R Z5265 u56 56) u120 120)⟩,⟨(R u93 Z628 93),(R u71 Z2019 71),Z3454,(R (R (R Z5684 u56 56) u100 100) u120 120)⟩,⟨(R Z969 u67 67),(R u126 Z2380 126),Z3764,(R (R (R Z5869 u56 56) u117 117) u120 120)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z2632,(R (R Z4511 u100 100) u127 127),(R (R Z7589 u28 28) u92 92)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z1764 u66 66) u100 100),(R u126 Z3202 126),Z5367⟩,⟨(R (R Z701 u74 74) u80 80),(R u57 Z2089 57),Z3563,(R (R Z5735 u56 56) u120 120)⟩,⟨Z1077,Z2411,Z3859,(R (R Z6546 u28 28) u92 92)⟩,⟨(R (R Z1392 u75 75) u92 92),(R u84 Z2696 84),(R (R Z4639 u56 56) u120 120),(R (R Z7696 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z325 71),(R Z1920 u117 117),Z3325,(R (R Z5461 u56 56) u120 120)⟩,⟨(R u71 Z751 71),(R (R (R Z2159 u44 44) u46 46) u58 58),Z3642,(R (R Z5786 u56 56) u120 120)⟩,⟨(R u7 Z1146 7),(R (R (R Z2475 u44 44) u46 46) u64 64),Z4079,(R (R (R Z7097 u28 28) u74 74) u92 92)⟩,⟨(R u126 Z1544 126),Z2839,(R (R (R Z4727 u56 56) u120 120) u127 127),(R (R Z7760 u28 28) u92 92)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z1975 u118 118),Z3388,(R (R Z5605 u56 56) u120 120)⟩,⟨Z897,(R u108 (R u76 Z2281 76) 108),Z3713,(R (R Z5835 u56 56) u120 120)⟩,⟨(R u84 Z1219 84),(R u121 Z2542 121),Z4291,(R (R Z7437 u80 80) u99 99)⟩,⟨Z1614,(R u121 Z2956 121),(R (R Z5044 u56 56) u120 120),Z1614⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u65 Z1704 65),(R u121 Z3046 121),(R (R Z5282 u56 56) u120 120)⟩,⟨(R u93 Z637 93),Z2035,Z3469,(R Z5696 u100 100)⟩,⟨(R u84 (R u68 Z1006 68) 84),(R u126 Z2388 126),Z3805,(R (R (R Z6130 u28 28) u74 74) u92 92)⟩,⟨(R (R Z1337 u74 74) u92 92),(R Z2660 u99 99),Z4531,(R (R Z7594 u28 28) u92 92)⟩⟩,⟨⟨Z247,Z1787,(R u126 Z3209 126),(R (R Z5387 u56 56) u120 120)⟩,⟨Z705,(R u121 Z2112 121),Z3570,(R (R (R Z5747 u56 56) u117 117) u120 120)⟩,⟨(R u54 Z1089 54),Z2418,Z3863,(R (R Z6566 u28 28) u92 92)⟩,⟨(R (R u93 Z1495 93) u125 125),(R u54 Z2725 54),(R (R Z4663 u56 56) u120 120),(R (R Z7738 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z332 71),Z1924,Z3337,Z5488⟩,⟨Z811,(R Z2187 u74 74),Z3649,(R (R Z5799 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),(R u108 Z2481 108),Z4099,(R (R (R Z7217 u28 28) u75 75) u92 92)⟩,⟨Z1558,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4934 u56 56) u120 120),(R (R Z7767 u28 28) u92 92)⟩⟩,⟨⟨Z457,(R u7 Z1986 7),Z3422,(R (R Z5629 u56 56) u120 120)⟩,⟨(R u84 Z905 84),Z2295,Z3722,(R (R (R Z5847 u56 56) u117 117) u120 120)⟩,⟨(R u57 Z1245 57),Z2576,(R Z4311 u127 127),(R (R (R Z7451 u28 28) u80 80) u92 92)⟩,⟨Z1634,(R u121 Z2963 121),(R (R (R Z5055 u56 56) u120 120) u127 127),Z1634⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1657 u80 80) u92 92),(R u126 (R u121 Z2998 121) 126),(R Z5243 u117 117)⟩,⟨(R Z514 u12 12),(R u7 Z1995 7),Z3430,(R (R Z5644 u56 56) u120 120)⟩,⟨(R Z938 u20 20),(R (R Z2320 u46 46) u61 61),Z3741,(R (R Z5859 u117 117) u127 127)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z2608 u118 118),(R (R Z4459 u56 56) u120 120),(R (R Z7512 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1743,Z3071,(R (R Z5304 u56 56) u120 120)⟩,⟨Z652,(R Z2054 u56 56),Z3503,Z5711⟩,⟨(R (R u84 Z1018 84) u92 92),Z2401,Z3830,(R Z6342 u80 80)⟩,⟨(R Z1363 u28 28),(R Z2665 u99 99),(R (R Z4579 u56 56) u120 120),Z7631⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1830,(R u126 Z3302 126),(R (R Z5409 u56 56) u120 120)⟩,⟨(R u7 Z716 7),(R u121 Z2123 121),Z3613,(R (R Z5765 u56 56) u120 120)⟩,⟨(R Z1128 u118 118),Z2449,Z3880,(R (R Z6949 u28 28) u92 92)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R u62 (R u54 Z2789 54) 62),(R (R Z4684 u56 56) u120 120),(R (R Z7745 u28 28) u92 92)⟩⟩,⟨⟨(R u7 Z342 7),Z1954,Z3375,(R (R Z5500 u56 56) u120 120)⟩,⟨(R u65 Z845 65),(R Z2210 u44 44),Z3689,(R (R (R Z5811 u56 56) u117 117) u120 120)⟩,⟨(R u71 Z1175 71),Z2507,(R (R Z4244 u56 56) u120 120),(R (R (R Z7255 u28 28) u75 75) u92 92)⟩,⟨(R u93 Z1580 93),(R u57 Z2941 57),(R (R Z4988 u56 56) u120 120),(R u93 Z1580 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u1 Z1666 1),(R u57 Z3022 57),(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨(R Z620 u29 29),(R u71 Z2012 71),Z3446,(R (R (R Z5660 u56 56) u100 100) u120 120)⟩,⟨(R u84 Z948 84),(R Z2344 u125 125),Z3760,(R (R Z5866 u56 56) u120 120)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z2619,(R (R (R Z4501 u56 56) u100 100) u120 120),(R (R Z7568 u28 28) u92 92)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z1760 u66 66) u100 100),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5324 u56 56) u120 120)⟩,⟨(R (R Z676 u30 30) u46 46),(R (R (R Z2082 u72 72) u100 100) u120 120),Z3545,Z5726⟩,⟨(R u93 Z1054 93),Z2407,Z3840,Z6526⟩,⟨(R Z1389 u92 92),Z2674,(R (R Z4611 u56 56) u120 120),(R (R (R Z7690 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u7 Z312 7),Z1898,Z3319,Z5436⟩,⟨(R u7 Z725 7),Z2136,Z3618,(R (R Z5780 u56 56) u120 120)⟩,⟨(R u7 Z1137 7),(R Z2453 u127 127),Z3885,(R (R Z6995 u28 28) u92 92)⟩,⟨(R u126 Z1539 126),Z2825,(R (R (R Z4711 u56 56) u117 117) u120 120),(R (R (R Z7752 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u1 Z392 1),Z1968,Z3384,(R (R (R Z5507 u56 56) u120 120) u127 127)⟩,⟨Z859,(R u108 (R u76 Z2272 76) 108),Z3707,(R (R Z5825 u56 56) u120 120)⟩,⟨(R Z1203 u20 20),(R u57 Z2525 57),Z4275,(R (R Z7357 u28 28) u92 92)⟩,⟨(R u93 Z1591 93),(R u121 Z2949 121),(R (R Z5018 u56 56) u120 120),(R u93 Z1591 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u65 Z1694 65),(R u57 Z3032 57),(R Z5273 u117 117)⟩,⟨(R u93 Z631 93),(R u71 Z2023 71),Z3455,(R (R (R Z5690 u56 56) u100 100) u120 120)⟩,⟨(R u84 (R u68 Z999 68) 84),(R u126 Z2382 126),Z3776,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z2634,Z4519,(R (R (R Z7590 u28 28) u92 92) u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1767,(R u126 Z3203 126),(R Z5369 u117 117)⟩,⟨(R Z702 u80 80),(R u57 Z2091 57),Z3564,(R (R Z5740 u56 56) u120 120)⟩,⟨Z1079,Z2413,Z3860,(R (R Z6550 u28 28) u92 92)⟩,⟨(R u93 Z1485 93),(R u84 Z2701 84),(R Z4647 u127 127),(R (R Z7733 u28 28) u92 92)⟩⟩,⟨⟨(R u71 Z326 71),(R Z1921 u117 117),Z3326,(R (R Z5470 u56 56) u120 120)⟩,⟨Z773,(R (R Z2161 u46 46) u58 58),Z3644,(R (R (R Z5787 u56 56) u120 120) u127 127)⟩,⟨(R u7 Z1148 7),(R (R (R Z2477 u44 44) u46 46) u64 64),Z4083,(R (R (R Z7132 u28 28) u74 74) u92 92)⟩,⟨(R u126 Z1545 126),Z2840,Z4921,(R (R Z7761 u28 28) u92 92)⟩⟩,⟨⟨Z446,(R Z1976 u118 118),Z3390,(R Z5613 u117 117)⟩,⟨Z899,(R u108 (R u76 Z2284 76) 108),Z3715,(R (R (R Z5836 u56 56) u120 120) u127 127)⟩,⟨Z1235,(R u121 Z2547 121),(R (R Z4301 u56 56) u120 120),(R (R (R Z7445 u28 28) u80 80) u92 92)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2957 121),(R (R Z5048 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1706 u99 99),(R u121 Z3048 121),(R (R Z5289 u56 56) u120 120)⟩,⟨Z638,Z2041,Z3470,(R (R (R Z5699 u56 56) u100 100) u120 120)⟩,⟨(R u84 (R u68 Z1008 68) 84),(R u126 Z2390 126),Z3806,(R Z6162 u74 74)⟩,⟨(R (R Z1340 u74 74) u92 92),Z2661,(R (R Z4543 u56 56) u120 120),(R (R Z7595 u28 28) u92 92)⟩⟩,⟨⟨Z268,Z1791,(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z5394 u56 56) u120 120)⟩,⟨(R u7 Z707 7),(R u121 Z2115 121),Z3572,(R (R Z5749 u117 117) u127 127)⟩,⟨Z1105,Z2429,Z3864,Z6622⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z2745 u61 61),Z4667,(R (R Z7739 u28 28) u92 92)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z1928,Z3339,Z5489⟩,⟨(R u1 Z814 1),Z2189,Z3651,(R Z5803 u117 117)⟩,⟨(R u71 Z1167 71),(R u108 Z2485 108),(R (R Z4109 u56 56) u120 120),(R (R (R Z7249 u28 28) u75 75) u92 92)⟩,⟨Z1559,(R (R Z2874 u117 117) u120 120),(R Z4936 u127 127),(R (R Z7768 u28 28) u92 92)⟩⟩,⟨⟨Z459,(R u7 Z1987 7),Z3424,Z5632⟩,⟨Z908,Z2310,Z3733,(R (R Z5850 u56 56) u120 120)⟩,⟨(R u57 Z1250 57),(R u54 Z2579 54),Z4343,(R (R (R Z7452 u28 28) u80 80) u92 92)⟩,⟨Z1641,(R (R u121 Z2964 121) u125 125),Z5197,Z1641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14412 ok14412)
