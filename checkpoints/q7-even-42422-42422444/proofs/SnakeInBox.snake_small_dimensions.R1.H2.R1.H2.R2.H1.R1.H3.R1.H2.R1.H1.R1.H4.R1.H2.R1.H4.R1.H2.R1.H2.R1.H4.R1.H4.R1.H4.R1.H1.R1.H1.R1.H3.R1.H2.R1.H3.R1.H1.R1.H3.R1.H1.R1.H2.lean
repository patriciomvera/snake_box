import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s32902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 909828290939273254) (lf 57349)) (node (lf 15235080355) (lf 1026937269984591883) (lf 15235080355) (lf 15235080355)) (node (lf 105015911309487) (lf 7896161325630509187124) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825364451415) (lf 8191264170624869285896) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 10268778629) (lf 3211615) (lf 114361558171728) (lf 10268778629)) (node (lf 12550758563) (lf 8412553050711841521688) (lf 12550758563) (lf 12550758563)) (node (lf 56630687899719) (lf 8265006138411358617658) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616135) (lf 1071933684510949388) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812127763) (lf 1008889888475185176) (lf 1812127763) (lf 1812127763)) (node (lf 12953460909) (lf 116560715481146) (lf 12953460909) (lf 12953460909)) (node (lf 120960239353996) (lf 9371981927318366765128) (lf 120960239353996) (lf 120960239353996)) (node (lf 2023669) (lf 8191210135125922136086) (lf 2023669) (lf 2023669))) (node (node (lf 101715631349911) (lf 981883683873701940) (lf 101715631349911) (lf 101715631349911)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 186922681647172) (lf 1103496270666399806) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203706269886) (lf 130852219371546) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1597573) (lf 3359031) (lf 828759099868315690) (lf 1597573)) (node (lf 15369347237) (lf 1144034161180262490) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421873) (lf 8486529193584326639668) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708973774) (lf 6272586616372495335436) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 9887652990688889487364) (lf 3424615) (lf 122058542137406) (lf 9887652990688889487364)) (node (lf 103915460059301) (lf 8265123213309972791320) (lf 103915460059301) (lf 103915460059301)) (node (lf 8486430125394151096454) (lf 8265123232001670463546) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720846502) (lf 7453277320681902964756) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 46732801122309) (lf 12482723851) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550856883) (lf 139650862661696) (lf 12550856883) (lf 12550856883)) (node (lf 14966989007) (lf 9371981933915436531796) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 10067181590) (lf 8523817079) (lf 8523817079))) (node (node (lf 10404368998033136959498) (lf 963870384875814966) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9150449853405433594008) (lf 9150449846254446313516) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12618104419007622332438) (lf 675614717875765256) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211529) (lf 909828290536620064) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 12349472816) (lf 1409392645)) (node (lf 12282355879) (lf 98966247473176) (lf 12282355879) (lf 12282355879)) (node (lf 5570617411) (lf 8043645207327418089526) (lf 5570617411) (lf 5570617411)) (node (lf 123709958095056) (lf 7453232280287582666764) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1433739) (lf 3424633) (lf 999907975907491910) (lf 1433739)) (node (lf 7449485359) (lf 117659287601196) (lf 7449485359) (lf 7449485359)) (node (lf 12101532526851584983048) (lf 8043735284817523802176) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15973564586) (lf 6125012669280108625942) (lf 15973564586) (lf 15973564586))) (node (node (lf 1237015) (lf 14630469643) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 119861129461846) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027448521) (lf 9372063002007264231514) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 7674593216869081333786) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858207) (lf 981886982408585274) (lf 6375858207) (lf 6375858207)) (node (lf 846779546229620890) (lf 8412724198492798189612) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 50033349713947) (lf 8191075019440519381000) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178773) (lf 111061412429856) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3211601) (lf 909831590682116158) (lf 1105927)) (node (lf 96768164659336) (lf 7895981166252251250712) (lf 96768164659336) (lf 96768164659336)) (node (lf 14295802051) (lf 8265123229802647207990) (lf 14295802051) (lf 14295802051)) (node (lf 1859747) (lf 7453340366678639755276) (lf 1859747) (lf 1859747))) (node (node (lf 5436219409) (lf 123154362793995) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 126455917625396) (lf 16040583343) (lf 16040583343)) (node (lf 1695947) (lf 9371972915721065496640) (lf 1695947) (lf 1695947)) (node (lf 17114718383) (lf 7010510428015306260502) (lf 17114718383) (lf 17114718383))) (node (node (lf 7896026202252887867526) (lf 900814488306286599) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091751) (lf 136354743648356) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 1103490770423824406) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 8191210137324945391642) (lf 2007229) (lf 2007229))) (node (node (lf 123156108083344) (lf 1008911878707740736) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823350956079) (lf 8412553066105004310580) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305051) (lf 936849886690279432) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7453340379872779288612) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 548869) (lf 3457325) (lf 7453340380972290916390) (lf 548869)) (node (lf 1351717) (lf 1144030862041055243) (lf 1351717) (lf 1351717)) (node (lf 864796144299327662) (lf 9371900851529957670964) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 105784551419033653416149022) (lf 8191291192222633558024) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 13490135177) (lf 3342687) (lf 122058139566174) (lf 13490135177)) (node (lf 26941055131661) (lf 8265006119719660945432) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687948871) (lf 9371810782835944980538) (lf 56630687948871) (lf 56630687948871)) (node (lf 56631493189671) (lf 7453178241490100633620) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10403094675) (lf 1116976279532273688) (lf 10403094675) (lf 10403094675)) (node (lf 1450129) (lf 125356808634426) (lf 1450129) (lf 1450129)) (node (lf 5436465227) (lf 8412679184486756958292) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 882787997316579350) (lf 2023651) (lf 2023651))) (node (node (lf 101715094446217) (lf 1008905279020367883) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526455) (lf 8264961094718503436332) (lf 12953526455) (lf 12953526455)) (node (lf 121510330671253) (lf 16443375696) (lf 121510330671253) (lf 121510330671253)) (node (lf 3219847) (lf 90170691190816) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204363) (lf 3359035) (lf 12349423658) (lf 1204363)) (node (lf 125905692565637) (lf 1117015860944044039) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115691323553) (lf 7379535399074901999670) (lf 106115691323553) (lf 106115691323553)) (node (lf 1144036915530088654) (lf 84671790792716) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11610988677) (lf 3285391) (lf 7674755369545411149892) (lf 11610988677)) (node (lf 97318390243469) (lf 9150593950447406153752) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646665) (lf 9371954898024021098554) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 12349243412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117108257235091) (lf 12886040640) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824083) (lf 123158724870216) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 8412724221582542372950) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 6125039693076896153626) (lf 8523800679) (lf 8523800679))) (node (node (lf 119857170497674) (lf 1026920779927552054) (lf 119857170497674) (lf 119857170497674)) (node (lf 1414164371814629418) (lf 8486403088396713525292) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135804653068487) (lf 7305604282303086018568) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326217) (lf 104464342564896) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 107763951239216) (lf 4630814725)) (node (lf 11879637157) (lf 109961363914776) (lf 11879637157) (lf 11879637157)) (node (lf 13624713411) (lf 9150449851752004452406) (lf 13624713411) (lf 13624713411)) (node (lf 123709823778976) (lf 828755799320117260) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 1695919) (lf 3539321) (lf 13556842570) (lf 1695919)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 114912455614601) (lf 9371900858127027437632) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 7453178242589612261398) (lf 1957999) (lf 1957999))) (node (node (lf 47832447000599) (lf 15301640199) (lf 47832447000599) (lf 47832447000599)) (node (lf 9002857885867424645268) (lf 136353804124246) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027399313) (lf 9372063005305799114848) (lf 14027399313) (lf 14027399313)) (node (lf 9372063017957162926262) (lf 828755800259641370) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 35736342700049) (lf 1008908577555300363) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685107373) (lf 9372062976718496792620) (lf 12685107373) (lf 12685107373)) (node (lf 1558295504352788506) (lf 738665112659066888) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3162391) (lf 114359947362336) (lf 3162391) (lf 3162391)))) (node (node (node (lf 581639) (lf 3473749) (lf 13154844740) (lf 581639)) (node (lf 1400875) (lf 9371720692151699734552) (lf 1400875) (lf 1400875)) (node (lf 15369576645) (lf 8486511180285328752694) (lf 15369576645) (lf 15369576645)) (node (lf 6778806309) (lf 7453367388276404027404) (lf 6778806309) (lf 6778806309))) (node (node (lf 14026940557) (lf 10201653272) (lf 14026940557) (lf 14026940557)) (node (lf 11215908654132681342992) (lf 105565330604086) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698537163) (lf 9150539933640156676168) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 7453250300183650320406) (lf 17114718415) (lf 17114718415))) (node (node (lf 18143619768341) (lf 1116987274916986924) (lf 18143619768341) (lf 18143619768341)) (node (lf 135802102669479) (lf 139654620758136) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107586579) (lf 16443015204) (lf 6107586579) (lf 6107586579)) (node (lf 69826438225983) (lf 7453376403172240179226) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2617548835) (lf 1144019867797536832) (lf 2617548835) (lf 2617548835)) (node (lf 69823216672815) (lf 8043645206227906461748) (lf 69823216672815) (lf 69823216672815)) (node (lf 1843421) (lf 7453340364479616499720) (lf 1843421) (lf 1843421)) (node (lf 3244321) (lf 108862657576996) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 107763280150566) (lf 286739)) (node (lf 10773132750418740527108) (lf 1117010364392734806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1144019321196298414) (lf 9371909858729212428340) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202833862875) (lf 999873891047030792) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 221195) (lf 3473761) (lf 7453376422963449479230) (lf 221195)) (node (lf 3020251149) (lf 8412616101106624823320) (lf 3020251149) (lf 3020251149)) (node (lf 98531217821735768159698950) (lf 9371846811632964010042) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 87970862596116) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12013723795) (lf 12080701492) (lf 12013723795) (lf 12013723795)) (node (lf 3959857203) (lf 109964048269376) (lf 3959857203) (lf 3959857203)) (node (lf 5302214727) (lf 8412697198885266473044) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 891795196571336726) (lf 1859763) (lf 1859763))) (node (node (lf 828750302635278484) (lf 1144013270459334708) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622839) (lf 7896044227642150830124) (lf 16711622839) (lf 16711622839)) (node (lf 9003002017000365523092) (lf 76974940848136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 91270202834976) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3522875) (lf 7453367404769078444074) (lf 1597587)) (node (lf 56628540137507) (lf 1035953267681312868) (lf 56628540137507) (lf 56628540137507)) (node (lf 869299194305118384) (lf 8264979114614571089974) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 193520556818464) (lf 87970325725196) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 385041) (lf 3359091) (lf 122058944790596) (lf 385041)) (node (lf 792728653582860428) (lf 9371972893730832941080) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 57729796874311) (lf 9150620990736868098106) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500738633) (lf 108861583835156) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 117110136316053) (lf 14227767303) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347856932) (lf 139651399532616) (lf 169328347856932) (lf 169328347856932)) (node (lf 8781650092566125297862) (lf 9371981935014948159574) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 7453205266386399789082) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846487) (lf 1144014370239397942) (lf 2214846487) (lf 2214846487)) (node (lf 105016045559979) (lf 8265096202707324796972) (lf 105016045559979) (lf 105016045559979)) (node (lf 1108007568553951430) (lf 693629116385280008) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260685) (lf 107762877497376) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13221568645) (lf 3293511) (lf 111062486171696) (lf 13221568645)) (node (lf 11879637129) (lf 123155503644696) (lf 11879637129) (lf 11879637129)) (node (lf 14161600707) (lf 8412670160794827784246) (lf 14161600707) (lf 14161600707)) (node (lf 15504023779) (lf 765688909446594572) (lf 15504023779) (lf 15504023779))) (node (node (lf 2214731789) (lf 3359103) (lf 15972810856) (lf 2214731789)) (node (lf 11879702695) (lf 102266661453876) (lf 11879702695) (lf 11879702695)) (node (lf 936859236700815496) (lf 9371909865326282195008) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648386740299874350) (lf 828750302432985110) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 84023517546408279848181766) (lf 15435874315) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 126458467762266) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206729) (lf 16442785800) (lf 15101206729) (lf 15101206729)) (node (lf 25233924214) (lf 7305703371390492999706) (lf 25233924214) (lf 25233924214))) (node (node (lf 10625756950164884619280) (lf 1116994971229945914) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 864795044787683500) (lf 7896026217641687826484) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 122610245066955) (lf 7453250292487068925960) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 999887085186564128) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1630343) (lf 3408215) (lf 13289062470) (lf 1630343)) (node (lf 10994520702000933650442) (lf 9371756720948718764056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15369674949) (lf 9150611981338590085174) (lf 15369674949) (lf 15369674949)) (node (lf 6778560549) (lf 8781541968785162420236) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879587985) (lf 819738704125280280) (lf 11879587985) (lf 11879587985)) (node (lf 11879702701) (lf 119858981978166) (lf 11879702701) (lf 11879702701)) (node (lf 14027415693) (lf 9371909869724328706120) (lf 14027415693) (lf 14027415693)) (node (lf 15973613744) (lf 792716004769005590) (lf 15973613744) (lf 15973613744))) (node (node (lf 1261025489527685140) (lf 837768490630152203) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 105015642742935) (lf 7822230229749414133804) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295916691) (lf 134701315325990) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884026638398) (lf 7674755346455666966554) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3422871587) (lf 1008916276754251848) (lf 3422871587) (lf 3422871587)) (node (lf 96114251527134608588390430) (lf 9371810779537410097204) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 7453367386077380771848) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227941) (lf 8781559996377811468324) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 122056931524646) (lf 1106053)) (node (lf 15369281699) (lf 1026940568519524363) (lf 15369281699) (lf 15369281699)) (node (lf 175926223028256) (lf 9371927873127721943092) (lf 175926223028256) (lf 175926223028256)) (node (lf 122610245099727) (lf 7305586270103599759372) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 1269899) (lf 3391845) (lf 111063425695806) (lf 1269899)) (node (lf 3020201997) (lf 8043744270026546003992) (lf 3020201997) (lf 3020201997)) (node (lf 127008023060679) (lf 8486457139288823463994) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941383) (lf 7453232284685629177876) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7748434236364146507923) (lf 12214255627) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405043) (lf 123158187999296) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 9371954912317672259668) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 909809595080851478) (lf 2007269) (lf 2007269))) (node (node (lf 1269787) (lf 837769590141796363) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 7822284272944942678060) (lf 16711622837) (lf 16711622837)) (node (lf 47834326425623) (lf 828744803935240200) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 7453277327278972731424) (lf 3514795) (lf 3514795)))) (node (node (node (lf 872488965) (lf 3309887) (lf 909820590197129258) (lf 872488965)) (node (lf 10847144912192639614982) (lf 1117019160485757030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 9371783759039157452854) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7453223273088327909388) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1187979) (lf 3539315) (lf 114362497499206) (lf 1187979)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 44535120437257) (lf 8486403099391829803072) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040681643) (lf 114359142055956) (lf 16040681643) (lf 16040681643))) (node (node (lf 954862087250813074) (lf 14362402902) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 99517816152213) (lf 125358553464916) (lf 99517816152213) (lf 99517816152213)) (node (lf 1513262256791076880) (lf 9150593986731289870426) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130775) (lf 90170288537626) (lf 16712130775) (lf 16712130775))) (node (node (lf 4228112411) (lf 900822189384204346) (lf 4228112411) (lf 4228112411)) (node (lf 105015911211163) (lf 9371909854331165917228) (lf 105015911211163) (lf 105015911211163)) (node (lf 1108007568553853078) (lf 7305631303900850290696) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 108862389141536) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3195211) (lf 122057602613296) (lf 11074183301)) (node (lf 12416491657) (lf 139648178307096) (lf 12416491657) (lf 12416491657)) (node (lf 1613893) (lf 8412679167994082541622) (lf 1613893) (lf 1613893)) (node (lf 1892579) (lf 855785093665898508) (lf 1892579) (lf 1892579))) (node (node (lf 3288473609) (lf 3506559) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 117659824472116) (lf 12819226795) (lf 12819226795)) (node (lf 1663051) (lf 9150593972437638709312) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 720658410730946582) (lf 1958063) (lf 1958063))) (node (node (lf 118209782161559) (lf 16644137080) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512780695877238806) (lf 126458870415456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728595) (lf 134699570495500) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 909828290133966874) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 123705863905425) (lf 900825487650652224) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356244511) (lf 9371765743541136310324) (lf 35738356244511) (lf 35738356244511)) (node (lf 999920078253867162) (lf 792708308187611144) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3522841) (lf 828759099465662500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760533807327459983364) (lf 3391835) (lf 936859785516154954) (lf 79791760533807327459983364)) (node (lf 11611234467) (lf 8412535036313332006936) (lf 11611234467) (lf 11611234467)) (node (lf 8412670170696942895236) (lf 7379562422871689527354) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155788370084) (lf 114358605185036) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1204243) (lf 900803497418096664) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 136351656640566) (lf 12953460909) (lf 12953460909)) (node (lf 14832771213) (lf 8486511190180933402696) (lf 14832771213) (lf 14832771213)) (node (lf 974899) (lf 999900282413105174) (lf 974899) (lf 974899))) (node (node (lf 88520954929301) (lf 900818890580885556) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076653869361651925158) (lf 8486313016404165951532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 16443113520) (lf 14698569923) (lf 14698569923)) (node (lf 140203773386943) (lf 936833391868379162) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013838499) (lf 1144024265575612488) (lf 12013838499) (lf 12013838499)) (node (lf 140200686117051) (lf 8412616116499787612212) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690001951) (lf 108860778528776) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260711) (lf 93469628776486) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 90117) (lf 3260715) (lf 12349390886) (lf 90117)) (node (lf 12013887651) (lf 1035944471588290644) (lf 12013887651) (lf 12013887651)) (node (lf 140200551866551) (lf 8043735278220454035508) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825364451407) (lf 909801898499457032) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 13490004101) (lf 3244383) (lf 14899675230) (lf 13490004101)) (node (lf 6862972516324592599178) (lf 9150422813661565763608) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 47834057990211) (lf 8412580091001303466042) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616103) (lf 828744804740546580) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3422740499) (lf 1026904284635267079) (lf 3422740499) (lf 3422740499)) (node (lf 11879686289) (lf 117660227125306) (lf 11879686289) (lf 11879686289)) (node (lf 120959836651660) (lf 9372062992111659581512) (lf 120959836651660) (lf 120959836651660)) (node (lf 2007267) (lf 855766399552307222) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462601) (lf 981883680853491723) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115288719541) (lf 7822239236948668891180) (lf 106115288719541) (lf 106115288719541)) (node (lf 186922681647124) (lf 1103490773510832196) (lf 186922681647124) (lf 186922681647124)) (node (lf 3162371) (lf 8781650062872800903194) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204359) (lf 3408183) (lf 7453277332776530870314) (lf 1204359)) (node (lf 12148056197) (lf 1144034160575987723) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421857) (lf 9150611980239078457396) (lf 106115691421857) (lf 106115691421857)) (node (lf 1144037465621479638) (lf 828747003226963980) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1206973497100812292) (lf 3457383) (lf 12751536190) (lf 1206973497100812292)) (node (lf 95119232770189) (lf 8412697165899917639704) (lf 95119232770189) (lf 95119232770189)) (node (lf 8486466154191170060422) (lf 8412724206189379584058) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1071983720075411622) (lf 96766955749396) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 10182836929063844724740) (lf 12483387450) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12282388643) (lf 116561655005256) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 8265123247394833252438) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 130851950936086) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590957989897410068490) (lf 981884783385329718) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 9371810775139363586092) (lf 1531963) (lf 1531963)) (node (lf 12618104422856248573974) (lf 6125012661583527231496) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227913) (lf 12349341728) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 999900284157935664) (lf 2483134469)) (node (lf 15503646887) (lf 100065759117336) (lf 15503646887) (lf 15503646887)) (node (lf 6644359235) (lf 8265006136212335362102) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095008) (lf 91268860657676) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 1695883) (lf 3449251) (lf 8781650087062056714310) (lf 1695883)) (node (lf 3154468903) (lf 119858310889516) (lf 3154468903) (lf 3154468903)) (node (lf 12101532530700077006856) (lf 8265096213702441074752) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15168258218) (lf 6272586621870053474326) (lf 15168258218) (lf 15168258218))) (node (node (lf 30238247673875) (lf 14630871130) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857885867424759956) (lf 123159664394326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101206735) (lf 8486529217773582450784) (lf 15101206735) (lf 15101206735)) (node (lf 16577781975) (lf 91269800181786) (lf 16577781975) (lf 16577781975))) (node (node (lf 1318945) (lf 981886979388424203) (lf 1318945) (lf 1318945)) (node (lf 855786745484361882) (lf 8486511174787770613804) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224275530) (lf 720650714149552136) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195157) (lf 8191264183819008819232) (lf 3195157) (lf 3195157)))) (node (node (node (lf 73735) (lf 3375445) (lf 12752191550) (lf 73735)) (node (lf 101166211170440) (lf 8043555118842196099096) (lf 101166211170440) (lf 101166211170440)) (node (lf 15369543875) (lf 8412697182392592056374) (lf 15369543875) (lf 15369543875)) (node (lf 1876069) (lf 104463000387596) (lf 1876069) (lf 1876069))) (node (node (lf 9731940489) (lf 136348502523915) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 136351522422836) (lf 1450033) (lf 1450033)) (node (lf 14698504387) (lf 9150620994035402981440) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 7305658333195195957270) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386017198214) (lf 900814492534374444) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 105015777091735) (lf 139653278580836) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151171) (lf 134700241584150) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 7305793443383040573466) (lf 1810621) (lf 1810621))) (node (node (lf 123158188531864) (lf 1026926277217255488) (lf 123158188531864) (lf 123158188531864)) (node (lf 69823350956063) (lf 8486340042399976734772) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 12349145096) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 104464611000356) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 104464745218086) (lf 155659)) (node (lf 55528894275619) (lf 981902375571374166) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019871287689398) (lf 8043744285419708792884) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 105785658228184424395685918) (lf 122054918258696) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 7379382255801213173892) (lf 3375457) (lf 7305793463174249873470) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 8412580072309605793816) (lf 3288703019) (lf 3288703019)) (node (lf 98530627489893313900199942) (lf 7822320309438543102010) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 84672327663636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12013707411) (lf 1143997877296545816) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 126456320278586) (lf 12953460881) (lf 12953460881)) (node (lf 5436465223) (lf 9150548947436481200212) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7453376400973216923670) (lf 2023635) (lf 2023635))) (node (node (lf 101715631349897) (lf 1026919677798285323) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 9150404810258172526636) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098999269653364932) (lf 16443490398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3227907) (lf 738678306798600224) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335435) (lf 3391803) (lf 999900283755282474) (lf 1335435)) (node (lf 8412526040113556504708) (lf 1117015861950873696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 7822257256844736544822) (lf 106115557171361) (lf 106115557171361)) (node (lf 1843297) (lf 8781343810401557757964) (lf 1843297) (lf 1843297))) (node (node (lf 774698310208405636) (lf 3309935) (lf 909834883848290372) (lf 774698310208405636)) (node (lf 103915728511117) (lf 9371954879332323426328) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453701) (lf 8486529196882861523002) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500755045) (lf 7453340371076686266388) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 117110136283283) (lf 13422362631) (lf 117110136283283) (lf 117110136283283)) (node (lf 6863008549520194945170) (lf 125357748158536) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972615) (lf 9150593984532266614870) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 6272613645666841002010) (lf 8523800663) (lf 8523800663))) (node (node (lf 119859250946186) (lf 1035927978913873974) (lf 119859250946186) (lf 119859250946186)) (node (lf 1414164371814629402) (lf 9371846803936382615596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122609976533143) (lf 7453178234893030866952) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178765) (lf 855771897110446112) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3211591) (lf 7453376415266868084784) (lf 9463472261)) (node (lf 12416508069) (lf 116558433779736) (lf 12416508069) (lf 12416508069)) (node (lf 14161584323) (lf 9371810780636921724982) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 7305676342096147333132) (lf 1859683) (lf 1859683))) (node (node (lf 927837190414745734) (lf 3187075) (lf 13959495760) (lf 927837190414745734)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 114912455598217) (lf 8043744292016778559552) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 84672461881366) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 47832447049751) (lf 15301927012) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 139652339056726) (lf 1499191) (lf 1499191)) (node (lf 1843409) (lf 9371981942711529554020) (lf 1843409) (lf 1843409)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293657) (lf 1008908580441292858) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953559221) (lf 7084369478396991160372) (lf 12953559221) (lf 12953559221)) (node (lf 12765570287405265141786) (lf 7453232278088559411208) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3211543) (lf 936836690403262496) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1122439) (lf 3490133) (lf 999906881764573252) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8264952076524132401176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495621) (lf 9150593966940080570422) (lf 13490495621) (lf 13490495621)) (node (lf 7047258181) (lf 7453376395475658784780) (lf 7047258181) (lf 7047258181))) (node (node (lf 10805715081) (lf 10200743947) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 109963377180726) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698504387) (lf 9371900862525073948744) (lf 14698504387) (lf 14698504387)) (node (lf 16040730801) (lf 93468555034646) (lf 16040730801) (lf 16040730801))) (node (node (lf 13745439023113) (lf 819754097288069172) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802102669463) (lf 6715425585324827770924) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 134701181108260) (lf 14430150867) (lf 14430150867)) (node (lf 1720444884563640414) (lf 108861986488346) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2885984291) (lf 954873081225707592) (lf 2885984291) (lf 2885984291)) (node (lf 69823216672799) (lf 8265006135112823734324) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810645) (lf 104462731952136) (lf 1810645) (lf 1810645)) (node (lf 3277089) (lf 7674755351953225105444) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 108862791794726) (lf 548883)) (node (lf 10773348923200854310916) (lf 1144031962157006934) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 8265123228703135580212) (lf 1581121) (lf 1581121)) (node (lf 123710025162959) (lf 8781650052977196253192) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 352267) (lf 3490145) (lf 108864402407486) (lf 352267)) (node (lf 26941055082509) (lf 9150485864056349065240) (lf 26941055082509) (lf 26941055082509)) (node (lf 118210990497987) (lf 8043735281518988918842) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214755541699262988326) (lf 720657311219318804) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14161207443) (lf 12080021515) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 116561118134336) (lf 3557187619) (lf 3557187619)) (node (lf 6375989323) (lf 9150566961834990714964) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 8781541974282720559126) (lf 1728691) (lf 1728691))) (node (node (lf 828746454143238280) (lf 1144013269854748683) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136901614297241) (lf 8043618180232095678508) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098999269653250196) (lf 828743704423596040) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597603) (lf 3162431) (lf 7453376411968333201450) (lf 1597603)) (node (lf 56628540203047) (lf 1117018061242564708) (lf 56628540203047) (lf 56628540203047)) (node (lf 869299194305052832) (lf 8412553067204515938358) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1585320401457250336) (lf 8191075021639542636556) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 647185) (lf 3391859) (lf 13154189380) (lf 647185)) (node (lf 846773498580123788) (lf 9372062965723380514840) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535120453641) (lf 9371981919621785370682) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621361843598295112) (lf 7674755343157132083220) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 117110136283269) (lf 14228185172) (lf 117110136283269) (lf 117110136283269)) (node (lf 169328347856916) (lf 117661971955796) (lf 169328347856916) (lf 169328347856916)) (node (lf 1712209) (lf 9372062999808240975958) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 87971265249306) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228128799) (lf 864793392096739386) (lf 4228128799) (lf 4228128799)) (node (lf 105016045559963) (lf 8265105209906579554348) (lf 105016045559963) (lf 105016045559963)) (node (lf 999917328870719638) (lf 8781343808202534502408) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293453) (lf 882793494874718240) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000375941) (lf 3342663) (lf 8191264192615101841456) (lf 10000375941)) (node (lf 12416508041) (lf 125354526933016) (lf 12416508041) (lf 12416508041)) (node (lf 15235342531) (lf 9150539923744552026166) (lf 15235342531) (lf 15235342531)) (node (lf 1876195) (lf 828759097855049740) (lf 1876195) (lf 1876195))) (node (node (lf 3288473613) (lf 3383707) (lf 1071978764487688286) (lf 3288473613)) (node (lf 12819243183) (lf 105565196386356) (lf 12819243183) (lf 12819243183)) (node (lf 110514207752328) (lf 8486484164185122619456) (lf 110514207752328) (lf 110514207752328)) (node (lf 1958119) (lf 7453205264187376533526) (lf 1958119) (lf 1958119))) (node (node (lf 84023517546408279781031942) (lf 15436177510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437260579116744491030) (lf 136354072559706) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709085524113) (lf 1103473177566429196) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924200) (lf 7453277323980437848090) (lf 25233924200) (lf 25233924200))) (node (node (lf 10625756967207516225560) (lf 1116994971498381370) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1564735) (lf 8043600170231632674868) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 93467615510536) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7453232293481722200100) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122313) (lf 3424599) (lf 999907981276201030) (lf 1122313)) (node (lf 102816082665643) (lf 6863008534118911098904) (lf 102816082665643) (lf 102816082665643)) (node (lf 14295801989) (lf 9371972910223507357750) (lf 14295801989) (lf 14295801989)) (node (lf 13134550210374361710628) (lf 7674755338759085572108) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 14027071633) (lf 837753102634795032) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 123157516910646) (lf 11879702701) (lf 11879702701)) (node (lf 13624713357) (lf 8265123239698251857992) (lf 13624713357) (lf 13624713357)) (node (lf 15973613744) (lf 855785094336987158) (lf 15973613744) (lf 15973613744))) (node (node (lf 1261021641035644936) (lf 837768496066019380) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 135802505322663) (lf 7896017206044386557996) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698602707) (lf 1103492970789290026) (lf 14698602707) (lf 14698602707)) (node (lf 140204310388959) (lf 111061009776666) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6644097059) (lf 1026930675263766600) (lf 6644097059) (lf 6644097059)) (node (lf 96114251522628260181950494) (lf 7822320306140008218676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 107761266884616) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162407) (lf 122056797306916) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 11140923430) (lf 1138821)) (node (lf 125905692565667) (lf 1026940571136852058) (lf 125905692565667) (lf 125905692565667)) (node (lf 1441187619047604256) (lf 8412724202890844700724) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140202699612375) (lf 7453160222693544607756) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1400971) (lf 3457381) (lf 909831585313407038) (lf 1400971)) (node (lf 11068262641749675245580) (lf 8265105198911463276568) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 118211393151171) (lf 9371900854828492554298) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941351) (lf 91269397528596) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1220629) (lf 12214951990) (lf 1220629) (lf 1220629)) (node (lf 12550840499) (lf 125357211287616) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 8486529211176512684116) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 114359276273686) (lf 2007253) (lf 2007253))) (node (node (lf 32437673615379) (lf 864791193073483830) (lf 32437673615379) (lf 32437673615379)) (node (lf 12953526425) (lf 8043645201829859950636) (lf 12953526425) (lf 12953526425)) (node (lf 52232641372183) (lf 7305586267904576503816) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 96767761055776) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 122057199960106) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 1144040758250029158) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 90169349013516) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1187975) (lf 3252619) (lf 122059079008326) (lf 1187975)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 57729259970569) (lf 9150485886046581620800) (lf 57729259970569) (lf 57729259970569)) (node (lf 15235375275) (lf 122055723565076) (lf 15235375275) (lf 15235375275))) (node (node (lf 7822230218758660702340) (lf 14362001419) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 103916265447573) (lf 126458065109076) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101206735) (lf 9150612001129799385178) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 6272640667264605274138) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 954865381221548043) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844221098) (lf 8265123224305089069100) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9076798001593970114710) (lf 7453205256490795139080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 8191246169420499304480) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3293515) (lf 11812012080) (lf 13221666949)) (node (lf 12416589961) (lf 6715389545532692463640) (lf 12416589961) (lf 12416589961)) (node (lf 46734143692867) (lf 8486466144289054965814) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504007363) (lf 909828289194442764) (lf 15504007363) (lf 15504007363))) (node (node (lf 5435957257) (lf 3539327) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (node (lf 12175256455500754599946) (lf 9371954901322555981888) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718439) (lf 7453223278585886048278) (lf 17114718439) (lf 17114718439))) (node (node (lf 118209782145171) (lf 17046757502) (lf 118209782145171) (lf 118209782145171)) (node (lf 11437512784544503480342) (lf 136354475212896) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839167571) (lf 1103478675661520916) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 12349292570) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 123708011454617) (lf 954868683179196480) (lf 123708011454617) (lf 123708011454617)) (node (lf 69823350956091) (lf 7896044232040197341236) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253801626) (lf 855785093397463048) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162395) (lf 7453277329477995986980) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205138888510980100) (lf 3440987) (lf 13557497930) (lf 9740205138888510980100)) (node (lf 12550774955) (lf 8486322012608304431128) (lf 12550774955) (lf 12550774955)) (node (lf 47833655337027) (lf 7822284280641524072506) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099004218327990436) (lf 122055186694156) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1543675923) (lf 954846692946640920) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 139650191573046) (lf 11879686289) (lf 11879686289)) (node (lf 14832672909) (lf 9150593976835685220424) (lf 14832672909) (lf 14832672909)) (node (lf 811059) (lf 7305766419586253045782) (lf 811059) (lf 811059))) (node (node (lf 84122774184073) (lf 954862086109429812) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653869361651925142) (lf 9150395803058917769260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 134701986414640) (lf 14698569875) (lf 14698569875)) (node (lf 140204243271902) (lf 8781587012478017601562) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15235063971) (lf 1144024265844047944) (lf 15235063971) (lf 15235063971)) (node (lf 106115691372719) (lf 8486403092794760036404) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825498701903) (lf 8191246156226359771144) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309863) (lf 7453277330577507614758) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3309867) (lf 999900283486847014) (lf 155653)) (node (lf 15235113123) (lf 1117009264881107028) (lf 15235113123) (lf 15235113123)) (node (lf 140200551866543) (lf 8265096207105371308084) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825364451359) (lf 8781559980984648679432) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 10268844169) (lf 3277151) (lf 1507432) (lf 10268844169)) (node (lf 1417261) (lf 9371783742546483036184) (lf 1417261) (lf 1417261)) (node (lf 56630151012419) (lf 8486367067296275890234) (lf 56630151012419) (lf 56630151012419)) (node (lf 57731273252903) (lf 7453160227091591118868) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570224147) (lf 1026904286984699928) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 119859250413626) (lf 12953460881) (lf 12953460881)) (node (lf 120960239304844) (lf 8043744303011894837332) (lf 120960239304844) (lf 120960239304844)) (node (lf 2007251) (lf 7305793441184017317910) (lf 2007251) (lf 2007251))) (node (node (lf 88520954912905) (lf 981883684142137396) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 7896026213243641315372) (lf 12416639157) (lf 12416639157)) (node (lf 1531270608053633044) (lf 16443277380) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3187075) (lf 7010501426313609642016) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335431) (lf 3424567) (lf 96768432144426) (lf 1335431)) (node (lf 15369412773) (lf 1026943867054456839) (lf 15369412773) (lf 15369412773)) (node (lf 106115691389105) (lf 9371972909123995729972) (lf 106115691389105) (lf 106115691389105)) (node (lf 1144037465621479630) (lf 7305604284502109274124) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 9731940485) (lf 3342697) (lf 999903577860980798) (lf 9731940485)) (node (lf 103915460059277) (lf 9371927857734559154200) (lf 103915460059277) (lf 103915460059277)) (node (lf 8486466157489772093574) (lf 8486511182484352008250) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108012517094375590) (lf 855785094202769428) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10182981044251920580612) (lf 12886007872) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12282388627) (lf 117661166649416) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 8412697199984778100822) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 999881587628425238) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 1008906378532012039) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 8043681230626878980140) (lf 34638576050203) (lf 34638576050203)) (node (lf 122609976631495) (lf 6272586614173472079880) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260681) (lf 999900283084193824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 7453340386469849055280) (lf 4630618117)) (node (lf 127005875298467) (lf 102264782405656) (lf 127005875298467) (lf 127005875298467)) (node (lf 6644392003) (lf 8412580088802280210486) (lf 6644392003) (lf 6644392003)) (node (lf 1013431976714698912) (lf 747674510937079820) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1433735) (lf 3473785) (lf 114362765934666) (lf 1433735)) (node (lf 4228243499) (lf 123156845821996) (lf 4228243499) (lf 4228243499)) (node (lf 114912455614661) (lf 8412670166292385923136) (lf 114912455614661) (lf 114912455614661)) (node (lf 130857051963562) (lf 7010456384819777716246) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 47830433718291) (lf 15033491552) (lf 47830433718291) (lf 47830433718291)) (node (lf 9002839869819446395028) (lf 125358687682646) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206729) (lf 9150612004428334268512) (lf 15101206729) (lf 15101206729)) (node (lf 16577781943) (lf 8191102050933888303130) (lf 16577781943) (lf 16577781943))) (node (node (lf 35736342749209) (lf 981886982677020730) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953559227) (lf 9371954890327439704108) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224275482) (lf 7453223270889304653832) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227925) (lf 909815092638990368) (lf 3227925) (lf 3227925)))) (node (node (node (lf 188423) (lf 3391829) (lf 999903583229689918) (lf 188423)) (node (lf 101166882275464) (lf 8264916047727113371672) (lf 101166882275464) (lf 101166882275464)) (node (lf 125908377182403) (lf 9150566945342316298294) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047258211) (lf 8191210129628363997196) (lf 7047258211) (lf 7047258211))) (node (node (lf 10805715085) (lf 139647037456395) (lf 10805715085) (lf 10805715085)) (node (lf 35737416622125) (lf 139650057355316) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663171) (lf 9371981922920320254016) (lf 1663171) (lf 1663171)) (node (lf 16040911055) (lf 7453232285785140805654) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870385950048390) (lf 981879282806915083) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135802505339063) (lf 136354877866086) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151123) (lf 1103492969715548186) (lf 5839151123) (lf 5839151123)) (node (lf 16376365244) (lf 7674728324857902694426) (lf 16376365244) (lf 16376365244))) (node (node (lf 123158188531856) (lf 1116998269764829248) (lf 123158188531856) (lf 123158188531856)) (node (lf 34638576148511) (lf 7379562419573154644020) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810651) (lf 999900281473581064) (lf 1810651) (lf 1810651)) (node (lf 3178785) (lf 7453367401470543560740) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 8191210143922015158310) (lf 286731)) (node (lf 55528894341157) (lf 1008923973335646294) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019871287689390) (lf 8265105214304626065460) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 105785658223678075989245982) (lf 9127657480) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 1138699) (lf 3408225) (lf 7453367415764194721854) (lf 1138699)) (node (lf 24741897609229) (lf 9150449835259330035736) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 8043681238323460374586) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 65427854647335) (lf 828750302298767380) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14161191059) (lf 11543085067) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 136351925076026) (lf 1466419) (lf 1466419)) (node (lf 6376005711) (lf 9371909876321398472788) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 108861718052886) (lf 2023603) (lf 2023603))) (node (node (lf 6789122479188201341064) (lf 1035926879402246196) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184567) (lf 9371765739143089799212) (lf 136902151184567) (lf 136902151184567)) (node (lf 1098999269653364884) (lf 2007144) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3252619) (lf 828753601639006240) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 3440955) (lf 7453340383171314171946) (lf 1597579)) (node (lf 1368103) (lf 1117015860944044043) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 7896044233139708969014) (lf 106115557105825) (lf 106115557105825)) (node (lf 53332689952801) (lf 7305631306099873546252) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 139275) (lf 3342703) (lf 114362363281476) (lf 139275)) (node (lf 103915460010125) (lf 8486529178191163850776) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 9150611983537613340730) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273498697) (lf 104463537258516) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 99516071190661) (lf 13422878792) (lf 99516071190661) (lf 99516071190661)) (node (lf 1482805) (lf 126457259802696) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 9150611998930776129622) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 828750302701420570) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983751221386) (lf 1116992772206690358) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814563866) (lf 7896161321232462676012) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135804653068439) (lf 7674539163777948139528) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195149) (lf 7305793446681575456800) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3227975) (lf 108863462883376) (lf 10000343173)) (node (lf 11208532105) (lf 117657945423896) (lf 11208532105) (lf 11208532105)) (node (lf 15235326147) (lf 8486403093894271664182) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 7453250294686092181516) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187857) (lf 3219847) (lf 999913473465630800) (lf 1187857)) (node (lf 7449600047) (lf 139649520484396) (lf 7449600047) (lf 7449600047)) (node (lf 114362699792580) (lf 8265105220901695832128) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438291503) (lf 8191048005539336503318) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 84022336846697872777953286) (lf 15301640203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638307680295) (lf 123159932829786) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101206673) (lf 9372063007504822370404) (lf 15101206673) (lf 15101206673)) (node (lf 206716307161192) (lf 93468823470106) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293649) (lf 1026922976333217803) (lf 53330676293649) (lf 53330676293649)) (node (lf 12953559213) (lf 7379517383576880857140) (lf 12953559213) (lf 12953559213)) (node (lf 122610379350219) (lf 91268592222216) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227927) (lf 122056528871456) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1237127) (lf 3539285) (lf 909835988728627270) (lf 1237127)) (node (lf 10994466657705893576714) (lf 8412526029114077249560) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 125908377215173) (lf 9371954895824997842998) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 108861046964236) (lf 7047258149) (lf 7047258149))) (node (node (lf 11879456905) (lf 10201686040) (lf 11879456905) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 116560447045686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14027415749) (lf 8043744296414825070664) (lf 14027415749) (lf 14027415749)) (node (lf 1949904) (lf 7453277321781414592534) (lf 1949904) (lf 1949904))) (node (node (lf 18143619768329) (lf 819754091852234763) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015642841239) (lf 7084360466799689891884) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698586323) (lf 1103478676869480486) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640382) (lf 8191246166121964421146) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6644080675) (lf 963880280480464968) (lf 6644080675) (lf 6644080675)) (node (lf 96111964126363120197550110) (lf 8412580087702768582708) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 8191210127429340741640) (lf 1826911) (lf 1826911)) (node (lf 3178789) (lf 111061680865316) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548899) (lf 3375413) (lf 8191246172719034187814) (lf 548899)) (node (lf 11611185315) (lf 1144031961552699403) (lf 11611185315) (lf 11611185315)) (node (lf 35738356162593) (lf 8412697181293080428596) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202833862871) (lf 81373255860236) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 614411) (lf 3514795) (lf 891817186803892286) (lf 614411)) (node (lf 3288703013) (lf 9371846792941266337816) (lf 3288703013) (lf 3288703013)) (node (lf 127007083520195) (lf 8265096210403906191418) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 7453223277486374420500) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 12013756563) (lf 12080734260) (lf 12013756563) (lf 12013756563)) (node (lf 3557187603) (lf 117660629778496) (lf 3557187603) (lf 3557187603)) (node (lf 7449731147) (lf 9371927890719907987540) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 7674755344256643710998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 828750302635278472) (lf 1144013270727770164) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12953526453) (lf 9371783753541599313964) (lf 12953526453) (lf 12953526453)) (node (lf 1761367) (lf 7453151213295266594824) (lf 1761367) (lf 1761367)) (node (lf 3326211) (lf 7453250305681208459296) (lf 3326211) (lf 3326211)))) (node (node (node (lf 7158066364012550996100) (lf 3211583) (lf 7674755355251759988778) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 1144039658134208519) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 869299194036617376) (lf 8486340043499488362550) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1585320401457250336) (lf 6272631652368769122316) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253963) (lf 3424627) (lf 999906876395864132) (lf 253963)) (node (lf 846771849111306380) (lf 98967589650476) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 57729259986953) (lf 9372062984415078187066) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040878283) (lf 111060607123476) (lf 16040878283) (lf 16040878283))) (node (node (lf 810731505810817156) (lf 14227767307) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1387137825643986964) (lf 119860995244116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53331750363153) (lf 8412724223781565628506) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 720660609754202138) (lf 17114800375) (lf 17114800375))) (node (node (lf 6375612447) (lf 900822189115768890) (lf 6375612447) (lf 6375612447)) (node (lf 103916399583387) (lf 8412679162496524402732) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108007568553951382) (lf 828750301493461000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 7453376406470775062560) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3457353) (lf 909823888732012592) (lf 11074117765)) (node (lf 12416589989) (lf 126454038577176) (lf 12416589989) (lf 12416589989)) (node (lf 14161633475) (lf 9371900852629469298742) (lf 14161633475) (lf 14161633475)) (node (lf 15369789635) (lf 7453277316283856453644) (lf 15369789635) (lf 15369789635))) (node (node (lf 5435957261) (lf 3408255) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 109963242962996) (lf 16040468655) (lf 16040468655)) (node (lf 114362699792520) (lf 9150566950839874437184) (lf 114362699792520) (lf 114362699792520)) (node (lf 2089199) (lf 87970996813846) (lf 2089199) (lf 2089199))) (node (node (lf 100615582834835) (lf 16644104312) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437512784544503578662) (lf 139652607492186) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14027399313) (lf 1103490769752735756) (lf 14027399313) (lf 14027399313)) (node (lf 16712122612) (lf 96767358402586) (lf 16712122612) (lf 16712122612))) (node (node (lf 87046201075363972919787536) (lf 1144016568994218042) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356244535) (lf 8264961099116549947444) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245001371) (lf 765686710423339016) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408153) (lf 828755800930730020) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852209157) (lf 3490135) (lf 108864000032838) (lf 40133852209157)) (node (lf 11745468587) (lf 7084369463003828371480) (lf 11745468587) (lf 11745468587)) (node (lf 15369543813) (lf 9371981917422762115126) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 111060070252556) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 14027202705) (lf 837753102903230488) (lf 14027202705) (lf 14027202705)) (node (lf 1450159) (lf 125356540198966) (lf 1450159) (lf 1450159)) (node (lf 14832771269) (lf 9371927884122838220872) (lf 14832771269) (lf 14832771269)) (node (lf 1704112) (lf 909828289865531414) (lf 1704112) (lf 1704112))) (node (node (lf 1261025489527685128) (lf 864790093561856052) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 135802505322647) (lf 8043591158634331406380) (lf 135802505322647) (lf 135802505322647)) (node (lf 14430134467) (lf 1103486374122078256) (lf 14430134467) (lf 14430134467)) (node (lf 140204310388927) (lf 909811794104107034) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11208532131) (lf 1035937874518523976) (lf 11208532131) (lf 11208532131)) (node (lf 106115691405495) (lf 8043681235024925491252) (lf 106115691405495) (lf 106115691405495)) (node (lf 53332690001999) (lf 8191237149027105013768) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211559) (lf 11006705700) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 999890383721447462) (lf 1204357)) (node (lf 12148121765) (lf 1035947770123173978) (lf 12148121765) (lf 12148121765)) (node (lf 175926222913568) (lf 8486511179185817124916) (lf 175926222913568) (lf 175926222913568)) (node (lf 140202699612367) (lf 82472767504396) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1663115) (lf 3506533) (lf 114361960628286) (lf 1663115)) (node (lf 97318390292645) (lf 8412679151501408124952) (lf 97318390292645) (lf 97318390292645)) (node (lf 127008023044291) (lf 8412679170193105797178) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805189808295) (lf 7453250299084138692628) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 46732801122323) (lf 12482723847) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170915) (lf 126456722931776) (lf 12148170915) (lf 12148170915)) (node (lf 14027448523) (lf 9150611997831264501844) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 936831192845123606) (lf 2007221) (lf 2007221))) (node (node (lf 50031738740763) (lf 864791193341919286) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711688377) (lf 8265006130714777223212) (lf 16711688377) (lf 16711688377)) (node (lf 12618104422856248672326) (lf 7453160220494521352200) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3383707) (lf 855785095008075808) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 11409358890) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1144050653854679160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730115) (lf 7822284278442500816950) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 6272640659568023879692) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433745) (lf 3375481) (lf 13288407110) (lf 1433745)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 57729796874249) (lf 9371846814931498893376) (lf 57729796874249) (lf 57729796874249)) (node (lf 15973761226) (lf 9932963860) (lf 15973761226) (lf 15973761226))) (node (node (lf 954862087049461892) (lf 14630469639) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101716973625493) (lf 136353669906516) (lf 101716973625493) (lf 101716973625493)) (node (lf 1712335) (lf 9371972930014716657754) (lf 1712335) (lf 1712335)) (node (lf 17114783975) (lf 7231871359099246788634) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 963872583899070522) (lf 4228112407) (lf 4228112407)) (node (lf 855787295844221082) (lf 9150566939844758159404) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1794139) (lf 7674566185375712411656) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 891800694129475616) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3342667) (lf 999895881279586352) (lf 13221798021)) (node (lf 828759099600830600) (lf 7084324427007554584600) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 55531042054213) (lf 9150548930943806783542) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007331) (lf 12349177868) (lf 15504007331) (lf 15504007331))) (node (node (lf 3288604689) (lf 83571943604235) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 123157382692916) (lf 12819226791) (lf 12819226791)) (node (lf 1486230763019452426) (lf 8486529200181396406336) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 16040911023) (lf 90170020102166) (lf 16040911023) (lf 16040911023))) (node (node (lf 819738705199775878) (lf 17046683659) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015777091763) (lf 139653010145376) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107603027) (lf 16442884116) (lf 6107603027) (lf 6107603027)) (node (lf 16712106168) (lf 7453340374375221149722) (lf 16712106168) (lf 16712106168))) (node (node (lf 123708011454609) (lf 963875882433953856) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356211743) (lf 8043618184630142189620) (lf 35738356211743) (lf 35738356211743)) (node (lf 990912328639266970) (lf 891813890416492552) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195163) (lf 96768029491236) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205143286557491204) (lf 3490139) (lf 13960151120) (lf 9740205143286557491204)) (node (lf 11745452195) (lf 9371765728147973521432) (lf 11745452195) (lf 11745452195)) (node (lf 56629748359235) (lf 7896071256936496496698) (lf 56629748359235) (lf 56629748359235)) (node (lf 134155788124324) (lf 9396092940) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1812111379) (lf 963853892201398296) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 105565599039546) (lf 1450157) (lf 1450157)) (node (lf 120960239354052) (lf 9371954905720602493000) (lf 120960239354052) (lf 120960239354052)) (node (lf 679987) (lf 7453340372176197894166) (lf 679987) (lf 679987))) (node (node (lf 101715094462613) (lf 954862082686615563) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076626847213796245654) (lf 6863008545114027376684) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8043744303020015894674) (lf 134703731900490) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140204243271870) (lf 122056126218266) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11476983971) (lf 963886877550231636) (lf 11476983971) (lf 11476983971)) (node (lf 140200686117047) (lf 9150485879449511854132) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825498701855) (lf 7674755336560062316552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162411) (lf 855785095410728998) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3326251) (lf 7305766428382346068006) (lf 286725)) (node (lf 8338730055520019054755) (lf 1144030862645379156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 140200551833775) (lf 8412670159695316156468) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418639) (lf 114358336749576) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13490069641) (lf 3318163) (lf 15973417070) (lf 13490069641)) (node (lf 26941055131685) (lf 7822284261949826400280) (lf 26941055131685) (lf 26941055131685)) (node (lf 56630687883331) (lf 9150449853951027707962) (lf 56630687883331) (lf 56630687883331)) (node (lf 61029808365607) (lf 82473304375316) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10134659219) (lf 1035911486239457304) (lf 10134659219) (lf 10134659219)) (node (lf 1581233) (lf 123157785346106) (lf 1581233) (lf 1581233)) (node (lf 1695823) (lf 8265105231896812109908) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 107762206408726) (lf 2007219) (lf 2007219))) (node (node (lf 101715631349909) (lf 1008905279020367879) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 8043600165833586163756) (lf 101717107974297) (lf 101717107974297)) (node (lf 186922681532436) (lf 16443293766) (lf 186922681532436) (lf 186922681532436)) (node (lf 3195139) (lf 7453223284083444187168) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597575) (lf 3522871) (lf 909828291207708714) (lf 1597575)) (node (lf 15369281669) (lf 1035951068658057312) (lf 15369281669) (lf 15369281669)) (node (lf 106115691389089) (lf 9371981916323250487348) (lf 106115691389089) (lf 106115691389089)) (node (lf 1144037465621446862) (lf 7453178237092054122508) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 11611021453) (lf 3244399) (lf 108864805060676) (lf 11611021453)) (node (lf 103915728511141) (lf 8412724187497681911832) (lf 103915728511141) (lf 103915728511141)) (node (lf 8486466157489704943750) (lf 9150593969139103825978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 909828289731313684) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 99516071190675) (lf 12885426187) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550824099) (lf 119860189937736) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 9150566962934502342742) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 1071939182069088278) (lf 8121147447) (lf 8121147447))) (node (node (lf 102264984453258) (lf 1026920777309929483) (lf 102264984453258) (lf 102264984453258)) (node (lf 32439015923739) (lf 8265042159511796252716) (lf 32439015923739) (lf 32439015923739)) (node (lf 118211661586583) (lf 7231817306008113594376) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293449) (lf 7453340377673756033056) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 104465416306736) (lf 2483200005)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13356277955) (lf 8486367065097252634678) (lf 13356277955) (lf 13356277955)) (node (lf 123709957996704) (lf 8781397853597086302220) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1695879) (lf 3506553) (lf 936859780147445834) (lf 1695879)) (node (lf 7449468971) (lf 125355869110316) (lf 7449468971) (lf 7449468971)) (node (lf 110514274869385) (lf 8486457142587358347328) (lf 110514274869385) (lf 110514274869385)) (node (lf 827437) (lf 7305604289999667413014) (lf 827437) (lf 827437))) (node (node (lf 30238650343447) (lf 15033171979) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 126458199326806) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712329) (lf 9371972933313251541088) (lf 1712329) (lf 1712329)) (node (lf 16577650871) (lf 6494019610548032061466) (lf 16577650871) (lf 16577650871))) (node (node (lf 53330676293663) (lf 1008908577555300359) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107381) (lf 9371972904725949218860) (lf 12685107381) (lf 12685107381)) (node (lf 1558297154224209946) (lf 90169080578056) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277077) (lf 8781559994178788212768) (lf 3277077) (lf 3277077)))) (node (node (node (lf 319495) (lf 3424597) (lf 104465953521726) (lf 319495)) (node (lf 101166882259080) (lf 8486276976612030644248) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295834821) (lf 8412724203990356328502) (lf 14295834821) (lf 14295834821)) (node (lf 6778806341) (lf 7305793435686459179020) (lf 6778806341) (lf 6778806341))) (node (node (lf 11879456909) (lf 10200743943) (lf 11879456909) (lf 11879456909)) (node (lf 35737416605713) (lf 102266795671606) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794251) (lf 9372062987713613070400) (lf 1794251) (lf 1794251)) (node (lf 16040911023) (lf 91269531746326) (lf 16040911023) (lf 16040911023))) (node (node (lf 1253401) (lf 1026915282369413164) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 139653412798566) (lf 101717107859607) (lf 101717107859607)) (node (lf 6107586627) (lf 16442982432) (lf 6107586627) (lf 6107586627)) (node (lf 2089087) (lf 882790196339834906) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453030032) (lf 1144019867529101376) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 69823216705591) (lf 7822284277342989189172) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 101164197412872) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 7453376408669798318116) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 855775195645329446) (lf 548875)) (node (lf 55528894275589) (lf 1035945571099918422) (lf 55528894275589) (lf 55528894275589)) (node (lf 1144019871287656622) (lf 8412679166894570913844) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025195735) (lf 130851011411976) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 106507) (lf 3440993) (lf 107764890763326) (lf 106507)) (node (lf 3020251173) (lf 9371810764144247308312) (lf 3020251173) (lf 3020251173)) (node (lf 98531217821735768226848774) (lf 8265042167208377647162) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 108203214782563847118798918) (lf 7453205263087864905748) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403111059) (lf 11543863340) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 139650460008506) (lf 3691421747) (lf 3691421747)) (node (lf 7449747535) (lf 8265123246295321624660) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 8191246163922941165590) (lf 1859795) (lf 1859795))) (node (node (lf 720660063086346376) (lf 1116991672695062580) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416639129) (lf 7084387488397454164012) (lf 12416639129) (lf 12416639129)) (node (lf 1098995421161226388) (lf 7453115184498247565320) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3260675) (lf 7453232291282698944544) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1335443) (lf 3506491) (lf 104465013653546) (lf 1335443)) (node (lf 30239724199971) (lf 1144037459715145824) (lf 30239724199971) (lf 30239724199971)) (node (lf 106115288670369) (lf 8043618185729653817398) (lf 106115288670369) (lf 106115288670369)) (node (lf 193520556818512) (lf 7453205258689818394636) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 253969) (lf 3482023) (lf 8191291225207982391364) (lf 253969)) (node (lf 846773498580123812) (lf 9150611964845915668504) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 40136939708425) (lf 9371972912422530613306) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 107762072190996) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108257235077) (lf 13422911560) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (node (lf 16040845519) (lf 9371972927815693402198) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7305631313796454940698) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214846491) (lf 1144014369970962486) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 8043735273822407524396) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135804116066455) (lf 84671522357256) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244301) (lf 7453367399271520305184) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11074084997) (lf 3260743) (lf 7674755358550294872112) (lf 11074084997)) (node (lf 12416589991) (lf 119856968712216) (lf 12416589991) (lf 12416589991)) (node (lf 13624729795) (lf 9371846809433940754486) (lf 13624729795) (lf 13624729795)) (node (lf 6913024067) (lf 93467883945996) (lf 6913024067) (lf 6913024067))) (node (node (lf 1140957193) (lf 3416479) (lf 14899019870) (lf 1140957193)) (node (lf 11879702699) (lf 100067638165556) (lf 11879702699) (lf 11879702699)) (node (lf 936859236700815496) (lf 8412679173491640680512) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648378493358686254) (lf 8781343815899115896854) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 84023517438318590189256710) (lf 15301959780) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 125358956118106) (lf 30239992635415) (lf 30239992635415)) (node (lf 1712273) (lf 9372063008604333998182) (lf 1712273) (lf 1712273)) (node (lf 206716307161192) (lf 828759098794573850) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10625612834976808763408) (lf 1035930177937129530) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12685058221) (lf 7822239241346715402292) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350171) (lf 8191102041038283653128) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277079) (lf 10738270240) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1368199) (lf 3359063) (lf 936857586492899398) (lf 1368199)) (node (lf 10994520702001000833034) (lf 8486313005409049673752) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 117111478853765) (lf 8486529194683838267446) (lf 117111478853765) (lf 117111478853765)) (node (lf 57731139018789) (lf 891789699013197836) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14026940553) (lf 810731504870522904) (lf 14026940553) (lf 14026940553)) (node (lf 1369129474381430800) (lf 117659958689846) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832771275) (lf 8265105225299742343240) (lf 14832771275) (lf 14832771275)) (node (lf 1949872) (lf 96767089967126) (lf 1949872) (lf 1949872))) (node (node (lf 18143619751945) (lf 837768495797583924) (lf 18143619751945) (lf 18143619751945)) (node (lf 100617327796375) (lf 7379508371979579588652) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295916739) (lf 1103492970520854566) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563509310) (lf 8781541976481743814682) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2886000675) (lf 981894678989979720) (lf 2886000675) (lf 2886000675)) (node (lf 96114251527134608856825886) (lf 8486367063997741006900) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 53332690034775) (lf 855758702970912776) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195173) (lf 8191264186018032074788) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 111061815083046) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1008926172627337306) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028272) (lf 8486484157588052852788) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 5903633720499123699724) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1155211) (lf 3539297) (lf 7674755366246876266558) (lf 1155211)) (node (lf 3288702989) (lf 8412670144302153367576) (lf 3288702989) (lf 3288702989)) (node (lf 118211393167559) (lf 8412670162993851039802) (lf 118211393167559) (lf 118211393167559)) (node (lf 127008828350631) (lf 90169885884436) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 14161240211) (lf 12214919222) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 119859653066816) (lf 3959873587) (lf 3959873587)) (node (lf 6375989319) (lf 8412724220483030745172) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 111060741341206) (lf 2040053) (lf 2040053))) (node (node (lf 828750302635262088) (lf 837769595309211702) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12416622745) (lf 7379562415175108132908) (lf 12416622745) (lf 12416622745)) (node (lf 52232641470535) (lf 81372987424776) (lf 52232641470535) (lf 52232641470535)) (node (lf 3449251) (lf 93469226123296) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3277119) (lf 111062083518506) (lf 1089541)) (node (lf 10847144907794593103878) (lf 1144039658134208523) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869298094524989600) (lf 9150422830154240180278) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 193520556703776) (lf 828752500785184780) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 81605370723245044590002182) (lf 3506547) (lf 111063962566726) (lf 81605370723245044590002182)) (node (lf 846773498580074636) (lf 100067101294636) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 57729796874309) (lf 7822320312737077985344) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040878251) (lf 909808495569223700) (lf 16040878251) (lf 16040878251))) (node (node (lf 954846693886673028) (lf 14228217940) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 169328347742228) (lf 123159530176596) (lf 169328347742228) (lf 169328347742228)) (node (lf 1513254010252492816) (lf 8486511200076538052698) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130791) (lf 7453223280784909303834) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 900822184887795723) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 9150548925446248644652) (lf 105015911276715) (lf 105015911276715)) (node (lf 1108003719927611542) (lf 7231844327605877866504) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 7674737335355692335136) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3490121) (lf 114361021104176) (lf 13221601413)) (node (lf 11879620745) (lf 136349643374616) (lf 11879620745) (lf 11879620745)) (node (lf 8338874188302428700867) (lf 8265105215404137693238) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789603) (lf 96766418878476) (lf 15369789603) (lf 15369789603))) (node (node (lf 2214731785) (lf 3441023) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 116560312827956) (lf 11745452199) (lf 11745452199)) (node (lf 114362699776136) (lf 8412724209487914467392) (lf 114362699776136) (lf 114362699776136)) (node (lf 1958095) (lf 8191075027137100775446) (lf 1958095) (lf 1958095))) (node (node (lf 118207768879251) (lf 16643981323) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578646) (lf 125359358771296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206673) (lf 16442818572) (lf 15101206673) (lf 15101206673)) (node (lf 136905708437688) (lf 855785094605422618) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 106113677861009) (lf 1144016569262653498) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738356244527) (lf 8412535051706494795828) (lf 35738356244527) (lf 35738356244527)) (node (lf 999920078253867210) (lf 96766150443016) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490073) (lf 7453250307880231714852) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3359067) (lf 1071965575314260038) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 8264961083723387158552) (lf 102815948431523) (lf 102815948431523)) (node (lf 125908377182341) (lf 9372062982216054931510) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370116) (lf 909804097522712588) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7674638256168252833928) (lf 864774700399067160) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12953460911) (lf 126456051843126) (lf 12953460911) (lf 12953460911)) (node (lf 14027366541) (lf 8412724213885960978504) (lf 14027366541) (lf 14027366541)) (node (lf 974931) (lf 12349259798) (lf 974931) (lf 974931))) (node (node (lf 1261025489527668744) (lf 864790093830291508) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 7010591510958326464662) (lf 8412526040109193527340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 1103489672657010736) (lf 14430134419) (lf 14430134419)) (node (lf 140204310257855) (lf 114359544709146) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476967587) (lf 1117002667811340360) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405487) (lf 8265042163909842763828) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701911) (lf 7453376393276635529224) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227943) (lf 7453250308979743342630) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 8781650069469870669862) (lf 1335429)) (node (lf 11611185285) (lf 1117012563415990362) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421881) (lf 9371954894725486215220) (lf 106115691421881) (lf 106115691421881)) (node (lf 140202699579599) (lf 6125012663782550487052) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1155085) (lf 3359079) (lf 936853183077679166) (lf 1155085)) (node (lf 103915728511147) (lf 9371909843336049639448) (lf 103915728511147) (lf 103915728511147)) (node (lf 7896134315035445444742) (lf 9371909862027747311674) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108016365720846534) (lf 93468420816916) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 46732801155093) (lf 12483354682) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 14027448519) (lf 9371972926716181774420) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 122055857782806) (lf 2023543) (lf 2023543))) (node (node (lf 10404224882845061103626) (lf 900819990092513334) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622809) (lf 8486367059599694495788) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856248672278) (lf 82472499068936) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178761) (lf 891813892027105312) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 909828291610361904) (lf 4630585349)) (node (lf 12282290339) (lf 94568200896536) (lf 12282290339) (lf 12282290339)) (node (lf 5033746499) (lf 7896071254737473241142) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 7305658327697637818380) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1695889) (lf 3408249) (lf 130855172161606) (lf 1695889)) (node (lf 4228259887) (lf 116559775957036) (lf 4228259887) (lf 4228259887)) (node (lf 12101532530700077023300) (lf 7896161332227578953792) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973761194) (lf 130851816718356) (lf 15973761194) (lf 15973761194))) (node (node (lf 954862087250813060) (lf 14630838362) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 103915996881045) (lf 139652204838996) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085573321) (lf 9371981937213971415130) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783959) (lf 7453232287984164061210) (lf 17114783959) (lf 17114783959))) (node (node (lf 6375596055) (lf 963872580610506763) (lf 6375596055) (lf 6375596055)) (node (lf 855787295844155546) (lf 9371927868729675431980) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 52232909840411) (lf 87970057289736) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7674755349754201849888) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7231862348606289805445) (lf 3178833) (lf 891817192172601406) (lf 7231862348606289805445)) (node (lf 101166882275492) (lf 7379472332187444281368) (lf 101166882275492) (lf 101166882275492)) (node (lf 117111478853827) (lf 9371909859828724056118) (lf 117111478853827) (lf 117111478853827)) (node (lf 1859779) (lf 999900281742016524) (lf 1859779) (lf 1859779))) (node (node (lf 5436088337) (lf 117656804573195) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 125356405981236) (lf 16040452263) (lf 16040452263)) (node (lf 14698537163) (lf 9150611986836148224064) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 738672809240461334) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 837764092583575563) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101717107957927) (lf 126459138850916) (lf 101717107957927) (lf 101717107957927)) (node (lf 5704933443) (lf 1103478675795738646) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 104463939911706) (lf 2007261) (lf 2007261))) (node (node (lf 105563922038928) (lf 981890280943468608) (lf 105563922038928) (lf 105563922038928)) (node (lf 69823350956087) (lf 8264979113515059462196) (lf 69823350956087) (lf 69823350956087)) (node (lf 999919527894007962) (lf 909828288926007304) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 909828290805055524) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205143287027277830) (lf 3539291) (lf 999913478834339920) (lf 9740205143287027277830)) (node (lf 12550791339) (lf 7084387477402337886232) (lf 12550791339) (lf 12550791339)) (node (lf 56630151028807) (lf 8043645209526441345082) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 130851279847436) (lf 1892455) (lf 1892455))) (node (node (lf 5570207763) (lf 981868290710913048) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 109963645616186) (lf 106114751766673) (lf 106114751766673)) (node (lf 114362766885004) (lf 9371972920119112007752) (lf 114362766885004) (lf 114362766885004)) (node (lf 1666396739890462770) (lf 104463671476246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929289) (lf 963869285364187188) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 2007224) (lf 1744981) (lf 1744981)) (node (lf 140204243140798) (lf 10335617050) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013854883) (lf 1008922873824018516) (lf 12013854883) (lf 12013854883)) (node (lf 140200686117039) (lf 9371846808334429126708) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909938767) (lf 111059801817096) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 891813892429758502) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p32902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22cc37f527580c649d293bd20f101d01fe031807ea4eb00f403b527382da035c15e91b4a4e303648efc41505dd46d603191df110e1fec11a8011000e46d28efc0630f4e1f448ef43f18ed20fc2937c7bb106f22a441b526d820206dc04983a506a2067c92a926b8f9a1f7a8dec017016e46f43c35269910e2012932c1b901224992933c1072435214e41d8852a4cb0fb40cf8839110e1f8a931c7b7016d49861d291bf816e46fc0cf525f85aa1bb292ed2430839496e90881cea4b3018c06780a100f2495e90787aea4ab04040a6426b874a09aa929c5610bde1712928c5ef1a8d493e169840ca49b024c135524b87b6105a415c8cf105549264548802a48f0284922c805110e1eca8dbc09701ce0aa48db524391822102920c8870f2146762ae919c8f331e644355129a25218c291fc7210e9d457646a8879919e21e2414d15d1051230646188c08f7b1ef405b523d90ea225446c4865919e219291dc169066548e61888332a2371ff488d82e8a46f07bc8fad1f5235548d607281dea2d3105c8b48828a467462419852318a961bca917c72b0bee1dba916c311066148ae1838432a4530c1c2185227862e0f9c1d5522581ca4692468c8d311a24632911c523019548861718264a43f14bc312521d81c61e4a90dc06d06c6057290cc18b084e03ac0ef520b8622482a90bc26d016e46f43ff521591961ff2909c8bb0fed48463f4920f91761e8a8fec06723f9483603280b723a6054a905c33104020eaa453c8d310511e363fb878d114e1b3a904c28b04d9481e1c7840aa3ff46243a747ada3fe1eb2902c287240709b4900c7ff23ff47641754185809a06128fec03b00ed462e8c5874ea3f703748f051f9919a1eb28fbc09300ce07bc8f391f584da1fd48f9c8cd0ffd47c603391e6a39f025c07480aa8fe7034c14982ea8f27025c02580aa8f0b1fcc3fd87850f261e7c42891ce8f731ee405b484d816e1ed43dc87850f1a1e7c42691cfa39e01ea8f7c8bb109947b63fd888710a147ae40982eaa3d3149c31451e783de08da8f2c42703bd478e21f859b0921478605b87b50f0a202c17551df80ee00140a651dd81420ba48edc7ad23b3233440651d7813a147406551d5a3a602da8e8d1d1016d1f3645d87cca3a71f3445d87b8a3a31eec889814c90271e4c40951cf801212328d2c09723491f2646587c88f1301943c451cd80ca00f406b816d234f01dc05b91a70f3d472e20982eea39322a43f051b1a3621fca8e3c1b70299471616e837ca387232c3f951c1919a1f72424c8cb109146fe3ee91bd919a1eda8ddc429081946e63f281d08f13040405b87b50f6e1ee43c287890f1a1f943ee87cd03a206842f7814ea36f015405547f9820e05723e7c7cf11521fe28dac14d00ee46ce3e491b191961e7a3e1c8cd0f8546be3c987faa35b1fec05b87930f7906ae04c81aaa35707bc11a51a985d202dc40591a791961ed28d2c0530155468e876874c835b02640d651a1a1ea1bb28cfc52b0c5143c639090f0a2ab1b6c3be48278e36119c2f5858a8f371e6c4134201a2aa20a20ffc1ff04021c528cec583233721ac3a887998f32231a8ccd1610f3b1e744685197860e1bd28cac0850329464e0ac837ca3231c8c357874ca31f21ac1888799103a0cca8c6c7210edd450e8a18828a3170ccc8c4c8bf102f233c40b5187917e1d428bdc71d22f51e5e46087971082105a437c86f0f3b1e7445e8750a30b1bcc8c1c2e3082d46063c2885f0a6d45fe2ad8582a2fb1cbc240859ca2f70c641a15179881a45de0648626a2eb1cec89f517382360cca8b8c799112618c23abc7170ead45be37e8332a2db1c843a8516b83f200d28b4c79d1079459e318855b111e45964338582a2c7224c3cc884308314586396876ea2bf072c20c515d8f3a20f420c515b907a208646988208eb31c5c1cf8758a2b318bc43288cf1119206640c84190f2e21028abc8d122ab234c40a5153861e0cca8a8c08909a9453e38d831b02620d0a8a6c5e50ec9452e24090bea29305241ab48b5916a1bfa8a3c54f0de5219e46188668faf1e643eb487791a621da8a2c8772287234c45e51418aae192289fc7170ea944f63cb882506ad44ee469886ea273230c40c513786160bde17b80caa26b1ccc899c1490b3d44c616c8282a25f17ac23884fca25b179427384fca25718bc894c8c11186223a33bc7190ced449e2ad8580a24b07dc1508282a2470fe41de5121820e04d288fce07096237e288ec2eb0fe6446e465880aa2330f241e04833919620ca88bc3cd0ec9445605f81e0830b01ac07581850115444e45487ce83f70f1c18d834083f307e40fd8714a22301c4292849ea21f0cf409a510d81d605fc0ef510b8dda1bd416a91098a5e032a883c5e90a014416384870f0b691d6e39b875aa20703ac0bf81e0a203041c09b50ff8bd2141287ec0bb03c91d7638b875c8b731c5c39a87588b6716e438585b28c7f18fc3b250fb8c721d9287cc71d044a19f287bc5b50b661d0c87ac51f00e2131422384a0a1e701ac07784cb011507f60fe82829133233c44c45538bd21d9229fc53f0aa6032a878c74f21df1db4876c8bd21d7234c46850e98e4a1d42873c117035143963938750a1c715bc2b88034a1c31d4486fc6f90661437618b83d50751436e0fe82d7048d43662f790d78ac2170a86ac481097d) (ReplayFast.packedGroup 6 0x7bc1d282710ffe23344068d9524e23a3a242c16f0fba073a11bc093057e02dc3fe823703de12140b3818102f21e8c45d880104e20e947ac47a38f46377c75387b781b247f2242c06d02ba00740728097015607840ef85e9079a1d9438186c2846f02dc3fe8dcb1e7e08dc0c09000846f0394036815d23ea007406c8d6f01ca08dc0f58fd301ca025c05581e1055a154a11bc01d074a024c15f809704e21ffc46680ab101a4a7205bc7fd046e3d4c7fd9023012206e41d282c903de09c440288870fc602dc72a84850f263e640689205051a3f6c12c903e8f2701b40bf815c890b024407c819e816f408c164809103de0e9413887ff119a1edc40088bb0fee06e488d8f99207e012c071806700da060c04591e720aa1a1482584c9209e037c05b850d20a616ac0b142378ffa0afc77691d91e9612147ca8415046e409c0c1806d0ff2393474e80411f2a3d2c06e809123ba0a4c12c8fd6846f3e5420a8f4b03720afc813818304b208dc083804b01c61e4c09a83cf055d08de025806d030609647eb81e92072038c0458f9501ba3d2c0488e9d01fa011c9598236890b06e404882bf00da03ac0bf815d003a03e4083808b223639348138e9d0082034c07582591fae40e40f4829323ea08de03382e92352203c45d878b0fe21fdc00b8213046e12143379033098e40c23aac7390ea9476615f809303de476490192371c4e3cc4144927984da1ffc466880d05d948de0f782bf246e396c92ac0d30512481291bc1ef246e0a2414382591c7148de15f8093074a09c43ff88cd101a0bb471780d3240b024c1d28271100a221c3d98f19000a0282176c2bf05d9480e9028f5903de024c15f82591e6e0a1c901826ca40b07bc04982bf074a09c407181ef0f260a1490187ff119a203415f8fa105db037417652038ffe2334406880111761fdc02580e300ce0afc0368183011608dc90180e101ba3efc7e284c90d0a3ed2901c2bf05d547660f78093057e01b4075817f02ba03e488d91d91c4e034c144826d0ffe233440682e923eb104c0ef51d983de0afc78c51ab85120a1c71c4f19812606e41d28f18a23703ac8868793079a4ad42184eed857e3fdc79f83a51dda3e3c20a80dd074a0afc88d90008fbb024c3f587e71152233440187dd2511446e04982591fa607ac143911b04e140268ec87fe9ddb024c036817f02ba041c74c8eed1c82034c144804104df491c1374eed81d635bc88691030f263b961e685528ffb1ff47729009208a40b48308f5d1dda3e9c04891f501ba46aa8fac28704b23f828d5c1ef057a480a776c0911dda398415e809103de0a2413687ff119a203491b4eed81d60af4035804b20c209640c58eed1fc2022c84d80e1050e425c8fb84c90d0a4242776c1ef057a09649028fe09dcb3b947a98ffb20463bb404881b9074a040416481ef1e3346ac1384ee5857e3c6477291f51dd239341a892551fae0964813525581a6019c0f48293223a08d28fac2bf012607bc8fa8ec91c360e9413887ff119a2034144923781a60baa8fac35103de024c03382bf246e389c14491f4a46f0d440f7809300ce0afc1d292ce9dcb0afc7fb8f3f1dca390404981b9074a0404144920984de46ae40288870fc6067a78cd017206e0afc78c8ec906a207bc049806723561fdc45d880104da0a1c79b82591eb13c660f7809300ce0afc1d2827110021ffc45d88cd0fee203490480e101ba4a9c0f780670096038c15f806b1dea3c54769818b01163c6426482370d0a3c2a904c2bf01c649e43c9485f8372019c1a8925485db105417647fda46e42623dac79f11961ff49044539a56e143431687b51196217c29c5237a46e405a8efc7a31176203c8ef48cf919e48340a986030fa220e41f948cf8c0217fc46783f2a46f48dc96383511e2d4b1e164806725a236ac7a98f4b1d92036404981ef037a49cc8d591b51e621fdc0b588bb1d122004912828504d948de9669237202e0d449638ec8a46f4b3491b92cd25a2405a253c071094d4b461648067012240dc1d281ef259f09c440088bb0fee46aa966d009208a3d748168de91cc20af404881ef01b20a2490152379e7e3d4c7138f4b00ce0b240478289246d4b2e3128627259315cc2ee52498daa1e023f0d2490fc14b1e04882c906a23bb46ce8ee91c3603641d281ef051248041384839910e20e2962c76308614b0e80083511de9217641d885ca583151c27e47db91961f6a920c08f01a60a4c02180a08ff7005c92087faa57f03ec0b4814ca57b12642db50f380a243ca95dc067046d4ae629086f2a56f038428680b6a56b096415747bb8f7602da959c2850f2549b6033926ca56303d428f80caa55f03d4956c52101954aae57383df15f91f1e45487c6a553154437a52a786a246aa952c8490f3d460605b91810f694a8e17a80caa54306040ef529f871e0de294ec28505d14a6e16191aaa533212c42cc8cd10b14a5e04d82cf01954a5618180caa52703c40f051d3816e474c0a752918a661bd2947c54b0de94a362908628a5170d448da528984e200440cf5287a41e20021b8c37104c9213606c85170d0a2132942c0e70de94a0e2a780ca8f7f1efc05b5281816e1ed4465879f00f549fe031816d029d49f61ea81ce909b12d4031884ca4f71ed405b5279850a0baa8d6d1ad046d49be0c38136919f49bc05b48b3919e)) (q (ReplayFast.packedGroup 6 0x38e4136804910021fc4109866f1ced13260f791f723fa363a059c04502ce405c15d87b31b76038c025808b0952477405980e11f7e43cc2648faf1f8a3ed421d86851d4247c23d9c045016e44c43d98ddf01ca059c8f252018816102439f88a985c21dea3d9c0e101ca02dc0b3804b01161ecc2a388a8a3cf432434290b6a26344c46ff48a984b241e2022c0b7008a034c4548e2f1b1e034c90c8e5a915301144548fc0a39b0a1405548a9915237fa6fbc63f03c9371631e81e49afb147c25348a9816e03843d98259239a41e427c8d7c8f67486412f4045a02e07bc6e2804523fa38ba022c1ef00ce0aec04991f71b1e0a24454826d0cfe200493487cd24261ecc11a834b23ce1f8c6ce81b70202053c3de85950912141c6fb84a70872111c3c880451be1479e6c791e71b2947de8fb825903de396c8fec289224947de0f791f5a35644928f3c0410141478e08688269b8b405c6e291dd1b75477e2a386f4a3bb47647c382591f4147660f782bb050e3f4a6e2d017226237128e6c05501ca471e15680aa9b8b03948978285050e371402a80aaa29f1de4170840ea263453c8984d7d9afa1d92088c02f02220d0c11551ad9d321f3c72a51a985c2032a8a7c285243944c680b912f83de449615d8fd2a23721d445847b1820206bc3d787ab0f621f343ed87eb029a067c0e7834b0746104c2045111a41e01da873c1af00761fe286dc44708f14156029813f026a02ac01780e9225e08aa829c1eb007a09b49438076a09f010c0f580a1248a09b2825c845083141162f481e4a06311342258714a04706ec423500180ee46cc72a4ffb8e7e18543bd4ff7904220527edc2bb050e07ac7e9d20104d93e663f888009f1f224c31748cd81a6010c14988cc9e331e848fc829701413bb606982bd03d20a4c11a91c310160ba4209910c8f5b1eb405040b7a02e02dc1a58f191dd93cfe0b68e549e3340dc80b8f19016d20d613891f310693c6684c834b03de0af474c87f523e609c41d28f72917703f445d4eeda08a3d4c811837f858a0e940f782711002484c11a437786ee1c341bf423b84763a868f6848c8a73038429c48cf8382233a3c4c1bb0f11234e1629204919b023c8ee48cb80ce46b2426c2bd10991e160348784918706c48e648bb858a3c62135c09304d522e628991e2916f023c92c48b583624afa457c071256122b60d8927e915706c493948a9858647da03dc06300f501de031807680fb018c03e407980c601e20cfc091033d08d6033823484db024c13641a1812206820d1c09103451236034848c8143023c05044dd812a1372245c069091512460348490891f01a4247423980ce08e211ec067047908ee033823a82a701940a9414f80ca053a0a8c06502a10536032814c89b7025426d40a3811e028a138c09304e11d5638b87549143230c45a489591862282439c8c310e5209646188248f1722ec3c547f191761fc23e2c8bb0f89211e465927a8f07232c3c14845908e2112418c8471061207e423881e8fb3211c3ec4893912a224a43ec89510f921d644a887490d722544354857912a215a451c8af114521564578854913722bc44d479591a61e5244fc8d3113d20ee41d88ac914b20ec452488990762222443c8871155221645488848fd722a43f54787919a1e1a3f7c8cd0fdd1bfe45c86fe916322dc37f479591621bfa00bc795002d1e463c880168f1f1e3c00b478b8f16005a3c3c787002d1e0e3c180168ff3035c03187f887db0e940dc82c507d93a66033929a9cab040403291c68fef06bc3fb4dcb878e453a6b7c09b22611d6e38b875a900b026c89246798e3219e21a2c71d06890d1e38e8346848f01bc123428381360a0a0fec09b03f9163638d858c894301c4250416380da058a0b2c06d02c9022e035808a8157025c055416180da05820afc06d02bd19f638c867c8cf71c6433d45938e36164a2c7c71b0b1d162e38d858a8b231c6c2c843438e3a0d0a1a4c71d06910d0638e83408fff026487341a9813206a20d3c099034d128e03884a2894b01c4252449f80e2127a3fec17d24cd1ed639b913e83f71c740fd47a3889e4442137c06f21b508de1709222816f02dc84c415d81ba07bc04882bd02de1ed48fe40b78ffa02dc11b9051057e05741378f3f1c4e3d2c798808f051207bc93c426f84de1e8c81b47f9a4b601da3d1c091057e0e940f782710ffe233440687a301b239d414482ea8f470afc92a8d8e84df024415f8ff71b9639041d280d900720a24137415da06e1f8c15f809302ba3a2479f8dab1c4e00ec0f780d90512491c136415d81261f8c15f806d03720e943fc81ef04e2200445d880502ba059c0c087a2900b0afc0f780f91e311fe60498e411d320a2407e92088fc701b40bc87f8846f1ff411b8f531ff6408c04881b9074a0b240f78271100a221c3f1903f0fee3a840be87f71d42206e083880980da05723fbc09101fa067a11bc237206d1f7632f8034890b206c4578808846f02dc3fe82370fba12143fb8dab1e6235bc744817d1eb11fde0f78093057e0e943fb82710ffe23344068eed02fa39547d04eed9d1e395614582ec890b0afc6e58f3f1f1e03640dc83a5082a121474c817d20011f7603690170fba36ac7988d6f0ff23a226b7c0d9057e05bc8ef91fc8fbb01b43fb87f90fb91fde15f81ef01fa3c623eec2bf0126) (ReplayFast.packedGroup 6 0x19c40091f3241e484c931807700fe47c4283803f007212a423f867f1cd239cc73548f5808a405c46988f505860aa409191a51d55048e16181ef0126019c07e803b00ee47f43cf87a1074e470c3c187c31d3247c4327873123da048a47ac2c303de024c03383a504e220048f991b7241e484c931927500ee01fc8f88507007e12a423f867f1fca39cc7f348bb91763a9a241c2c303de120c77e83a504e22004907927500ee3b6c01c88f489070b0c90d91b506a2418408084831b2b09547f04483858646d41a881ef0126019c01e92750f3e1f248e188470f06053c8f8850708721654241867f094e424247ad1b71c350aa614282a920a63f82469d017008a234c6ca88f49b3b1ba43bd4d95858607bc6f480ed01e203d46dd8dfd035e38046ce8ddf0ffa47946ca83a301fa47f2700c1af05a60b0c0f7809300ce04048fe83a3235a1024206834b1caa444c3dd850f1c0146b62128dde9bd30b0c0f78de9235a36746ef84250ffa47946ca83a304e2200c8e487f7254236ea8d6cddf084a04040db82d3058607bc8fe83a3235a10226f4d2031bd146e63e491b8a4e3194c33b51e585a610941b18408a2631b54360478d8f1a47c26f4d13124e5363e0d781b71da5234e80b82c303de011446980ed01ce03c46d58de91b1e48241d291fd23ca00143d580a291a7011446988f591ea36aa92cc42f1eb123d612d8f5891a7405c0f7804511ea480c6f4829111a5480e16180b704ae096c7ef48f5808a405c16181ef0126019c90188f5241249c46f48d8f074a4962938d27124e7096c72d5271a4120b0c0f7809300ce4874142826d23e6498c03580970a0e032a47ad203202e0b0c0f7809300ce23d46f48d8f074a06e492cc09704e220048f987cd24c6217c2838d9d1deb01b406548f5a02e0b0c0f7809300ce01140358ef51cc20e940dc8271100247cc3e6926310be141c70d817f221a032c47a842d077d3bd616181ef243a0a1413688010f9a0be4886825b20c2217c77a521b837206dc77e5209837206bc7d3520590021f3442f5203808a0b5436051f7819e47d601c807687db104c21783ed06961f8c96151ed851e414a8f2c3a5058a1f6c90a91d9002209c28ecc3a50372067a8e6c40f06420f028e5c2d3255d3e660f5826d1f32084a898c2fd243944be09b813f02160d02884c6590d8541562b58826a07f10ec24540b38dae032a022c0b3008a40fa11bc06d046d413e1a58e989fe347e43f34045816601148134fefa06211e21bac37506da1c527f5c52b24093f4e17091089e33194c361448fa3da123a3d9c7c50f5d011605980451eb11eb690881d0851714ac24f4045a02e0a2c02240b38166414205bc28d209d02ce05980b7202e1ecc3d692031c9a3c640b7816d1d3a1ff47744f198072037478c80769d6f0c441d447ad81ba3adc7268dd104b21eb40218fd68f5b0af412c8fd705261eb275bceb71bfd3ebe2f5858c9cef39ac3428e769d6f07bc06e825923e91ece80b80b31d6e3d2c71381ef0f653ade0229036816702cc8284eb38a3e127a702c331102e20fc20b423d8f9e08f229cc14f02bb444c3c740b3a06e057407480b285170a2c897415d8166039480b927b016e38140ae8dab1ee214e474487fd1d9205b47598f748a7307bc15d816f0f6e1e7c90a925882bb02cc0728e05202e02dc8ec815d02ce431475990c882bb05743fe85390da305b478b453982ba3ebc8978fd3050a1ff402981af019a02f403382bb012614e475b8edb1fde22ac1a592730ece1de43688ff09fa744bc1428faf1fd63ade19e905482bb057493f8eb71d67033405e82bb097a01fc3cf91cb0f4d38160228f308167479480b81ef24f644c406e80b31b56381474480531fa502ce8f2913102ce405c8ec927100a60154059415d82ba3aca898c167202e49ec0228dab1e623ebc0c38f37226201548e651e5a02e49ec05b91e5241235946d58e051d121ff4764816d1f5e47dc79b4e0583de0aec0b787b71f5e1e7c79b921500aa3812904d1e5202e02dc8ec9209003a014c02a921b016605bc0b68e84a4e307bc938527f82de3ad275bc15d1d6d48268e69208a3cb02dc02291e51e6149ee82890371ee601cc8ec5279805e08aa897c0dd225d449606e9124a4e7104420783c507820c6c1948134a3b3405c8ec8044a4e303747e95267829e49ac0d046d18a1e1ef444386d09c0b47341364e018a1a38143bc8e00a35b0d2c1b191ad1b39472e40991cb243122a64548408a3b337fc12c91d91fd94966145826c8f8f04943e3878ea4ab1b0c32986610455476606e91d8a48f111c2535245830e077a91bc0770072396a90cc1ef2386485411a827106960e8c204520981b244ba902c5ab094d44c60f782bb04da20049079130808b405c022920381b20a2c8974fd3857602ac1428fd2a3fb067c3f08270a3ef0cf402a9055027e0ab48eec5eb0ec907e60fc822aa35714b4739c4470941048e0918e73024944c63db8eb49f5f036415d828720a53a5638e8717074102ce0f780670576024c05982871d2a03f43db803b0f3e1e848e192150f061f0c11a91f104e2193c09181250e620e9c739d22d0abe13263ca8814816703640f782bb20a609b474a8801241e1eda022d017008a02cc26447b38512034c89244c982ce132407080d31b1e39cc8798e691cb607bc15d82592356))) (q (q (ReplayFast.packedGroup 6 0x19da2e3c5f30b8d3ad604484d69d57459443d4ea785b21032750c88d111e219446085830dee1d42747c1cb0c6d3a1674283329d13195c32a80349d0b1be43a84e738a6618da734c7190ec939862a586ec9cb70bcc94a4e4d8386190a71cc3c90ec938be37080ca9c371c943a88e01a48610626fbc8c121c937a62a586409bbf1b543be4dd184f61afa6e2c6530cf136ee13d83ba9b2b0c441d74d8f85f210c26bed25310f635ce46087509acb14842ab80ca90a315742e4400d80ce21448f791af0f72003495d48bb812e039406548af8ec613f241ac5e50bb91fe641a81b70ff120d641a8ec5037e3d8241ac1bd0372070476647fd81e637123fcc1bb03723c02246c48d0fe34a9403d47dd81e64ab23e1c6590d791bfe82684af20911b4604c86170c22032c01181a88c3318642b985d68d33043c0d3455f81423fc40e8447f882a06cc3fc447d837a0d440a644398212069a216c1a70356045c2eb437fa3d61f42022c045206d02de3cf807a80fb18fc0f140459ee601f480b847f008a02da138c6610fb902de1bf80b704e21ff483d437f86fe02da1f6c6950d321c521bfc16704e2041c404834b06fe4262138c6d11f8102de75a816f1f81011603e8167008a02dc92c83a6816f011403e9017085a03c40b380b701e20fb416181ef085e09c4830442d81e2059c05b842d20c207bc45d442d885e03c41f6c16703bd0e9e07881de84e30e9441a83ec819b185432040b78852077a058c45308a21c52057c093058a4982056c5e909f901f60229017016e033405880ad1ae602bc6e880d701b6033c7ca90351c9a10b47a5807d1fae0954813407d9d3a00ec04b81e904e20b4c4579033207212d4342807d23624aea138c1e9205a09c477483a7204d09c61a8885f0f9e08d2091cea1257502be0228123015b02dc05780b1019a405c022847f01ae036c06780ad1aca3cc47b88e2704e23a24216d22509f20aac2168df684e3025c01d827105a610a445792191ed21e7c03e84b51ee909c67ae82711d920e9c7ac427186a203ec74c87cf029902b605b847f019e39d405b847f01b6035c05880cd202e0114056827108723efc7d082551f0e00f423e44398852491483d4271815a02dc23f80db01ae405c0f780b1019a011421c8fa7074a09c440087cd0fe2217c76981071f4205f402991b7015604d47c38285065a00f4108443983de489414282ab04da20043e692131d320d2c3f184390abe4b0c830455f885e061c0f18e950c7d10e684b885f1e2902b605b847f202e011405680db01ae02c421c8e8f1f7e3e8401d847d85a610947e2847d012e12d44578fb488fb1f0c03e443981b602c4066843920f201cc21482d3012e03340ef81e5032614ec77a4439812e431416988af0852077c21482d303de0e3c20483a304e2200490991e723e102b605b847f01b6035c80b81ef015a02c4033855f1f4e3a3c7df83a501fa00ec1388801241e484c3c5843900fa47c4254847d0cfe234c7da455f816e11fc06d80ad0162033480b80450abe1bfc75380fd007635f4830442d885a1d926bec1ef00ce0e941388801241e484c3c5807d23e210e4254847d0cfe234c83646ff819a0e9c06680b101b6157c05686ff01fa00ec6c78efd1b2a07bc05680af0162019c84d8dbb0042015c84684bb00fa1e7c3e491c30f06053c8f8843b0b2a19fc6be90909b7702c406680ab050a13dc7cc866f2119363e0f78067074a09c4400920f0f9a484c3c5807d10be47c421c84a908fa19fc78588d38a3e128237fceab24da3a122afc1ef212e0e9413888010f9a217c78a83a720f111fe23f8044891f15ac2c5447f9bfe096c83d43e58c2e367205bc0b7206d0a460f49275236208d211cc48f0471066e18c83408247096c81340b7a02e011446980b702463d6421282551e6e0b4c16187c324e9048e09181bb035e0b4c16181ef0126019c1f282911b1e38bc7e1803900ee1e7c8e192151d3247c4138834b0cfe0e8c0cd84110f061de421c8fc70d163fac7da429187ca0a4416982c3085236ea1f2c29102460f940d782d3058649d43cf921908523e82148c2d30586109490c879f24ea157a091c12303de0b0c23f826d0dfe0a4472d4dbba4321e7c91b46ff85a6109412a82c30dfe1f0e90c879e8dff49d403b80391c71048e16186ff0f3e07bc90a826d050a1f0c47a81231d4d23d607391a48f871bfc3cf91c31d320d2c16181ef242a09c41d182d3084a102237fd27507ca157e12a8fec87cb46dc7ef40b791a6405c02280b71eba157c37f87c307ca1e7a3e1d1f51c4d1bfe46980b7008a405c2af8e27058607bc23f826d051a3cdc12a8f588abf3d742af83e50f3e49d48db8f3687cb0b0c0f791c3242a3a641f282708abf3d742af8f311eb20b0c0f786ff0f3e1e948e192150fd63a6493e82708dff49d412a8f368abf3d640738f5d05864a2c1d38ec885531cfc30a877e816f234c80b80450552039c078855f1cc20b0c05b8fe104aa41822afd209058607bc1d2847f04e1120e0be8134874f10bc95042a991a6405c0228483028223d40dc8dbb0372482416181ef0126019c15492251d5603f401d80770f3e1e848e192150f061f0c74c91f104e2193c39883a7024a157c37f879b06ad23d680b88d3058607bc47a847f04e20e946ddce610a0f00e403b87a123f2028a23fc2c30126) (ReplayFast.packedGroup 6 0x1c2464e8d80da01ac746537f828e050c8de537d8f3e2124245537b896641ca9bcc11f0b0d4dde038806d09663c340b68fb8a6d30e7c3ae4e05861e3812707c07100d6383c3458df8a1a74da4869913ea6d7031c038806d0c4e4dac312537580de01b40358dcd1dce05b47c8537380e201b49b8c56b0b6d434e063873921a54da69b4839d00de40640368f1f26de4da406280bb26e2079c7e6816d072223c41a890a126da103a9b8c39f26d14dbe0358e0aa6db1cd489f5369a6d2420a9b5c5730b6d4da60638757259e434e39a86269d1b3a0c7468d9300da01ac6ccc1691b313a360368e8300d636d2741ce8d02da05bc7414e8d9d1a05ac76850c382da3e9280fc0bb03c14076861901d202a1a0480f50c3a1a6430434190c2a1a71a1434590d2a6cf01c483953658ede4d8e7c788d8a6c30f7c8b0935f882e4d7642288daa6b7205c19949f184120b8c13049d993e223e40e589d8a6b301c403786db0d4d24ce49988e8a6af224c31a535580de01b4201832107014d4e01f84af116d4d46037806d06320df29a7c39f0b71446e397911b22f94d36037806d07fa0dda9a5c11f22fd00263d2884f0966122c0048078801b0af400648cb857a232a3c2c78525754d268ad8418a68f1c3c3898206a68b07a416592baa687012c071808aa6830084013802d0066438c2c7533f8a5a128299ec6590d89174e3a0877c835b174c0d6485b89ba1b3c443885aa67706dc0808152a67301940df87bc8c330394055417982f2057a26fc5e509be1862933c1b7020205a4933478d8d161e3299bc47700b219ea986c1cb0d2b38043a9436d8c2a3fec1548f6925ae4c3432087e306da15ac38d85b10b1643d434a8714a66b2b7c529811f16714cce036806b03b6063a499c911023e24ca998c3c50ec94cbe36d932d8e7a1dea995c7230e994ca62b593278e8e1c52992c7470b694ba637b86f925d14c8e3a083fd0efd4c862738502a63f194433b531d8e8e16c298dc31f02560d1a98cc5f30b854c5e1cb808903254c561ef8418a213027404d9108a62744ec2cf5311813a026c38486c2a2ab1cf48aa4a338d8e28ca724c2931c91243e96d890ea61f10fc8de52f18bd24bc2986c56b0c2a1cfc2da53018112065278cc09d01363c6404b802d00364c02985c8b110d61602984c6d30ddd4c1e04e809b1e314bbe2f092eea60b22fc40b9238a6074b6c494890ea603140c280854508f14bfe19992fd903e23243a852fb9d4218c295ec74325794be6199881f25ef232487252db813a026c96d52f587ce43c2979c8bf102e48b2978c09d012e152c28052ef813a026430885daa5db15742c152e1813a02642f192e0a2931ccc8a452eb8aba047c974c58325cf0ccc972c81f10d94b8e04b809b05654b862b685dca5bf025c04d82b49237246c014880902ca4b7c1cf8958a5bf4b3c4ac49b1873e4b3a494c3cd1251267696f89b107b6267296fc3d507ce27a296dcf190d8e253a494c097013624a2969c09d013644c2494c2f90565246e49192d312361c9c18b814112520f5496d513da27a235a96cd2d906ad4b4e491891b005220240a0839b25be0f4c96952df862e4b7639392db86ae1d4496cc79b11913d7638e8f5ca5af185432152d58be61712969c09b01323d6c81483a520c54b463cc8582a59f1ce43ab52cd9142235a8f2c3cd23c94b1e36a86f2938b17cc4e252c3a3660532101c203040a1c5295fc09305761ef295bc06703d21e0a95ac10123a54ace04a8513108d4ac616481c10f714ab60968348a54f1ca43b652a581e2032a950c52d09494a76167829d253707dc141528985a610a420450e1883220fc420881711824382027c04f0115234646888bca50f1abc868901b0d1642f293fc5750b52114c38a4ee380da3b8a93ed27b019602641e04f139c02439200bc85d002d3b8e03885b286b73c4478986831dc50d4e1a986f906b5201e41d8806833f06dc080819ea4af44443d740a1a4ae028293dc09b05b2032a939c0d900ed49b621e87870f41474e03291d2a4c303ec92cc1b7033e49ac0a7524d80ba00d2922c615081548de32d921b8e8a1c5217fc2ff079a029c159500985760ba4804924ca43314ac25250538a4a414a8eac1b123aa0542904c3b905b21022901c3b91add47f6317888d111e219446085870b0612b437b874ca3eb44e4420519987ce46628f6d0eb0ed547ae44988d8a3cf219c46b51e585f210da8dbc39d0eb946d610e8340a363179c3b251ad8bce162a8b2c73b0ead4316390919c827f15cc2ec4139827e007409c509b8ca6425e2348676a1230f4c917508d88b2160283cc70f0ced41b62b68826a0c30b642075053889e128281cc2211b8940d638b8764a06708246e2502da27e1c2433c50278be618c27f8c5e30ada16327f5c31b0781172e30085ca9fcf156c43285809fcb15b42c84fe187b60eb27c3c5e50e42194c27385d71f0e1af27efc6c90ed53f1e0ac87470b753f0e3a3837a9f7f0c1c3774fb58ad6163a7d3c5f70c613e86078910b0c813e6604481969f2b15443244f878d923dd62f6876a9ee30c3c1ef83569ed3179c7b0c56b0b193d761e587649eb30c641a24f3788e219ea78ac82d227248e2785c74702b20dea77ec27b22313bd632986bc9dd30f4c1de4edb8bca139c2eb4ed3911a18ba766c74702b216d2762c65308da)) (q (ReplayFast.packedGroup 6 0x158c222911a9c1f02ec00c91c70176006493182fd015522e606b81d090af024c0f787868147034405147df8e8e0e023e2cee314211eb609287c50fbd0ece01183b3034d1a9e387859089831d3442b84c08a0f0d44455410382da1eb403b40758c1222243e94011857a036425a80611fd21ee40b3807523de040c2488011046248321d8c1e9046907ce3cc8752801b0ec40f9800d00e201ac6f1907109ea12bc83443b1801a17a40f9800d09ea0ec4038806b1b2e3ac42578eae876300340f984f90bd613d41d885ed1dc601b4035939d1196059c28389390b36367c2578f068a0f01c40358df91f7239b406b850683e700341d885ed00e2008c00c928b03e61a9c9ce84db272642e47dc84b926ee18b485389010b124ea2353c0230032191c2f3926e801b18e400683b10d4e383c45c50d18a2e01840df859b11be3fa606c82bd108e474c3cf800500ed383e037806d00d6018401180191c1e12d49dd8ebd20b6406c79084ed09ee036415e81bf219239f4959803904c21e7c19e807702ce04d2707c07100de01b4030802300323ac48268f0d20264ee406c81bf057a13b427b90b71cda025428992b3007247843cf829300ee3fa40b3910e91734e84006c6a7076201c4037806d00d601846eb8df91b3e373428b81bf1c1a12b43428df309da13dc6ff8d911172034c00646a780d61a9c6cb86a7274d07ce03881f311874e4475846a787621a9c31c80711c1e4e7c2f68ee300e201bc0368255274a1bac35188c3096a406c79090d10b361a2c50748c380e201bc03693b909da3fa47dc8f0d202642fc85b851b0596230a707c07100d61bac6fc806f00e21a8c2f68ee300da01ac6cf8dcd1c1e166c507528b80e24e5c83884b320f9136e20f84da8d4f12a4038876514624d549dd8d868c73136c20f93c289b701c4035911f1c19107e25984b521950ec635384db25fa18e425984b50bd20ec486584a9095e17a49de84b500e21d949e5841f273d1e360118019079e04d220fc06f00da09547fa8fcf20363c8401e80d702da01dc3cf91c30dd64344345934487634bf431c84b30d4e136c9e283b120fa4e9432443b18d4e136c97e8639278a4f2c32184b5018a01c4037806d273e3f3c80d8f2120b6035c0b681b111560af4945834b21464e1c20f84090ef20ec4868903d0a321e329e5c63d274a420a982d30523214f1625484af0eca4ef65188d848c731a9c26d863900e241c46c393bc8c73136c97e93c500e201bc03686390c7a41c478690131f72361c06b816d036242f43b293cb209a0af4455928b0696424c20f914f0ddd4f2e03882551fd200f4038806f202601dc3cf91c30dd642fc3419344a7930b0c8f853c784d24372800c03920014f1603890baa78701c49d953c1837a4a2a97ec4db0d4e4bf49cb806b1aa24ef62f493bca77f234491f53bd8c921d949d2c1870046006419d8134a72f01ac6f1526380de498a406c7ef10194d560358d50a5fb152c26d51ed8e4e47fc8a94a31804e006438d871908f128ae3a0935493ff4bf491c44dba72e28c426d89ff096612d451593ad144d28ae037868d203527fe26d8a3121a628ac03589ff144e1abc70649ff818e4ebc9b793590c4d1a368698a2b09021a343458a0d0e9a4e2445e91ed145d136e9cb806b277a136c6f984ad1c19136e51890d3145627fc03593bd1c164e5c038845909b6447c9d244db80d613b46ff806f00d6373470684db0d0a289a9deca3121a628ac9cb84af096a27fc9d2d3a50ea54eee25a84af21654ee685384bb21794e5e51890d3145601c485e93970d5e289a9dbc8bf276b205c8a953b3a17212f485e53a5917e21942c346a78d4e4e940f9539189663ae20f9c06b1b2d07c60f981f10f294e3e3a6879511794756035806d0386063a518c62b23aa01c40358a311bf147f601180191eba04d2518d1d52722434c037806b1c0e382c6e6938f095a1a146f984ed1bfe136c51c91fd146211c4501538fa3aa4e3a9d8c6510cf128c635786b114614dfe38787090b6d498e03582609197008c00c813690af215c4634103857a018493187bd11961e1c8d7868d0d12040c08282350f2a4dfc45e874d1211230e04a88c2a7570b2494551d5a72247549d593ad272d4ebe3a19372a75b12bc85990cb219e13b426d90c8a75712d49cbc0c700e242ec9ac86270e864daa8ead3a727424e4403891d5272e4eac9ce8fb8a757035c25d807100da3c3485390b902da13dc2838e6ca7530e5c09e51d5895e12d485984b5274e4e848ea8fcf273b061c80f51d5a1a64e8425a80c72722432c27b8e7d019e13b48648511012a13d46c6806f2036433c0368f2100c205b49ce84810d16475486890a30ef21d94313936b0e8e4e1a9ced39d14714e9e35393a5896a3af29d1c817066d136e21f8511018e19fc9ac86270c4a16542de84db09211a9e0388eb08d471a9c38486a2a74301c49cfd071096a42129ced12b0ea54e6e0b68e86a7331c843b5539589ce1af29c8d395097a4e449cb51d586a20b248ea539780e242f29cad391272701ac0388df8a72312cc258938f80d638329acc73d26b14a66894875289b74a6426d538d87b646329c5c43f09b54ad60db92b4a70f03149c353898e7e4dca9c3c41f081d4e1640b8330a7074c143a9538182d218c23d9c0bb02ce079c746448d81461ecc0924007802a) (q (ReplayFast.packedGroup 6 0x22fc40b886522dd4f069198752a77b20648a9429d84ca0a741314d058be617dc68253bb823e29629dcc2fd0de54ede9d188bea767157498c4d958aba4c643908d94a75b16042ce84ab0c5d37362bb87148b4b37342d253a987a64efa9d3c11f148d4e962f993bea743454c9cfd1f5083945162f993609b2b45143a742019b2a080491648d191a21d429cec45d224d4e5e17c82b6a72715143205391a76e43929c7c475045219ea9c3c3010de54dde17e91dea6ab047c52853458d0a2832999c38b06ed4ca60068978a643088433e52fd844219e2958c00d125927ae00689eaa51702240c752878e6a1dfa939c109027949be17e86f4a4b30bec15b52578a1a47828b7d16f0b054836390872717b1216e6b3862d1b15145628a885aa3331cb48cc455f81a2157a057c1b9015d044608381109297035c4a5400981b600228f8c5731d9947be07082eea38f019c95851b9a7764ee28d1c5e52641467e38d9328a2470b4c952511f820249622e5c5610b95439e0b790e684d70b1413548b7807222da051c04101453c662f48f1886db1cfc1b6511187be4582887c3c522453cfe18d8f3e83fb0b5c0fe405580aa08aa85cd0a7139942de12d86f0a14f02440498d94a11714bc16d80caa08b1c341dd47998f3243a280fc32106f14046385913e9ec70ff42e94f3f878e0eea788c73f0ef93c1619886fd0b01001e06c80069cd71c4c1be447f82de00ec23f478586360f1c1de4007800e1e12733c52f0ef2189209fc61b027d386602c813c9c1f179c2c64d4f8e5e1c943958d4e9b9b107c88f45a59c1a107e20f93b2814300e405041ad8b4a467a08bc1170359360e0f482c904693586026810702f604da6aac56d0bb128c638a9031144f197401a4a0d8e42468c3b549e1888e3aca050c0cf014201da4a5c1b702da46e479f49018a4e175431248e18cbe139435e48cf807649ca45ac1f5048d215e13d82ae8f3b015c055468d812204040db91bc8c73445c0ef40258c9a1aac9c7400d80da00940068639096a3c8231cc06d00d6367a305c55d0b01136e6aa88c6885f1e743b5442b8baa06a2117c1b101ba474a008c97f09022632006c02509b6003445a801102d601ac08d806d146100460088025116a00340b5863d1dc608bc47e859b085508be006811b00224ccc31e8ee3038618ac01288b502d612d407d842f00c210ac0df85170b36068c11788df13ba1f4c44487530c12182c4648845083210741ef83e107b60364467442b804a12d4867422f8b36252a008c00d116a05ac012842f002208bc2f6859b1dc6252c47e422f804a004445a800d02d610bc08d806d00d6434c484818f045e136c86984a9095e4ef43b2806f10ae13d4213838b2022423c1a889ac845f02ec21581e4802300941178a0d00d6003408d806d116a05ac480818f038612a431c93bb09ea13b4470874b096a12cc217807100de009c00c901b2192144421f93ad144e120434692870e4611e4375874d1cd2416c464842b002221144f081bd083128362f6859b1dc62832117c639004a22d4006816b096a12cc03780610ea6231c44993bb203613b427b90c91cfa144421f822f0c6d3556449863692970e7c50848b5916a01ac006811b00da252c518c18f11d1252e01284db00d601bc6e6842f004a252c51884271bd6407c1a8838b122d28c605d802503ca252e035863d1dc6382c2cd8938916b01ac00681691b7e059c05d81e1001a10bc03581691b7e35442f488b508561d9245ac06b001a059c0b48dbf10b302ec0ef47db80da3bda3d7c35113411eae42c84dc845f010404780fb0362028c06887af0f561f343c58847045e0532217c06b2742378a0d1c1bf0b36053a012c07120e200949c98071085e41340d18025001a1f6c9c9486f852a084a3edc6ff00e24ecc276816b01b201c4037806120261f6c85b82bd0f6e109c3cf87fd217606fc95946ff80e201b478641a3804a4e4c006807110de01c46c3842f0346109c2158071017618fc0f081670dfe1f6e06c807100de01b4786901321260ece15e93c0834710bc03880c500de01b403086ff01b2361c786901302d603ec3db82bd0f3e1f243ed847d212643f431f863d076642ec7b581bb01223954423814f069617fc20483a3034522b612a867890df429c25c90b8885f10bc03880bb2766152c0f2485781764112012c02500e23ee2402c1bd27551ec625e8fbc804b009431c448d8bca1402222c72510de1672081c1b101ae040a012c02503624e4c006806d00e205bc06b803b1e2212ec782807709ee1e8470c91f9014500969c9800d02de035c01d8071004600942228805091a1d942f284f503521ec425d88570f5e028c737485782de035c01d91108f630314038806d1cce3c147b180a301f61ec43d7908b0f9a11f2246c4a900e201b438c8a311ac2360c6aa80fb091a11744a5480580e213e46c38764888b01c40379012804b383c9c9800d02de035c01d8071004a12ec2228e6e804b383c9c9800d02de035c01d807100de009471f8445a4ae028a012ce0f272600340b780d7007601c403b879f0f421f6c8fc80a3004a399c2768444804b01c401283a3076a1fdc7124025818a01bc03580250506201414f8260888b05bc06b803b00e201b403080770f3e1e843e491c323f2028c70c8e6b1c9603ec45688b50586215c8f8834f2566) (ReplayFast.packedGroup 6 0xd2877c72121dd338e81e90a3074a3dfa658c76b0ee21ca465883db19c510be390842e9fd3019c7f446f78dee1602a9bd0051bca410c77c88ab1f4954d664383e71891349e75383789a0b17dc6934aa19a0a2a82517ca2f144217bc50955338e8e15dc1928714a14b1584300917ca0bb417485284151fa130be3b68c2f0ed554c62f68a0c985f4f3c1ed8c310be630ba8c9c747232554be64d922d181154b60ac8376aa57378ca94c0a11cb9549e3898378985b0f6c1ef8c2c9d4b418c82084151f45343e1ed83a8950b0f545424d079bb63a940b78f9c9543341c3008d0e95332a64550860115352a9655295258bde2a7aa91c7490e2931ee63d83e7187954861ef83db186d547e62a8c9b21ba3322a8eccd50be63362a8dc82511ad5466085810d0e29545e1928378aa2b0c441878c30aa2701b42068376aa231c8c698550f8eea1c521fbc3f70195543629584d4aa170cbc2c255098e861a82a83c8090b6d5416104825caa0708fc1be5501888e128aa7fc265009e097aa7ec55109a944ce3009132a9f719a4a1254f9a9aa0d02a7bc3df082d332e2ae855b199544ce2b09132a9eb235c9e7523d8e5648f43b554f3a6ba1db2825c3df20964f3a9fec5ed27f953c620286e10ef953be30b8780975b15745d64b7b8d8e2deaa76c55d0ac2342aa75c54d0a76032aa74c1c32251539e3a18715144f196c51352c188ce4b02a72c6011765538e2308590a9c31cac0a49111247b48f42cf54df8aba50de45f88bd10f243aca1b85c4a9bb037c8c054db917a231c8758893231a18c41e9922b838648aa468c72111a153661c49228a9af151c8cb53e1a45e4f8446b5313a62622f2264c20d061e1322a6ac217044600d2450c30f0e5a2282a69c575246d534636d932f0dde472c37654258e4e5092a67c6db2821533689d88bca997072c6df816b1da94b969728584a9931eec442860889931ccc2649402a98f0c3c08f8332a98b0c3c39988a0a987193445954c1a22252fe8ab9402953317cc2fb8a98a97b117430554bb8fb2225aa5cd15f23eb47d419954b78a4e1882a5ac3990b7152ce2f78630a96316d42db852b0c494bae18792eaa95f02fc31350efa1de1d426bec7251af950b644688d528594b56112867a9ae715d438a487b8be61c846b9887b11ae4b548c6819907a61e12a56c1cb0c6145668ac860aa957219c305542d8e5617dca1654a98ac217bc89a54a788b2182a830c3c120c20ef2a52c5330bda18baa51c49909a95286328867aa93f126434f549d8bda1dfaa4dc39b032d1f1e2b385690f8d52660e5841ca92f1c9c8cd860aa92b47243c7512ba2561d42a49c11f15251f7e0ac87dea4371c64328921aa5ab157496a5491844e19f287bc30f0e4e0d523f1c7e321ed523e2938626a91b003447c548b80d601b40ca5489a9060eea608c7210e4e1c8c63a4c0b981630642f78c10981717dc2f98c0aa90f0ef41df809b2905521604c809b077d520e19383290069443e887947e98af158462b548181921882a3fc3f90efd51f6186947b8e424bfa769c5ef1da64362a3cc7450486194435051738ab21bf48b9535fa6be1db2a3bc601273151d635286a128e714b424f5471a79e0f7c9af546f82364bfaa36c5f7141945ce8b98590a8d70c8420183bca8d348742684a318e7a28c2a33c59d10e621ea8c4d189066d519636486eea8c711c433b53e58be64f92a30c3df245d517e6328cd507be3502a2ec5f32221516e3a2865d0e29516630085f31a55515e0e5944aa8ab0c3c97f54538e3617ac99854518642467aa27c6011a51513638883baa89744a43a854498cae086433c544788e251162b685e30b15510e32b821b0cf151063a18714a87f014c282543d864210041dd543b82363fc2a1cc0590b2150de8c681991dd12eb62b08bac8f2f1e5c3a75435881e0eeaa03c6c9280d50ce19083c29c0b0f7c70254318ab6349a9f3d3e70e9950be08f8582a85b1daca07862ea85711742c0542985fa4aa2a13c05d08f1509618788b3230d4fd612193f4a847047c8b751cd835247341df52e7a5ce161aa10c5f70ed5507e24086af283e1d4244fc89f1179507e46288a30d1d507618787310f29460e1e99182a75b33143638b98a4bf497c37a4875912621d4435872b0ab617dc9d6541b8e8a0df2a0cc11f14914fb69f690e4a4670c3c9198750a82f152c322541590da1f640bb541390da1f640b852a386124a8aa08c5470dd9503e29986c90dd95036171940b8a66502636486f2a80f0b8c3785405841a500e1878330a803092437853ff849e1bba9fec1c30c894fee1719290a7f314a406553f7878a0c841fa83bca7eb1d1480f53f1861e4fc29f9c51b23c14cae17182aea5d31aac995516fa5d245ba9f8c20906614fbe28e85290de5443e386910ea2cf17dc8b3469f8e861a7a825d04b11b547360d491cca08b41143bf53ed861e48ca9f5c2e10de54fa618086f4a7cf22fc43c90d8a72f0f349cb53b7a76e1d428c4d1890ea54f6e2f593daa7cb17dc69253e3905a4f863908d72a7bf0e241bb53dd87aa3c4a9edc4710b154f6600689f6a7af0f7c7894ed390f23b4a19ac30f06694f562ba8034a7a70b8c20e525da4ba1d429e8c2fd056d4f3e39683df0ed94f362a593b89bd317a46f453cb87b648fc8a18eb6a78b1cf435453c386f6043c0d4516f8ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x110e380933087df1d0438f870b0ea222fc40b8939122e052400688f922a6209c499435b86220eaa1a6d00512720d6c4a24123928a048c1a6835b8bee256a1a7c06d00d6008c00c8193087204f42f185d8869b401449c41238022570c80281230e822684187873d141e1d9c209871f0ea24b7445f88bd102e20841ac823304620d342cb86fe869b070400688df00c21bfc28b84410916212c4278837110a0fbc3069239245a15a4023878682471d0439e85ed00222514ae1871f0bde17d41a789ab143a0c3c87492dd117a20841ac81230ab60d345014123859244ec00685a103e21e542218122869f570c008871f069e1d4445e8821227616841ad830f06b2165e344942486b71d0448b434f80e201b42cb8f0c869b1c0438595be8023251480287010e1625fc00885ed0bde26041a6855b2b7e25ea1a6d00512fe004480a95c30e3e01bc0368751117e22f41a78ee722761c7c2d0874112d61cf44c6806d0d161a24342834c869f1c7c39e898d0e8225ac3a888bd0bda01c42cd814911de0d6c1a7839b26ce1dd43ca868720ed0d6e0a488ef07363ffa008d0152b864014038806f06b6404c80295c3202a0d6c3a0896b12fe1c7c3a888bd1042004437e859906b1004638f95c3128a40144bf90150e7a1d044b5801112f21d444638893117a44ec45f886500da01ac89a88ef0eee25ec8bf86310236070cae547778e16209a1adc74112d61cf44c6897f0e3e01b41ad868b0d121a143a688bf117a0d342cc834f0f290d6e3a0896b0e7a2634038806f00da3c3c3b9877706b64d9e038814906a223bc1cd905e9e1f01c40368f0f26ce05241cd88eea02b570c4a2900512fe031c038806d0c4e26442fb95d11e1e4054477814926ce0e244b5501580de01c480a806d1e1e23448398351071625aaae8c945200a25fc4c885f7018e189cae1806f203201c40379345131a573e35186c9085d4d163459344a62723441a8931321d157365088a0500da008c00c89090276052408f8e86a423035c0e7c1cf242201e2793c39b1e4d572e1cd818cab931164ae3c533099d28be4a28a2f0bee17cc50555c5921617dc47e55c3a36e2552ae0c9ed0bee27e2adfc5e30bb2008c99881a6a9b726842fb89aea00b1c2c80294db29d317ac2c554dba0aa1c0400684710bd627cc363911712c540164a295bf29d23b8c2f6859508261c7c036806b29b6512c0068de3200a3bdaa6dcee30bda1cfc3a3871f073623c448588d10ea20f9c47983c529b553a64a295bf1dc617b438f806d00d6008c00c816702761d44a74939aab7f1ce44aa500581ae06c40e787e9241e1f3403c8005029d16ee39f807100da15cc30d85ba9fff01c40378fff0b364012adec06f00da56ee388870906f93c9e037806b060e0992792c3110f2902de01e92b7016d0d3679387750ee63c0c792834d0b2e22caadcc5e30ec94b46968874cab6f0c5c1ea8354ab6b1b5477a55b386021bbaad8cfe7117d34e6038806f00da1d1469c8711070136ee1e48dbaab5f01c403786a2ab5b374413d944c8ff707a43fd8d82ab5717a49c940098a1600228f7c2c123dd56a60b495a8a58317ac96048578792215aaacc3c72ab105e6083817886db179c1b651d180ca47423c4c0910f1156a60d89554a56b024495a539fa73e48e2ad3c2fd043a099aad2c5e70c91565e2f09596ab47196c24f55a1809a022a8dac3cf2369567ea689154ab3b0f3c3b2522381e6488a717c1dd2b313806700874e8dbf1b7c717559b8dc21e0216ac2d5254956661ff80caab2f184432251f5a3ea5512acac08902b2064aac9cea91bc605ac77b53ab8be645827a1cdaf1ebe3d0c9d58ecaab23025c04e8502a373026404e85dc9bf346e46f98df91c19563e0ad937eab1b056c2db958baa9616d2ac4c7450486561e0ad837cab0b433c85d84b51c15560e1bd824b07015606841859b20e154f65e2953caaff05541be557d82b23b343898fc28dbb0bd436e86f0aaf711d4a4854758e8a090ca3a55798caa119433b5577849e0e02abac7110e120deaab9c23f040d55c62ae8584aadf17b43214a7387b629caab6c74702b216da69cc7450d493416a2c8d051a71551eaa38ce6aa230c848c94d738e8e35ca6a7cd4f2a2155ae18c92369d071b6416786f29b331b6435f4d939d0636d46cc8d92aad3182c5cd556788ca15bc2c850218da61afa6e6c7431b993f560fe955e9c9340847248fd4aacb40a482082891cb9555e04e955696fb0f7c1ed8b7caac70f6c1d555618a42189aaafc6a32a121e8a965d2cb0bb50b3e16782d50d7d55761678282aab70f4c878555986360d0a404c10f1011555e2248034a737554c748939b1b2d555607d814eaaa7554c6cf816f1da9554e0b4816b1b7d315e62b8c60aaa317cc506554f82be0df240cc8190661523ea4785dcaa9b3d5420a8f32aa9714ac25055499f9e383482d8f211156406a7b8c72d1ee1551e65a83d518ed55161ed8418aa87194c77a86c303ee54ea993c319264d37e62568df8a9db234c99f86f0a86353b4a188d129fef500c7fb8f70a5b31c8496c916caa6b1d145e28714aa435484a9a4c2987b630a2aa0c4472a2554fe1be81130e29377625884bd1bb954f63a38dccaa771b0c36c8282aa73182c5dd5513863a0c7c01a4bc5864654e25dfc06f018a544a5dccbc5177e17bc5dc5539864a) (ReplayFast.packedGroup 6 0x10ec0ae847c8bbf02dc036806b132217d40c781c30bbe0e7c51e45df801a27e4509894500e201ac87488bf118e21944498631145e3fc42ef8a068beb284c4a280bb00da01ac485939b0386079c1ce8a3d21d222fc463886511264d2c5038ff1145e18c205bc0b712b50d3e0679000816f008c00c813d018e189c003834f145e434c05b897f142217d44d0868d023646349da88d48d1b17d42b489a08beb1c8408d806f00da23441e98381064227fc4de40b7869e28bc06386270bea02da2cbc6c90b2d17d6488872b023601c4037806d0046006485d90191e3e166498981350352059c7be8e550fa246bc4688d83276d0d3e06386270bea24e42b68007069e434c41393d8869f1cac038806f00da42ec80c8f1f0b324c4c037856d0bc617640368023034e245c190834f070117d64a2856d001a209cae04011a2224d74aa24007800e004405bd0d312a900460088007016e2514062807100de17b42fa87c50e6a1cec39b8739081e536c5078a1307be424c8058685214517d62fa800712a91836038806d20e2166c77b45f5928a17dc0088007016e01c403787350e6e28ec2fa839f210a41c434290028beb1cec4a285f70e6a26bc2ca80bb00da079cae281cb02923b5205bc94513ca434c39a873913ce17dc4ee4007802202dc4ba80070bda251438f87090bea3b8c4ee85f713ce1d044cd93ed04121d4445f8865061e4fb497f811b0c1a3fc44ed460da24e1164338867b13c517d62f6894500e201b44ef85ef0b6627722efd1272b9218da28cc5ed1dc50d9620e93fb0c6d02de05b8945039623a400389110e3e02dc1b2830f25fe046c8ea4365928a17b41b285f7122e1d044ad436586ca121e038806d0b66268205bc0b7000d0d963a38938869b082413040b78e3e25143a888c9108a02dc20c412387b6265a05bc3d30bda49244ad85f707be24e43a38916800f001c4a280110e3e1c240638751117e21e405b859502461d04313834d13ce10bc36486bd09b2436427389de869b0d2c38f875111922114037806d00d60d3420c841703860b8ca9b8365201a37b44558f00869b01bc03683d3071e0dda0e7c8c9108a231c44981cd0c6a0516070841c8247244438f8011000e01b403590fd122e063c187946e816f004449280b712721cfc38f8751117a43ac48b911112b502de06387470e820514313834c800f2514008871f018e02ec038806f00d6079c05b876711d2003409181cf0e8e27743138006888727741ef89a085333be48618de4824702dc47480110176079c38f8945001a031c3b385950c4e01c4037806b124a001e468842f059a072c7c98fbb1b82497428c9345000d02de3a58011016e05141d081230f66242c39f88fc824702dc0a2871f0236048c39f897f28aa2682091c71f128a004409141458e8e1d0450940b7802202ec0f389450e3e031c038806f00da01ac2ca81cf0e8a1d0451d89e70c4e2644472890b0396003476b8f931f76370492e81450d0a121c0b580d9016e46220e7c0110176079c474874b0742008c00c81351d19048e4f394571215004638f8945200a570c0088123039e0a6422185df14262884485856121d235f445f88bd118e066440b913b112644d42cf8631135e05a49fb923913a9177e2218299018e40140e78627024600444a295c3069a01c403785df085e1b2435188d1085e0b343a584130e3e1d241a5893f21d2231c44988bd227622fc40b85611afa18c42cf814502d248e493245df91fe1c7c3848751085e22fc364887921b2165e26c86bc8887031c80281cf0c4e048c1cd9082869b01c4037901921764d145078745134215a44684299869a0a6401181a70bc6110a2b4c06f00da40641a88f1e869f0f4c468434d8532031c80281cf0c4e048cae1802312b60d3c3a28569069a0fd40d3456980e201bc036806b0046006409d90191e3e382c85d8ebb02d64d14483434f8e961d24038806f2b9d0a660639005039e189cae1874b0e1a1c2c038806f0bb2177c3b1829907824fdc35c86a30e910a6680295c30246031c0e786270e1617642f18299018a15a4208838b069d15a63a5834d0e920fbe36995ae869b01bc03693328533008c00c813d12663aea0e7c1232b8625140e787730e3e1d4446388930c5e14cc37641cfab862514008900502460d340e7871f0ea2231c449870b0046069c2ec85e30c62070c38f8741122e0c3c0118019027a01b403592ff2b9624ca0e7c741017600642b483cd0156245c006871f0ea2231c44986310c5e037c45e913b08260c3c9f692ff008e0a640d9893f127215842cf913506a2073a14cc30f0e3e1cf43a08751117a20841ab93ed001a231c44988bf1056205c209806b07de48ec31780df0b2e1dd47328ded053222da2b4c71f0e7a1d043a888c7112622f441088bf1056205c209856907a61dd4317863101be0fbc2cb887910561c244d0899721b23adc26c82690d89165e006913b104221e4415881700c20c3c1aa83570b2e283c4e7856121b2494c91c922d1d6e16740f8843f0a22011c161868c8b2f165c0b681b124b601fa2cbc07100d637ec3458e1287df104c0358a0b13462704187923906b60d5c873814907de37922b4c71f0ea2231c449922b0c61073e037806b039e373a1a6c023221e0d340d443ef873623fa1a6c5e50885048e00895c3200a048c1a68f2707dd)) (q (ReplayFast.packedGroup 6 0x366e2f285d6901b018c406431386260cca406c06500d2366a108c0d9057607ac01e828705d220341084fff80c603647fbc2bb0f75284650892749f9b15acab64fbb8e3656e27c9c5f327313c9e2f081a89e1f15ac7b0858b00b6120a780c56b1d993be67b485e71daf016c2c5442b87ce0c5c1d4411584f60efc1dd8711022a10ac3614ebb8cb24082149c29301a64472746c80f05d53996084810d0bb1066e1c2819a815b152c0564e558da61f0a710d05f0d0a3ff2709c70b2a4d08ee34282c9047532166728c8507ce311a6fdc0cf00f5037e0d980df0f7d37b628f84a49b9f43741ea91689b0717ac2c94d55904a21cc1ab86fd0b4134e69ae93149023190407986428fd71fac4084a3d9bc605b477b4a2f9bae05b47774a2b805e04d20a7c101029d28861018282885b0ee42164a1f85120aec1744a1d840635ba508d27705d1282e0ff8f42940f36bc25a8f7e940b13144f04483820e120a0b2c11302c9279e18b83aa93cb024c0488e2093c707ac143900893bf03b437a49dd96b229540e58b1c93b72cc459485f3164d2756087815e93a3013489045258a4a113c25349cf85764fca4e0c5f713672c540e58a4c935f2c845ae81cb14b126b628d850f0c5d26ae032806706b1268e1e682f9055d1e2e35586928ac71f343c585632aa9266e1e6839b2451265e27388349323178430885d8931f05f44c6c10702c1260608f935a92f705640ca497985be22d23ccc799224d25d633693ec8a6f142429b496f80ba08aa4b5c7110cf111361cb844c9273544c01a8127068524b62a886ec922f0f1c1a348ff8bce4e4a47cc08929451a9632c87148cb7196c24e86a491ef08946e2444d844a512487c8679068a113402d8127006923ce966876e86cb21b44328845111a0d92472d4150b0d238e38e956a910318240d091c11101237e2f58504916f19dc276953a90bf1964350484b84d23ada41bd3ef0dae1af23e2c7630b1910c658c91b7163220dc45e90eb117e205c5ad872110962d5c3e28b07078a217c3b683d3060e3714218822507122b749f88af290bf1b247df47c590962d5c58c8837117e205c6e28209044a1f12425c84b1631213e364938690970c1c5ad8721106e22f487586f50dde1b243b683d3109621363638ac490970c1c1e68777086203cc1cd81e0906f1ebc5ac8307236e2d6c91f86af23be2ca23e2d22d15b91ece2bb85b68f5f0c1c984478f878a488c219478785c2488a1c1c38322f51dde1e6830108651dd602e9556800b56c48b640018122000400291be8e931cb47fb46ff8e5a44f48b0468d8fba147c2d84049887a01243c7460d80c64a0216bc09b05ae032a245c511087e122a102c283040a1af2211c4230ec917e632986be8bbf1b5437745698daa1afa23ec5e31aa9109e1719504869b527431840c7818e24e211ec727069a48ca063c06126da003449680c7047a05244744425a0060d4483140c780c208f41a5806d1dee0e840378ee700d6367c0388f0d084e0c3c00389451e42031c3bf8f1f07a610942fc8eef25ba238c42640c780e201ac26a8533047a0d2c0368ef70742104c6cf8427061e1ccc0068945018e008c00c85ed0c4211f409d95cd1d0e4b742b488fb289604840d992108ad34e6c87481c326ae231a23ecff10bc647f2213c23d0e660d2c030800700da4ca447781491dee4db44c783a121d222f4410913b084e17b489a85590ab6209c4bd44278efe51fc1e9896f062e0d5a1c6c3d3293908f60308945018e02ec11e85ed0c42434c21381e708fa23c4515838c88fb01b403580230032554c9cd813b0ada11f45158569104e4ca22b4c56913ca27440e5923922e220722b4d0e90bbe231c44994ad136511f61d0899b03963e8a213c061084e245a1c6c8ef12120e34479442787124d3211ec061047a11f44a280bb0c1a109c4b5932312ea079c0e585688c1b001c306947f2646265a306c0bb00da01ac011801903ce17d609a939a8ad301c403685f4884f25143068007017601c4036806b0ad2109c0f395530bbe27940e585f59daa166c7dc45df8e4a27fa213c06d00d64c8c3bf89ad084e1c94aa989fe8ad34a1c1e98569073a0e444cd45698622251405d806d00d6104ca5c81e7299511f64a2823d0bde018447788f111fe28ac479838d26da24221c6c3110e4a43a44ff88bf0236205c4328ff1245a23ec104855b224e22cc33884590c9619ec482423d80c2251405d90d3047a242447788f121d24c8c51588bf1192079c47b88f3102e21140e7922d00de01b49b790191e3e3f34455829107ae105a11ec061000e02ec036908326de3c7c0b68fcd03ce109c3bf41f187a634e20b5c6591ba102de395913d245d01860638627128a02dc030806d00d6064cac995c52105018605b80c70c4e2514038806f00da177c030872122da22f487589390bee48bc9b790bb20323c7c75d8569059216649a280fb037a05ac0a681f1047901862ef80b7018e189c036806b00c225fc50890d3145e3fc44fe839f11fa047c743939b017601bc47e81e7023e109c1c68ead0f5e3a6a030c94500e201bc036806b00c217dc39590d326de42ec80c8f1f1d76238c01d859902d603ec484818f038611f45028ff1143e18c4446888b10f243ac0f890d924a648bc21f815d10bd11f62cc872b0bee18c4446888b10ca43ac0f89127245e) (ReplayFast.packedGroup 6 0x11a433e4e9b80e25502283cead1d463a1c6cb8e910a0e3a6a144c09f05123922b05c0b1093d582600f802f026d581e16e840893bf277c04546f78dee1d42b02c6d51ec552560bf8376997b145c2cd8490915322a43bf49e387aa0f9c65e43a581ba10541d289e2a6fb02440f5949523b11fc6adf850b26f9169e82985a70d49122e3f8848aa61f02549875603a09a16ac82c520583de4814135560181720792affc23f23254f5608693d4a5734ae49ef519583ae4652afec38f04820feca9654f3872e179c098858d0e2615bc2b894f2abf72f147e6856b0e361a5c8c955f9879a3eeaafbc9af03c63e8aafac6d51e2130fe6168c3eabe734146a455f180660a0c16d88e0abdf139c89855ed8cc2570215ac27b07920ad2af5cf270ec957a610f93d0a7ef0fd49fb810f07120dea8dfc2f5237d455ea019157279d05ae369816a81671b64059547988e6163a69fc6d3282134de18c8387025a0d12518c319070e3c2a24ec56b1ec23f342c5812f025212745e28a3098c30e3ca964a17abd257ac3918d3722aa57ac3918d371a7e1c9c6309479142e34d2691c2690751285e39395eb18c257a42038a170e4a348c4a28d3f0e3e1b1c5dd91351cb6451c6ce55ebabd234fc7fd8725168157a63908b54abcf0c641c391929a7f1c8c39086d50da634faaf2c3cf043a066aaf1c2b1056e1d8c35c8500abc300c40108134abbf047c56e55dd966a576e08f8adaa7f3027403782df27f1576604e85270195575e2a290feabab445431355d38e161c4c1bd4aa587ca2a940654a3d947a3e8aae8c56b27b512162f2959c85370a6c2428330ab3b1c74ace55cf88ce360aae6d0790b1d572e1cb95a6ab9313ac35e47e18fc2068296cc3e7062e052496c5185a2da0f7c46490ef108a1b248c255c584f61b0aae1c0350cc20a04ae0c4e70d8550ce388870906f1407e1bb901f28661d1c4ea4a8584424ec253fc109035129ce5398a8507be0f9c53f47fb81f60d443fd438387960e0a48bc31b122d05360a691b324e9201e01f84b9100d173e2e781a8ab7f12cc403469d871e10d211ac35104691a5e34b869d0e2956e63bd87090d7908ee28782cd0f7108e6010808a802b0d4434284b50b3608ec00a8238a67714b425352b984a210d2935c093058a1ee2926d0312499201e06d807a858f0b1c13688070d9d067e99d926b033d367606586df25723672ad8c3090dea03bc13353578e82100c6ef4cb3868245ec02c813699070bf49ab478ba5d2227c3c54b7d96fa320c3639546990b321465983d518e9551e6398ce107aa32ba641c6c7172b2e5462283e719052e561ef83db18652e3e64283df07b630d25becb7d16fe2e3c1f38ba296fb2df45c683d517292a165398a85151d29ce5398a7c9f3b28f47ce5521aa42551aad7d0e518e5568662183e719011e2e326878aab2b2f147e1556d947e2afc08f8ab4aad703847ed5569a2260122a9ec0dd1fb521863e591f304d51eae029813c8a6f14dc3d58860aa6f016c09e546fa8de0ad242fc6d310bd549e52a8b3b023e2b8253ac5cf035529ce5398a74a7774eec5724cc9999244fa755c55d1d56170a988c6c708ba55a292fc3db07be30c28b4c6252596032a6b2c0ef2b4133463638b969993497c958936d0e124c44a9382cf1ac930a61ef8c289937315464d83d51991327e64f8c5f07aa3342167c2cf22d1549e39c9560aa0b09546e2525f8e2e497c3b286ed227e1ce436b936d2a0a17843145505a27e1ce437686d726da189a92fd2b10dda1b5c92f86f5227e4c44952873926da1d8c3248626a3cf479c30554f3a9aa0d12a20c6c7170127ee2b59440937327ec1ed89b8a9b7090c1325415a82a383aa65d0e5228643729c9d307272552b6014801b02694e4e04d8ebb2725528e2f584712b215276236848ea8df006c015946ea7274e4c4a986ab129d34e669c9110a90f4b84014801b026d51be17e822aa8af027404b8500a8ab1c3c90854158e1e1b0a965c0c3013a0264965540984960ac28b3c1cb22cd4cf617e86ee9bf70c1c9544a3387321d6a4b4c09d01364cf2452ca3312d11ace01c86b31bf622943d453fb85c6373a9f9d307045547d618891f4a61f144498753b5813602641909118a7272564988913e877f026c04c83be9b1f0f346c743bf878a0efa7f5c09b01320f1c7f5538585fa4c229b7c12902ae064a353c5eb08e21a9c79b5367806215e40d38834a6bb0b4c065535b806a0694a43421b8cae086c79b5357879e0874157534d87b653ccaa253458ebe1922999c4e10d794cae44c93850df619ca989c4970b6d47fe39391ff28053bb66bd8d6b1ab23bb46b852cda8121daa95dc2bd25754a1e26984f709a94a06326941ca4cb06f4aaa4d998e06366292dc7271c0144d630f8d9c8d1b44d438087050d1a032a552c557154948ce07986f4a4571c0c908c09b013a1b0a8fec7190e36436a8eacb3d023e2b8a8dfc6e10ddd45c61c79594a2d31b64377513d87be1bfa89ac7010e0a01b403885b6a2430bd412082649f431d7c7d050e785aa1bb27d0c55125523e847ca4aa583b2192254cca99154a2aaa869c6590d7d430e1ea90dd082e41de134932aa0431c6c1be953f233e057a80ac4391069403606c9274a01703ac0f0500982363d82802d53d00690b5629782d4a003097c130808907411f0e29785270f85))) (q (q (ReplayFast.packedGroup 6 0xf9c57440d189ee15ac0b385950ec203440ff962f1f9a102c1018313029e02846cf43138f9a444c3f487a52c8647dc6df4203862620347188e1d1cea36447318e6d029e035c28887cd100a49ac721826f1c9d07fe2b5859500e216a487a84470d4a0654094816706ba0cacb2581ff04060c52195c02b01360cac1af8315862a38747318e4f240a390a18ac313062a367c76a80390abd0c560a787cd0fd2590c7d48f97240a3e42068c19509ee10e4094856b02ce3b2c7998f731c5236bc0d880d100720c542d490f5088e01c41d2835d091600ac195835f1e85122e0b387611416592a1d2c56b0ec23dfc9c994e6862b36bc2ca8f6b140e122a189c1b9036e3bfa0e4ce971d3e0e94751419f89e21af20cec56b235901ee254807a80030f3c1e483cd0ec6000448a8911033a4b5c572419d95a22b4c0ce875515c506763b1921680031d8c1e683c9079e04fc49f87670002103417082d30ddd00061e4813f2cc606ac2f68763079a0f3c49f956f0c560a1431c8649000215ac8d68ef91ed243cc08d878d026a00a4083810b033a48e440a881f102e43ac45388c9107e45b40cf81c58eaa2c7a0cfc3db22224f24aa28deb12963bfa0cec59515fa06747d48f33033e3b520cec19d1bd605b477f419d882a0f7c5178ae7255e1d1c1688380800306ac2f6859502724dc40ce8b0515fa24745809619243607140e4855d0b063ab47458eab0b5621b41f08eb1103e1444199831300020c54987419da31e067430153719f523a44a0983db2c1d18e6b3187610ec618e405c80bb26e1504e5828b012c32486c2ae85830282504a9b8c63d21cd463e58b8b132c1e463a301c7550c05486e57e96191d0e3ab4745819f87be067a49fc93f2436248c587891f25ad24fe4a1893f25ae2d5290dc3112c1a1854aee8b3f0ad63be47b4811b026a0ccc083810b103e2324b2993710eaa2da4872875325fe2bec3918b670932486c59886b116c5594e38f87390ea22da2b06c81103be190aaeed3bb231d55be4768a4511d255bc52c92d78e7e18543bd877f019a1e1c96b556f8eaa291c52b9217ac76551c498c1c32add180e5a991d5167a463c586419d8e421d4445f88172c1a0674b298b00833b1c843a888c9108a22fc415881706220f6c91c93e32c76551c92583a921de047caee819d0392180c16081eb1262485ab32c86525d93a1620c883f1082205c4608e84a31f463c97656638ec61d8440886390c8547568ea8a56a287046c8b84f4783fe1f7a3c5c7230f153cee8a190e49e570f544f34ec387b60f5457d4da59e8e3cac79d8ec3115636929f1d3e32791598622c9320acab072c5835653a2de5866580811f14890a4e1ea83172c32444209fc4df0ec60f241e7813f0ae646e4b0f860f2caa396c149413f8ae6186cb29813eacbf1b2417186ee85271bd4377854f016508d615e81e9052608d29b9c00726e5597600689d8acb72924b2ccb1103962ca2b2bc26f048e0b7c2fc435d86ba102aaa3c3db11a12e565ca9546acab001c9b556538e7e1a642da53c987b60d6a3e7c9e70752053c3e793c8aca3069c2ee564f8ac218042ce54cd8e4a15842f7874d299a1672b26c7270e42317a6a0cd051a81592e094812f0069590e0d796428fc7179c3f143f183820fc2a10c1cb2c754fde19293f6a32b0e6c8ca4235859208d29b3c72b284127ee38d89fa89c7138c9b34a1f81a6287a08ac3c902293ffe0498ffeac93036403f545ba8b645529c5c511271545961c99164ac8f0e7c3ad54e38bd6538a4e8c17b13a146ee16991ba8cb71d0c32d42d780de0b5a6a7c74b1a9d44d639f913493cb023c4f24ef98ad63be2658d399196154fe2938624a9a30c94a9f541f8e4a507a012c723004944ce3959132a8b74d64a684111803a0442993c71d264d353e3908d4e99eb0c8ca2d4cf3888e11442c84ced99da33d42fb8cf2ac8b01d4aaa49e18f46278428054b78baa52da8b5c05922d5590e06881d0a34f0b449524cbd826a04e402d9444829f06dc0a747a980ce1ea465e8233234d1ea642987a900ed59060c48d64ac7f016409a43f1859a0fc22e7c1090b9d108621087649cd71c2c735563d82623d82b1dd545248645b29b2c5f726c958e68088826ac6f20941aa5635829258d2894d12921d1224642a8890a48f135c92384d4ac6b0f9c18b80b6ac6704bc237858e848b09141035631862e4522b12c45f0b154f0e3a0946b0642100c9e153df84864f7aa0bc5e91c7146c615491a91ff51f8e7808f690ad61f8c8d648498e3646c23e4c5e9282d1246b12826f0775054623c8057220d004e067803900ee1e7c3e48849011e018c0df85170346166c8d3801302a208cc248562f8e8616da1c3c387127204b48bd562d836a06cc9df46e98196187437495b8ac57139c80a857b026e016c02991a2a1cf439c37a52178126485ab14c38f070a04e23f1c6410fc6190a1acc14906b1589e1408206ac4b0b74123515ba2b60d52b11c1d72c21348e1e98d22ac430c5c459561f8ae63b6aa85c8652a1622cab0ec66911652ede5c29175176d586eae0870f132d05d6032806302e9586637f88d511b6205c4158845247255149339562ac2f4bcc8b652cf87264b3ab0ac3db245d584e13886c2ac230c1421b52d18ab61c94968560f823e2c4ab06d22d066e047c58055418ada139c80a859088d3) (ReplayFast.packedGroup 6 0x144c3dc40498b2a0a1415f816700923ccc0c3818103163a2c7658daf119e46cc932404983660282022d2452401010600087630082190c02280490302410400087630082190c024818102fe059c15582852a550126025804500021d8c0208ee31022066406881670c5616541e785b3220a1fe40ab804905e216cc28f8ee302ce18ac2ca80cb003600a49c9813d219e3af479090c90b7e144cb22404b808a00043b180411dc6190c40881670c5616541e483cd00f216cc8828157009246ec3758ffa80934164828804b1ddd0116000876300823b8c408819907920f3402480790b66441403a851f02ae49ec074840d05ba0112074c51f23624e4c864407982b2246c11b8ffb081501d677185b30a3e49ec88284d90d85012e0dd8074809300043b180410c86059c3158595079a0a1402484f1054a0ab402581b900f203a40ae8101207601d4775415d9fe63b7403ac5bf0a2601d40a7410182ce16540f5826b1002483c3e6900d029e367c0c58ef681d340dc7f68f1703d621840a740798b2a06040bf907b057e06e46f1806301b2420c04885bf0a265322025d0a1213240bc0dd85bf0a26182444188850f9a3ffc0a78deb221a3bfa024c0010ec6010477186431022059c3158595009242840dd804b1dfe16cc882814f02ae1f4c84c88890b7e144c304404b8302418a024c2a900021d8c0208643102204fc1e483cd0092012cabe8079210616fc0e98b0480f3000402587630082190c0b3828501d205fc83d84ed00f2378c834935320e101e60208ee30ec216bc03c87112b56169a03cc763102201e2074c76300823b8c40885b3220a01e60ab907a8097034c15f81b900021d8c0208ee30c8620440b3862b0b2a06040c585b3220a147c03c80e9009604040abd1d7089e56ac13a86bf0dce234a080cf171bfe201480b40e99e3e382c1d9901880f30b8c16b9408809702442df851329924ad40318d9e80930afc0b385951cf639740c381810316385470e8d91029e036488992b50f4a144c28d87b71cea39fc9fc8e42808301040248e5d0002034431e80491f4606bc30986150bda059c31583cf07920f34142809709e20a9415682ab09ee03a403c806b0096032c15c81010f5606440ac840b1d4a02847519603208e40947ee904901fa011c034843b26f9040615c81af02ce165401880f902ae0644085832b08163a940508eef00ca05f2050c0dd05d21fac0ea4079832a065c0ab87aa8093010431e86130c2a0244068800102ce18ac1e7804900c601e40508e311d2213c415282ad05561eac27b8fc11f2e3e247cd80f91f6207ac01e926d2019028631580010c2a184c31e8041009201e40b38595035e035c05081011c3a053c3e887cd222646bc3f487a503aa057472b82a724ea38ea0aec3c9079a403420a8e3b1cc60a84125840b1c9e413c72141018c7a000402480730c2a0104315861300f202840c7806301a2059c2ca83cf07920f34142809709e20a9415682ab0f5613dc074802301f2032c15c817d0202481c03180911dfe42648178fe3211e053c21e81eb007a05720bec091204a3f7482890491dde07acab4814e8203035c0d7841503aa28443f48edd0f9a053a050c3c9079a05640be840b1c2a3ab415282ad0556072203cc07302ce0f241e6811b01fa00ec0c7806d02b216ac48d840b0202035c05087e90fce483c8e080790fee074c731909309ee12bc84741d39d8607fc590410181223ee47d481b91c62018c27882a5055a0aac27b80e901960ae47e08f971f123e6c7d8843d0a2207ac06c91bc814306bc45c4049808218f400081670c56165408080492226053c05041018c56000431e8041020203f430a809102ce16541e483cd0fd21f9c3f287cd2382053c0e981590306102c6c88deb054a47646e941d39b3e387427882ad09ee3c5c76e8f07087a011c95b82531dcd012631580010c7a01040808167009202860e981af03a2037405081831c3a0aac77741d39b7e060c76a4049900603f4020863d0c2a024400081670c5616541e483cd00ca06dc101831309e20ab415584f7071e102c88f81d31f823e240248fb083a707440e980dd1d86411a189c3c9079a0a1471881d101ba395c14f8e4f04d6493c7314203836e059c31582031c62074406e8e57053e0a9c72781eb1c75080e08d8141031e06dc0b3862b054a0ab4155825304063e241ae8fdc840707ac0f48ff88203059c2ca8313029e1f3488987e90202080c0c48d91054a0ab46e981eb1b8d080e70a82a5055a3a7c0f58e968203080c18981b7020201940488167062a0624748835d81ba074218acd9109e20ab427b8dff1b8e01246f942038142062470a82ab1d4502866c882ab1bad010631e80d10002059c3158595050a080c05081af2c86157c3f4804100721f340a78313862605f40c48d9e86273a1c0c18d96814318f42ca862b02ce0c4c0a78ed5030602846df431382ce1f2c18991f904b609647cd92411f11080e0b38595062a080a195c747238a565218ac3cf02ce0a140ab8fa3035e157c01b8041027a3aa2068c00102ce0f3c1e483cd0ec60a147b4819d09ee0344787817b2a5503460ce84ed0fc618f47b4843906da3be431580d103123d6c0ce862b1df23da43f1836d0c7a13b4068818909ee39747b481890fc618f40b3862b0b2a080e77b814f0f9a1fa4b218fa283ff)) (q (ReplayFast.packedGroup 6 0x1ac40f9942a804b4ac40d7813f023600940ae873f03da250c5788b2702b207ac0e881c32bea0e3c17e8407031a02146ce407980f23a220f6c125024204740128181062205742ae81ef0ea64f0445f820910562194853860b08b219c40ff845b03da080ca50823b95ea084e37185d31a46434a0f6c753041222fc14287231166192c0f6867b12921e0c3f68212840719f45af41ff8cfa2caa0f7d2b102ba4e4c0f5945b165a1c8c3558751165622fc97e864b116507ae35886af2726516c57b8b5f071e088417e95b10dbe1bba092c1af0ec6046c7b08181027e27ac59a89371646075459f81250d5e567c59d41d58be6551a092c1af0ea6232442288c7112622fc415818106224f0402382090ec6046c0128f6102ba2bb44f58167050a07541e9835b0752105c07e81eb057604943e0921504d907563a389370efe174c2f6861f0c5e396c36f8533014e578a0e8c753118e224c34a81b9871a18c20d9c893069906be3b1811b1ec2000459b8001165204fc0c08311169a063c3a988bf10ca182c9e08459041219c433e8b56831f1ac43578b57150a2d62012c181050a063c0129421039606bc0d9841921c21a5442088430cda23044498b2b16c618c48c885ed265e2d7a0d9d42107a606cc3a987510e4606e43588b3122aa2cb20dccb6322aa2d7a0d9c3d907ae072c45f88c7119220ac3eb8893108a429c0ba86370c6206cc20e41af804a047c0c781cb03020a140d787230ea2497445f88c910562114853915f07ae0f640e587230ea2231c3eb8175112618dc31881b381c2495a0d7d2b102ba046c3b18761036615ac2c8956708ee2a1457b89530e8e06ba0d9ca851675009695881810622057408d813f079e1d8c3b08a4f148629240128a530366292c0dc81c9950a549a0dcc6af232206de9e088bf04122194a53867c83671d1c476856b0b22559c0d940259492239c47586b10ea64f0445f80470ce2082c432860b270a29543e38024836711dc0d7cbc501a1063e000811b26aa2cdc3b18f608303046c3b18f6107920f3c5688181079204fc582855d1246247cb0c815d15ce046c8b88aff031e21ac463916d23222c3cacf8b0a831f0f242c0942b08b24c845844181a67a0f240008c95027e324c0ae8ae72c32046c8b88c8b03021abc3588c99150a2c220c0c3c90d921b54aa88b0e82bb06040ae813f07920f3c5828ad1292e15749f684590ce250941048b090c9619ea0c0c7630792057408d8f611601057609f83cd02ba1c9c1e78181162e2b4c2ae93ed284a1d4410486690c9622fc58d8865211a19ea0c0c3cd02ba2c4c0bfc7632011057618b87270b2a0a141ea90e51e264b7445f88bd2b5220ac41087cb02ba43720bec53324dd05761aa91f302af0b0c0f7826c82030f5418b90e51e264b7445f88c902d206d407d95a9105621143e690dd13ce105c3f480930576499c06e822f0be2074206ac7630c8219242f680d481d30dfc0a740db862e235446b882b104a0d543e7835681ab070c69c40d18ca61c52067c0970561033620c9243247d02be9dd8b3e80f31c44387807582b60462022c019004601ac03a4011aa66467c09a801117890106aa5937e8023111c7e64009815211acaeb400187920f343b1800100820334008807900122bf41e683c9000201043b180cd0022011403cc1590e8e01bc03880c50b6e103438987de801300440008009008b0e3c00087630082190432480cd0c2600441e683c9027e06ac03c80448143574c16e8e6a80f3056412082f127d60dda022c1d9081a032c04d939319c50026000801102b24b3c3a38763008219240ec86410c2603341e783c9079a002408d8187177e011477c819d1f9a111c025840d01960dec4b989d328fa275a025c0c100932f141954045879a0f240c38bbf079e01148dd840d1d4e0b748c983250f5638641584045830e05641e787612aea54b4a9982d7027a1eac70c801b234e0ac2004c00100220564967813f07921d8c02080cd0c9219042f681ab02ce16541e68009161e011402586c900923c6c9308f7680972c3c2178b0c80930f24379829f05562794024850f009603f488f8eff1dd6387406a891d015d012e7af8ecb1c520f8c1f080fb01aa474a024cf2324c23e02022d1bb27d61032004c15902ce16547458e871d7202440db814f0f9a444c00491bb081a3a8c15c82e101c24ad42878ebe80130564743806502ce165475680091b2e062c75440098f4a036c004823b1d623afc0388ebd272612f416a96491d45004602083c9079a1d543b18649038619042f680cd00222bf40228c39186e1c84217940724b9011669c8b0e8023070c022804907aa3c4c0088b688093011457d954715f101165748b2123322c7a021c1d3255501061e4813f035601047ad8001071e0f2409f80010356010402482ab1c520a9c79c804302ce18ac1e68285008a3d7c0258f330366157a025c04100020f2409f81ab00920a7c7a68f5f058a0aac4f28e2901ea059c2ca83cd0ffa061c0c0818b1dc63df47458ecb0b6644143fc8daf24ca01940ab80cf0f9a012c7b94075827a064a024c3c9027e00040d5804100920e3c7ad404980020f2409f81ab00823d540b3862b0b2a0f340228f5f057e3d6c024954d03b21ff40c3818103163b8c7be85b3220a1fe47458ecb1b5e055caaa806501b23dcc3e680950097) (q (ReplayFast.packedGroup 6 0x2bc2094c011079a0712074c64d08ba4c2a06dc75500220f3c57140798cb227ea012c011027e00943aa8b52804b0044000802500f245d45ad40799a7e1ed41e48011079a0f3c0e2802501b603a49588b0d12b2295c5978129167a15740c7883f111a23540e88b6900f2529499741d18be60f6c9258771281a18ba0c7c81710ca48b4a15820927622d82094c7630ec215ac67a81ae81d3072c074841907a645543da8b0d2a8a2da2074c8431126409c31885ed265e1ed45b440dba2ea2b8a012c3cd07920f3c0008011038a009406d80e915a224544888acf14820f540e58419107a43ac9d5959f15c903a61e683c90002004401280db0ec607143aa8b0d15f2295c18883d525d652e48048b3c81b71d0c89f8b5a804b000400880252c8e2d6a012c167079a0f2400881c50cfe1654b238b0d12b22be41ea945b16d21cb406d93aa80230f3401280e9002204a40c781d1150a2c6c358938283a34c1458e41b38ad6162c7e681b31e010726b3288be831f03a401280112472207c4648815114e07440948311031e45b48b7875323222cfc3588b3b150a08ea0c7c0e9004a004491c881f119204a400081c9031e1d4a0e4c0e9004a004491c881f1192205c094800d03a21d8c8b689ff0ea6464438f93930d6207245af8af716ce510c0d781a114a907269c98a8528b62d8a094c0e90022009400083cd0ec61d8409481eb03a207bc82a81c882fb4dcc2b58fcd1d9a05f42628e670dd907262b59239102e20fc958892f15d607fc8af81c9149107fe3a3892f256248e440e889307a60f6c598877f0bda27fc31887232cb6127459641ef804a03a48b78011164607bc81c8b3883e71cfc3bf85ed252218ca0f7d239103e23249748d3f167507ae0748025079a45bc58890551625074618892f883933f3478081af0b16111c67a954a838f02244bd412981d200940089239103a21ac0948001027e1d8c5948b4d293a2cdc2ae96610b0906e60ac838f1f8504a60008b5701d2004401280012472207c46492e902524ddc67c4129800234fc5944011825200041e49377191e004435786b1194a2a14651401189520042092d24123b61fca008c1b90ad6000409489450792272c0748025079e1d8c3b08f610b1611cc23081c72a2a1d1c00881250cb2563c083958a838f0f248c58723270a32920dcc00107920094074812922de3252094c0e9004a04a41e481b7a2de2c020d9c4472a9504a61e483cd02522bf20d7c56b1ec23f34b2584470b1504a609f83c9000203a401283cf0ec61d8448f8b05124615ac0d79655148a3d84094812f0b1606cc45f881706660c3418794e715ce3c040be8fcd1cce46820d9c91f12461d448b690e50e462c3c573849d161506be74283d3035e4bfc199871f0e4220740d98b0e835f1be4187875115ce231c3a388930c62409c2f6877f161d0606af186f282ff30a4648417d825e15ac3a38fcd0022111c3888f472c95057636a86ec81d30f3c0008add07922b441e68ad30b2a0a140ae8acf07aa0c5c8728f1325ba22fc46481cb039a20ac42290dd13ce105c15d80e882bb04fc1e78adb00022b741e68ad30e8e05fc0be8ad5030205744638893204e07445724181879e1ac43578adf150a2b820bec17f0e8e0f3c09f8adb00022b741e68ad3004a1d8c0be81e31f46060456b856b091e3c3c2db84c524dd06061b292ec82fb05fc09f83cf15b6000456e80250ec60e3c044897b03022b5c9768865111a05f431b4181922224547e6848f1e021314873417f879e000456e83cd15a6070c0e58a4102b20e3c0bf930115a905fe1e7800115ba0f3456981cb14820e3c48889150ec612a40bf8ad70ad63d840978fcd1e0214ac2c584472bf612820bfc3cf00022b741e68ad3039629041c7813f15b60f24568802525da218c43588a7118e46445708a8504862b7c8c986b1061a48fc1098ae482bb0f3c91f8ae5079e24548c8945b15c101e636d9155226a1bcc2039294804b0f3c0128915035e1d1c0bf8001027e0f3c0128181036e01e40dc83cf079a2b4c5208ad715aa2b6c0e594210aba2b940f681d115be1abc0e44079836e05740e1807882bb00941e79329000206bc3a3813f030205741e68ad315aa2b7456d81d515ca07ac0e84079879204fc0d7838f0356056401283cf036e4ca4000817f079a06040ae811b031a02045698ad715aa2b7456d81d50aba2b940f681eb15be1d4c11088bf10ca182c22c80790cf506de012813f079e2b6c1e78025036e290401283cf000205fc0db81b9035e1d1c0c083cd15a6072c0ea8ae503a2516c57086ab20722b7a0dccc052bbe29aa0dbd143035f0f3c012815d159d04965e280350cc2467a012c11b0ec63d841e6802516260f3409f8025162e15740d7818106220494104867d276219e422c8b1d0c961c8c9854125879a04fc0128b17035e198c0c0831102ba48b4b0b8815103a207c59088a710d62324305875108b21c8c0928b1c835f00940ae811b027e0f340d7811f16362c5c5748a470aba07b48b88b10835f05fc1e68025162503361ed80cc8343223441f81cb0372457a092d31f047500969bb8181062204fc0d78125023a00940db83db2c76551c8b685fb27c607540e381cd117e232404881a1127a20ac42291c907523fdc92541b796622d542ae81ed16c606dc3578a8516cd06de0db875283db) (ReplayFast.packedGroup 6 0x48a009c13d000a01c4037806d00d60d44779905f1ffa376c94384d51cb21ff4009906486a31c7400280c508120f1c038806b0c7e13520c6c06b000a06344a2807129f90636213813d031a0d440e1948b00da01bc1bb83d32b7a39ac477932726a223f43a093e112150d4631580bb06a2079c7d1435180da01bc0c6837707a618ac213892506a218cc9a8871f0836512a319ce1b12fd0636315878d031a0d4431987a5083704f4492807100de01b403590fd1da23e7c7c68db521a249721a8c07100da16cc30f85ed02364bea0c6c78d031a18ac492813d017601c4037806d00d623740f388f11da23e7c7c68db50e4e43941a8944b1192145c0df88451fd2106a3c6c13d0386522c474418d884e04f4062806d00d643a42ad88bf10ca160c08d878d0386063447788f12ab23bdc204879c8f1b43a445f8865224e11644638893000a01c403595c70c6d109e036806b084e046c0c9878c8f4b18cca25478d865a15fc4994427865a15fc0118019008a04ec754404580da0112212c4251ded04f6036806b147a059c42c4005827a02ec00281de804f1c4c1a1400581760794036806f000a0ddc1e981c3124a1d749ec800d0c2a1eda002c00513d6070c3ae93d9001a24944cf90fd001a43942138f1327ae22fc99483d307aa27e443289b5055255644f6811b22fd00160e1800d000a267c3c6861e800b001422c806f00da39ac8d690fc800b24943ae93d9001a01c4037806d004e0ddc1e9813d03861e940028fcd0f6f386c4f640058f4a1d74013806d000a4f623d2c859027900164f58005008904f6036806b0f490016ade806d00de39ac0069351264e1d044f6800513f1009e006806d00d6009c4f9813d0f4b065451e948c827b02ec0ef800d133e070c036806b03261e343ae93d90e4e24940118019027a4974037806b05c6089412e478d82362494037806b02624ca491093a0884f1c9c3a888bf102e01bc035830f0662109c92e4027801a198c01389eb0f1a27b44cf8925018a01b403587a507a610243ed8149291a372c0c981952652046c0e193bc8f4b01b477b879da0c601bc1a890028f1b00344cf875d27b22494062807100de4e2420789f907be4ebc77189f50bda38849df4027804e00642bf847920d11856036806f1cd601c4a888fc70c2a2efa3c1c5e70c811dc69ca870f1db51a961e385528c7b179c7ca463985020f02319c7250e4e2682318c39b2c45187e035806d0325182635e86c305b62882301c53d0a9e45a22d7c4712b9916ae0a487488b530c940dc41f58cae07d433c45a7969a2d0c2c2c60116b90b5660582d51825157e1438e368a23000415b450fa16642f425590ca899b023c04a8e26891f3fac20643bb87920eea245c7470b6e4dfc38983d688ab1c94b26443ba1c616421ebcd7320090ece76c8f03082a3bc21c3c56119810dfe04e837f070d0e9638a838d8af615e401a437f88aa238a1b2c10d1c310d762a884cc869b029c189432b8aae1bca18ac23f04b909e633082790d7d0c4e1e4827b05650ba60d2857b02310b76882950885af026c84541d38122408a021c04303a62c3a16acc1f0c023032162d44f1a8d0b0e2f985ef19e10ab632f86612c950a9e979874c85431c6c8ee429fa1ca43b49e7404180824412136c5730b6909aea2a91b88477102ca419060842700ec06b816f00ed080e049808f1c9507fe37a850101ce00920f7c27b0bf1045e08b843914ea1632012c5010f3a13f2008c1ef03fe2d9481c8b6100222cf422e82031caa1b4c273802516a652ac4164203a0722d840088b3d08ba00045a481ff16ca156c1e78ae307922c34188895926161caca2d8b6883ff40e45b080011692004459e855b079e2b8c1e48b0d06221cbc326879510c64ddc9ce8b2e83e71f0c310402587922c341e68b1f079e2b8c0128b6921a60f6c42541eb84f21984ab9417d810a0972008c011029f0bf4947413f8ae204d2094d3db0e1e3cda06dc5610bde446a012c3cf15c60f245868311079a2c7c32582130dc61afc9e38af8802300441e68b1f16b625641e48b0d00022d2417e945b0dea2da4299872b07b64d92008cb6516b60f2458683cf15c600045a480252472205443b80db16a615842f790d9002213649608b2e81b72d6c8368b2f025215b41e4876301b61164aa04129a88e2d82012c3c9161a0f3c57180011692046ca1d802481b725544ac800116921ab42738edb0bda036c24685330c5e224486a40db854a029c05986c0804b2d6c5a985610bde0044ae78b2e80230c4488d917d0c9619344388b61102e48b41048f3680030f3c1e487630ec20a142ca813f0002004401280db02521d545ad8b0d12b22d9418881eb167a3d8408d9239102a205c41088a7107e07cc0e581cd14ae05f457c873107aa3cac1ab95b7082e053c119837e83e7046c91c8817107e20744498b5b273e47d420c82e316d20f4c0f941eb8eaa00440f58b6104421d5400881eb1b8a2d820f5c1eb10d604fc3aa801116a61574a1581efa6ee2cba0f5c13f0eaa00445a9855d01b60f245868311004a2d944aa8959105e40e45b0864d11621cc43948af916d207ac89a95f5054e0f4c2038eb70196396c13480a7056107ae4aa89590c9a22c43948b69226a1b54afa86f3080e4a0a0e8c7290be61dba0bec56b03663d840be858a838b456c20c418f8722)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32e00280ca8a7f001429f4035800a00d21f2c00521c50c0e002861507ca1cfca78913516561b1c36a92d30196153c379830315791f0e355945b16590f961f2861516561b1c55e86d51ba209ec388870922624464a5b877a8f832cac36386c515791a9638e86a487cb185459585e907ca1c0471c877e87cb0f943d2877e8dd30c6c1cb91b48c2b18540c6c0050daa4b4c27395ef031a1ee413a8e5b228e1ba23dcc6d509ce57bc9ca82050e120b646ef418d800a032405f818c8f6f1b54924877b0e161c243a085d9241215a220dc6d50c2208f420d92490e161d042b4920913211eae1b181628f4b0014978854b1cb64b1a30ad36d0c291e763638b6e8f1b1c34388831d0b77377c6b7856889df001449483010daa1b4437991170a9e14f427795990b761af230acb230c2a1e16595877f8d8e2af239cc6710cd64f0230acaff16561b1459380050daa4b4c368861505fa1bcc2a784ef22621af413a87091b3918563b28001165e157456a8b2506221c9487488bf10ca185445946d1800a4b4c36a87010e060bf46ef8569106e1bcc16c92828d8b5674319c6d50bea13bc376461fac421856333860a8c07072c299806c8a0f177c28386ec8beb001436a86ed0bbe4b4cadc86bd239616ee3848dde8a330bf42ef4507800a1d042e991cb0ef5136e32c86e30d89133e85a90ab0b7e3d9a236c0050ca6139c361828108da55ec1c6446d800a139c32986c30502265c221846d076a11d4231935a890f1c44190914f0d7d11b60028edb09ce1794056912d0a9e180c059827f0d81110e0028997034a3b6c27383b92c261b047e9854f014a1232216c27b289a57120a8c1512259109e2f284e72b8210b42ed441b8bc2184438787090bae1ad411e43ef800a265c0d295c286a31c54138c00504e10aa609381f0847b18443bd41f1800a53e20f3c005042e535432f83a4831b13a4374414da96e1af209ed47f0e020f1488781a52bd504ee36a8fbe82470e6c21a40c78bca139c05dcedb0bb615ec0d3406f8c22190a036d1630c6d01ae00280970f5600d4871804588c253a2011c13523c604e200cc0d90299004e083815e800b00141838013000a01bc035839b04c9004e9588123002602ec0f080c726e624cc00c802302763b8c02285bb00d601bc002806d1f7e399c2834123800a01bc035839504c9031608f89fe80e31c4c70740618bc63f9200ac09501223b22006c30f0e5a0f7c9e788d511ae412c40b882524760d5a003c1cb0c6900160628061001a249405d807100da01ac002935926da27d44838a3909aa004c299894503ce072caa98637111e3a844608a0321d24e245074005818a0014003801507de28ea00ac0c5001a005400993d913ea01bc03886a30d920034492829f21de07c44cf4015818a018400680bb00e201bc036806b03ce048c9ec948d2cba27d435193751f9e3b546df8fb90d9210bc87785170029048e4a280c500e201ac26a853307de249403089071472072c26d916c800f00343da89f50026001a062c061000a0034091936d227e1ce406289f900260e6406340c5818a048c9b6913f0e76103c39c8061000a0034492807100de01b40038013291a267c4f683df02923b8477d86851e05048e091800d13ee004c03080bb03ce2514492807100de24240e5823c800f44fc1cc800682471c8c8c3813d00c2003440b886502460aa4a4689f30cee19f41a890f90e1e082499491ad066e047c4f54123827a1164391806100e201ac091948d120a1354009846d0a66251447d91272256146447e41238e46018449280bb00e2048c20d8013128a079c0e5818d26e9106e00689f308e227aa1a8c061001a02ec038806f13b2079c11ecf91031b3ee43428fce82471164492800d0ea2182c0c6801313de17a42a58de90c9217b430881c3024627e20c6c061017601b403581e72aa6161a09ec13d06a2063411e8061017601b403588cb03be4e6a1a8c061017601b403580230032077c2fa42a980e201ac269423d800a1c746c185eb06761d920c6c6ab0c9a4ba445f889908b219cc3638209001a01c4035818d09aa00141c288c9108a22fc415800d124a267c4b183cf05fa430c42b89b4831b151c4b184f7079e4f4209ec06100e201aca46854709a90186002838f00c1048e45e88c921d6211420e82e325990186002800d00c2048c1cf89f682470014030812300c200344cf806f00d608f40028061001a267ca82800d13e604f4363896305fa1c9c492874f117e20ac8ff8209001a215c4da83d521ba1e5ca9e925a827b0034492807100de01ac35589f526b21a8c4fc86c922ae0824106826105fa258a091c39726510186002839700c2095495485df008901860028397124a01c4035926309aa0b8c29985510dd6251400380450efa1dec1e985ed082e3e3c4214045800e01c4036806126d616ca009c07100d653f2002c13d11d201140c68005024627f430a8012800b01ac0368005032a01c415495810fb50aa6038806b0ffa13520c6c005031a01c40358467099d06362a8800482471d740c68954808b43f4a4540138c3e0114035806d032a2494038802300260f4c09185b3090e110c1ea8a13137a1dfc3c087851e7e1c2c7938a7f0d72175a091c3d3124a031405d81231342110c1ea8a13137a1b443c241238bda0f4c0e182a90c1e29fc3c2895b1a72) (ReplayFast.packedGroup 6 0x211431b84190a1a0f648c04a8594be294ca108b0894d745b44648845117e20ac1ed96172c76492c75b81cd1fb5297e4838b1a92f726f4357807f120e2cac1c78089224225ea29fc71b0a7e3c047e6927f2a9526f603f885f16bd01fe42f86ab16ce1aac42f807f16b1258e29284d080ff01fc52f86ab10be29ac4de8a5520aa072c4b18b46937b29545429423167501fe52f86ab10be2a94585807f1a6226f45968d2080ff217c355807f16b12cb62a384671d6901fe52f8aa514d6217c5858089071e1ac43558b470bee059c4a890e912fe378c46888c7039e0b34031807f07c6224c3cf89ad108d2c2e190838f011244849c9874702b245c4a888f0b047e155475a805b11ba110ca584afd8d8e2e7a552c6ab10be2d9c4838a5f071e0224890897b10be1aac535916d117a43ac5ac8b472c2a2c2a4d0c1311342117c9a04a8595c257943638ac894d7241c355885f163925ee044838f272614fc8b8897b081a28c42d4957d0f9e54dc75a4a5f90be1aac3588b2c948f1a042224a3b85c64aa24fec3c507ea5362483c90714760fec18393930dea3efc29189fc9477241c9c9812387120c1c37786f5086a048c29180f30aa2032c16f94fe920f0c1c48386f4947311bc04184d0920f3efc483939307f6148c2a780ca920f0dc41c48307120e10d21b8cfbf060e28e437a83fb07164e4c29180cb232a03bc1b84a39860e0e2c21a8a3922420b7ca4a4a39a7261bd44068434945f1abc6a542c5858a34d2102c2050d81289e2b685e31443594408485dc940f281c1be4a13817e1892508c71b07ca220a2aac5410aaa032a507cfe711a9282e02982b6880310040654a0786320d8c0af81070685279e09989e6940717ac4ff858d0b16118447d49ff8bd615bc1f288fb08e6164a4fec55701951a8e35186a10a56568a4fdc543019527e676b858c93ef4e4c2a589f59bd223c444049f38e4217cc89549ef8aae1bd24f6c51f2c15217e121874510bd1f963638ba28a7f15ac9c9838f01123f349b7963312f6125c2498035123e1f9411f8264887714fc21d80ca937b43a445f8865137927ae991852f1ec526f6335912693430e3c04489a1133e4e4c4de8035024e4c5a4f3c12b00690c160ee8389060a10d2062cc251a3e2ac40628cae93c715fc196933522dd2766192957e93a70fd41c493f483cf1d040f393c2937b4e4c044899f1342055401a49b5a9a2553a4d0c23f042e098a4cfc2231a6d26463f683d692ff17dc21749638bee44a24adc3c92b5925569e7940729ed232e2ba88ca92a70774b08494b821204da498c3f7109524be364955a92471b241049156922315cc4cb478982862cba06ac54b01a91dfe2f9830f27564efc48888d48eef070c3bb461f83b622020a1c8a715d6050c5958aff07ce43bc36495b30efd183e3638baa8577157430f412383b6048a136c60f04d9050e153817f02862bac45382bb22da234457f88bd0f12276a15dcaeb054e05fc46885ed12462c442f382ba9247179c63c8e4d27ad229e1538b3082872bac15381429103152c2f48648828705fc5988aff1622050c59146e799da17cc3008cee85774664498963a82870c5c39390e523320a7cb1d92dd057622fc28d81b502d2508496c814310564674440956285770c5c8729199053e58ec96e88bf1192146c41588450856558c92582bb0dcd0a4e2f68292911317b43e4478987ce43ac453878922c11f0e0a480b68f1317b43c489e68f83052430086fe8f13066423e46e781ba1e22372c5e92b390b7636482dc88431b9437380ca82ff05fc2108c3a820700f4081442182fe278c63c417f82fe0f546148c4e87ff377c1ff86d50e3617ac181842111110c2e997892322a90a9e9b682a6829b1b54afa8ddf24921c34384814d07790c0e1859146854f0a9c59586c709de2af2153cb2f054e0c0c1e4878486070a8418142a78f820c0c595894515aa0a9c57f41f383e64cba153c311125e063415087c3164e0004592872521d21584153961d117d1e9630b87a4928b0f44150493f8d8e297a49cc561250124de2b588ca92670f942c649259cca32f2491d4810811247e05e81e4923b02fc0ef491587aa072c9a496309223205c33683309217098c12f80ed011524264048f20920f48cc0f04347ac120d1a482c30b0f8e1b7ca77443b83ba192209ec61102790016002843a85af001416b448b800a122a1d2c00507490e36002838c87af00141eb437f800a0dfa156c005055906be00281ae91fb00148b548fb800a592a024c0050091012e002804a8477001411d4787800a1e1a478c00521cd23be00292a291d30014b0948e7800a53ca24ec0050939238e00295d891bb00149ea48d3800a289a465c00529cd22ee0028aa48167001405948b9800a475a458c00524991dd60028774912300148d4488f800a5652444c0051b392216002935c91070014a9a4861800a3a2242cc00522d10bde00282f690970014a444837800a3e82408c0051c5d20360029222889b00142264803800a24e236fc0050dbd1e3e002878e90030014aab43f7800a0fda3fcc0052a251fce00294ea8fdb00145e247eb800a53523f4c00529051f9e00292968fcb001495247e3800a49ea3efc00524f91f7600291228fb7001472d47d1800a22ea3e7c0050fb91f360028fd28f9700148e547c7800a44da30ac0052215)) (q (ReplayFast.packedGroup 6 0xf242164655854e33fa0c8c6550321133604884cc8f1f15bca7145638a2e1ea2082c1050ac5127638d849c8a6f019c3fd45098a1214da1dfc3bf0f1d221604b888499471ccc6aa47f189661fc2144c2e3051132661c492b899271794aa0468d81e61a32425d4851095321658d8a5303962d5a63cc3c92869316e02d912e986f02a4af449f5814e496247cc54b25e227d23efc7130ae215bc3f58344891f2df483343e198b646b2060c0c1091d0e1e18c8745070a090c1be871d02b6534c3f541f1880a1f7a0e7c387197d064e1cb87f903e105960448193186e1c741f0960101e203cca6d8265039e3ad447c915102ca3a6c34b4c5b88de117c4f383e51c1d313e9768d24986f0e5c7cc41f1900600bc0f84c29892a134a154c397078e0aa4aac4c1b83b6526a606c7250e4e3162605cab114f20f7c5454bc78f961dea5e2c4670a092efe2c6962511f50b169f282c497571aac6124b9f97da1aac5f74b8f879200c400e884b04e6032a548cb8f1909297e3918a5e8a0f154428343e1872e2a42194c54720aa17ac23383e125810ba619482e8967702241cd88b5860e099c13288b505be1bba585c46f08be1fe2552c713063e541a548c089026207940cb4347863a0d1a498c3c512611e1e37792c50dea1e1c21b4a858d8e2ada535c3cf1906087417e826f056e098412f83972685297e392872718b529569988ab8944f289c7f849378e3624da523d34304c128d66ee8de1096a41ba4fbc56b0bd6011447d8f6093c731146338c7314f2508461949bd852a4fb24d0cc0927da31524bfd0e51192211414f851b27ae53dc0da91fa920f4e4463948bb91a61a82062c5d30e82179c45d407f818a01fa323c91d0c8d201e2aa86f48eeb546409b46e1814e140232bc26706c20982328c5770231174e20386e10ba5159623285648c830e342eb444b8e8e1c649c986531b8a49c40aa92fd289216bc3ba88b108960c8430445afa892089c01a436f8caa195c4f3435f86be0dbc0c945658ca211dc50843b98bce0dc6297864080ff4e4c03f86f506d70d3c376407f80fe4e4c2ab836b01661bba1b5c543272623ba1a7c3090165055638c86532a65034651e8a9902a901fe068909b00fd055673d8e0b1e3e0d3c7be4153a336160208cc7472b1903462b2807f0e32055424594492af6201c0f18907064a0464b14897f02a64e6c089836b01a1054e12c8dc4823315941b8807f289255ec4838155100e078c9c98119020e26f4110897f0b5e013c12b854f0de21b24afb8fa3085e054c4e085a6823301fca24957b120e0c940aa85650916201c0f189bd044a088409c897f1b264d0c0278257049a02f41bb8e6b081a04641dc8ea92aca55b24bfca490d5e2952483d39306c9201eabd939307120c1c37a854f011644842fe45af9bc63aa40b78fa2891711c483c93da86e3159403f9393289255ec245815b06cb00d4430819188c619da0aac07f2726241c231847528920e3c01a815506e20d940c98191010a07921b2c9bd06ca095c37a807f120e11d42319393289200d40aa838f137a0d941268377010a0884276853d0802550a1b2c07f120e11d49c9846306e2512401a8155071e06541b289a10de90d9603f89bd100e16bc1c7890708ea118c9c99449006a05540ca85652a021fb4226927306ca046c1b882091a9e13b43fe883513c625fc59849e39a9e56149db82d4937b371403f49a1861207924bfd16d117e219422c853309da20d43118587154256148958b2892f756cc9f487871b1d241e03f93930cfa19dc3849491071e21844ec8241049221ee2fe86f48b5f4e4cabc84710b5e19dc32b88fa900f01fc2b2815909171c649c9887b0cee118c23a9449100e122a43dc6550081201e87a933f0dd917f62a7853d019515962b2853f00fd168e05f81e48acb01fc98f93b100ba4e4c23187ed00ba194438c939304320f5a29fd31f0ca2118ca3a45078f0623c431e407f93ee01fa1f1c5470bd64b04233937707c31494a34850480ff01fc062d3930daa141a03fc07f018a2d5a173c8ef04c1073e2378eb4818b01fc5b1897b05ce26f403f80c506961c8c3a888c71126073c0e58fa71689073e0e78a9c818b03144de86af00fe415459543d985fa215a173c85f120e0b9c06283210a7e25ec4de807f0696059c5a281cf8bee1c8c87493e112fe22f40e783e107c61b2c340913b088a168c2b2894d23a10b9e4bd80c5137a1abc03f82e715be268459542e794d62c22062c07f16ae031403f8b62818b01fc0628b39137a01fc5a285f70ab6291c4bf4153871a3b6c2f284e701f352bc01240c5937a1abc03f9393018a0c8407c8d4719ee345c5858aa702a6306c38e838503f655641e38223042e046c65983d7218a0f6469a4153a846345a07cc07f16c625ec17380c5137a1c8c357807f13c62ce41908595069621ec0e58751289622fc46385fd10ca1f5c449863715be0e14aac83c7023632cc0b881770b0e03e40a991b3100d21ee1909393152229b438e838503f60f1c43d8223042e32cc55183d907ad278e4f18b3892f701fc52f43d986421d1c9c98031034a056c02583c106fa155435b940085cf03144de86af00fe2c2c59542e584e20f5a062c07f16ae26f439186af00fe241c4bd8a85156232bc6708a37146a03140e5944b2bca1d4492e8bc7118e232417382e51126) (ReplayFast.packedGroup 6 0xc418d810b0bca175c2d681950c321ff42464111967a161c43190eb089e04446a6444f8eda1daca2f951d0be64f3c63541938042098c0c944259fd6556401988dd06361c742d890610b9e1d921f0c2490ddd0ef668c8d0d1da634521a4c4eb08ad009e013802114fe098c0c98e5514d50ce664b8cc52996314218fc6d312590b4632f8dea8507326c63d83db07be30aa131c223255908ee1338cb304c5009e0138223044a085c1ca840b0042064c6f5865f10064e4c038cb7d2145009e1a087110e1a1c4c0108349025a1c740c986088043008438e8552804301c41118027072a08ec01041118d8e2f22041cc110d561d444648845082e2bf2010c3950042102c287402180e208741ca840b00420894013822303c62df41418257049a020c08842839f3a349419c8d06822310947528ae88107349448d811119c60582038c02700420d241a0834718b633f4041871125aa0e540fd840b03c6099c13182d1048e01c44c68a3d14e63f8c8478fa9214619bc642407189321a7c37584d0804f008414182170446009c0388395077a021c18f43bd8eba0ce41de844e81db1c3c90883e4804f0a0c111821700420e543ae80ed04ae009c1a1812b07c23fac4f3845f288a042a1f0c02105060e5410b821d044608941f083e5104d0f869c9840b091d009e19c802709961bd2076c3e10686113c7f580ec889f1c744f383e508be124c24a84d287c30c6c19c80ed1616009a141c341063a1c4c010839505060f841dec0b9063f077c31e428380420d0438883490506021c90880b3059e15543764283863a07ec1ca826304ce03b417a8b0b13ce30a412340ed88164b8414140218042379c07680ef81de1bd211dc31b063e5562010c021063655640fd8223072a08ec18fc13702124182010c021072a02e40ef891b147a23b2010d5a7072a00841a4834304461fe410b823b08160c7cac9850e863f0d0c18f844f02c1008611d8021044a316c33e4021847634dc6aa875d00421c741de863f072a102c40d8a3d0a1f29cc83143bd9b3e1e2214cc5e9206901c60388342847700842f3871d0ec900861ca81e3004202e47f580c11bce08eca4382839236030c0f1862511da3e7414c899d139627144eb423b9236364c476402180420874ad38de7268603b415b40218eba0a8401082231c060d0c09b810900623494112821705060e540f1823b20c204dc01881e31c161e2211dc2231c060d0c1128217072a1c74465823b077a1e2470d850e9c070c6c3fc95f11c05386e250933f20a603241024e0b88162a94251850f8a1e35946914aa59d76196472a86d31fa9143e6a78257049a53b475284250a1e31143568c46889f00c432f8137068655643868deb089e2a9253cca8b155e2ac48c28a789c0f00c418d810a9bd754ec35e47578062178c2759650821706a48304021872a078c38e8349068207ec08587130e1a1c4418e840b1c0e44bc62d804d0cfa18243ab8789004226343d18a3d14e6423c6f584af21250086897804d2a0e0084133955d1d75381e1a0834903f60c744f387110e1a1c4c38e84e50c11380e3888df30ff134f69288d3c9a83188c6a04dffa4220f5a6f9c4e50d85149e29386c08927117c24984d28bb3523c2ec4d419a0a420a24ac49508a6548a682cd052be635042f78d32977b2ef43638d3a9bcf013c045804d0691353e6a78d9e921f02cc37643cba212232a1cac39507963d74183878707964b8c4874021a25e0084aa5881b0b69374e6e98e789a9f353c23c4ddb8b7e380a6d0cddb1b41232e32c88ca9b9b1f3437948cb9b9a232c01a4de1a0a64cfc77a4dd594a2295c52789f314b10a1e6e48dd9050e37526eec03108f1375e6eb9057096641326cfcd9f1bba12dc25c8e0c9bbb381c25d90ca9bb73c7425c8f088f830f9c18b87c09ba712cc736497b92f647926e8c7a325423bd2676cced0869371e15382c30c46433a013c0270b1d11262f5850283270274272819285b7188c6e3428388f2112447080310cbe1b0c16d8283026e55626e3c2c3210536d635f86c1013a09c26d7cfcf1c1a05b47904d9fa16642b425e8df29b3b016c3ba4d5580b611e24bdc92912f501de06c82ef24ee01da6a7c4470b4934de0188021026d33f6897834899db02f40f04a078e8a4a7a373c3190e8a281a161c6e719da0b0c67e4d35807600e470a4a35946a379c84084b320e9348e69190689a634dec83f4d2586820d0c02c91009a47378c257907098b7316c1a44d17a97605da47fc74702b209b21d3c3a71f29218643087ed233d227e44f874e86bb152c3d28644815b37a48f480ac835b46b447f81ad06b908f63a0823c99ff0c8427187ec99f348dc469888285771d04121932f0db61a8a114c865057501be2f0806e84371a9c238821b0452001267bc5eb2c79332e04d809728de0aca5c3c881244a1ea21eec5612839052e1ee814b06ad25ae47786f2839f332c0e74277879209da226c44d044a25aa53fc0892b9509de193827714fe0f02543d3a72c1e2a1a5c1cb8325da2e1a678c1e31f9d33be0e187c899c71c3455284930ff12db63638b6c99834cd48a94cbfa8322b52234c22508d132ce168824682df3af4706816f1f9d2e163638b8486df3cdca51836f0d4d32be6428fce994b128c228858a85530c6c1544b8f80522e3a3fdc72b2c9d1ea62a590fe885b))) (q (q (ReplayFast.packedGroup 6 0x1f148bd476b86320de41ca8f5903f6493c3b544078e82101c12083788fcb00740ad8fc3009610321d2c3a5047e349c103476b86fa1ba66b0825c8dcb072c56246958c9a1a420f3c1fb078e3fac18c871d03cd19be8e784fc81f30e3407c44ff91ce04c404d809d28290446795811121b90e5e30d873f11510cee27f8385072e0ea41c2802725a61b541ca82a10bd60cec2c9858d08e61c2c2b883e51b6a377c13e8408872f13fc1ca8385004e0b2c1cb866f190a2c6c58493dd15e919be33786c7157119be3dc92d328b616cc52f86c7157e1b1c55b87510d8e18ce45f8229158516ce969913506ad13fe1c28027075b1b5473043a9804e0f1c0a68feb080a1b541ccc5fd0dd90d5e47785de85bb09542ef42cb804e074e1e3871d0c661d920a3c3c70541009e47b802682832b2c038c6c716c1009e01386e500e22d8c06ac6c7159901c60388a8515e901c601380710e3a020e06a855280e3009c372839516361b1c55d4027872a009c0218071190609a4142802107320e5401383970752020c6a48ca718d628a466c8aa9145a1cb486e83171b9e20b4418882b104a236c41f95b706ae45849e784190596051c28d91fa81070ea40388c8304d200841ca8027072e020c0a08ca9299631b20a0c39500420e5c0138071190609a41d48083050a2344877916d0a3622fc464882b108a106420b80dd05820bac405814129960eb44d281d2828330c44e389c912fd020e66b8cdb1902310c544872125b20c5c2158ccd105a20c4460882511b64ba41ab8355231a1db40418141045a17b416e43a980420e6401383a900e2320c1348395072e13fc2d98cb5156631dc0e5882921b916ce5868a570396106441f883d108620ac875889308560eb4b0a902718ca31740cc891089ff31246738c870e5a10ac41888db27561dbc3b6869f19a90ea60388c83043a00841cc8395004e0e5c134840b03c60ea427f89af0d2a3c4c7c2866d18e513fe46890ef22da17b436488c90ee2211420c81cb0c5a37521d4c4ff0dd232246258f3b075113fe46890ef22da17b42f986c9117e1dc44158c7f0856310213fc27f24be5682248caaf18e232b448a8d2c85e31b4c32c949e822309a40cc961a810745b4672407180420e640388b6100420e641744071872a009c0888021072e01c45be85471822102c0f184910ea22324363884505e243bc46886c90de20b8c04184171f56427c3168b9c892332144f18f1316350d1e58f833d83962d6a038c395004e00841cc878900e22d841cb8111081654840f18fa921461ab44ee42f1935e10643f24071804e0e5401083990f120e5c17886b1072a009c205807085e3078c2058c85172a3ea2088c0270da65044552402785e223dc1e382a10042009c088891704aa477a174c6c715950446352802107320cf41ca811b004e0ba41e3831b0db250d435b86b90d920e5c38e85470dea23d48a684ff08b2367438f8110867b00841ca802705d20f1c18d876b072e151c37a8c1102361b64a1a86b905c623d427f845900b60d1c4a58ee880ef1bd42ab80b2804f1a943b58395078e0c6c17486d9286a09bc3648021072e19bc1cc81e3067a245c12c822304aa4e6c52b81e32736009c6088751117a231c8758893092224fc6a786b1239e406c7068fcf20b6552415e8d3500ee4f3c4d74491990a39cc53c433d80420e5c1ca82e9078e0c6c36c94350d721dac137833d0a0a124413086eb11ea13fa248d21d2c8213fa1a3c751117e232443288450b0e105c9d642e9a82223dc01083470d4a0ba21a3c259216e590448b42e9872a00841cb83c7063619bc1cc8347067a095417481e30cde4e6c24842e984463fac17487eb04e25722248c6f10a6637521a3c3c71fd6245c1a3931b026636d414088e113cd0d1e48b8021072a1dac18d83c7072e141469b83470b66124425182611bf223d48d18dc70c462cac161880890371b1c9888b988b6719bc69b80410d7a414c2d9890120c120263368ff29007151c3ccc46711bd1dae69f876a80db072c036476b80421b4c72a865927fe557a374cc89062e312a34fc5ed0d921dc2178c31b072a087413d885705e231e2337c80920c11956141810b0f32548231fcdef02da3c0a31ed05323561af230cc52f0c5118266e98d908a5b4a846f686ec89bf414c70d82d180660b42010c39500420f1c1e7852d09be173e11286790e220d122d6c04f04ae27ba296c021067e371401083cf072a0f1c26f450fa89256c4045823a8a0b34dc6aa44df88162df483144d180a243cc4ef4165872a04c40b2449983be192224acfef08f21c2421240f989ce3b6cab080f8892748746b28504891f0324207445388a61af222bc6830d02401a227c65f084b57c46f9427f9952336c1ea8c6c8217042c64f41938e5a1db4b1b88d6821730fc1f38c2d18f9009e5448aab14ee0a7c5544021804e1a940138feb00420aa4470810b004e3fac01082a906361c74296819324fe189a0c9c0271fd60084154810b08a2064c6cd83950042009c7f58e070551098e6808d030d561952085c0270d4a064c0138feb00420aa41ca826300620c6c08585e50af2175c313852f11c1098e0138feb0042098caac82a900620c6c1ca84250e12113c042817b0b66418408585cf09be216413f8df2889f0e540108263004e1ba47f582a9084a556401988dd0326) (ReplayFast.packedGroup 6 0xe1c05c945b0ed502e609989368163012401080ad06320e1438e8f59042e088c1e540ad804e02e40244021809228cc024839501da02b40588021004e0c643a2824306f2030420682e101f2267c4ec88ba81f30c64a0d874506f2057c4ea86e70af61d8c2ec4021809200844ac945a816303b4024839501f202c401383190e8a090c503899f13b2030420688d305c21a82058c0f901da012438e873d01620c64121941b140e27640a080f9016202b4076804902ca0aea07cc0ed00921c74098802706321d1407c413180921cf4076871d01620c6407cc24301f102c60568049072a0c2a056c0ed00920e5438e80ad06321d141218379026e02c4098899f13b2051c3b580c1042e0e3467c41478dc608f2058c137072a01240568745063203b412183790e3a04c44cf89d9028e1dac060840d0fd6234c17080b10d51051e05680ed00921d1418c871d0486506c1bc8137026227640a0c6590dc60dd49e284510af904de27f8131815a01243a2831901da090c38e80f98cb226d2056c395009202b401340ed80920e1401380b9872a45548df8408815b1cf499791550db6581c20486a30aa21b72024c04922ea0124a5a8026809302b405c80ed1fd60f1c0cd8223042e1c7418d80f907ae0e148bd814704e2197c1be82e51296056c024824907821adc096c5fd0de1043e3f9910681f302e405693570d4a0f1c0cd8223042e3fac07c82a911c21b5c087838d024f189c76d410f815a02e41c286a526ae00846a040f981720e1405686a5078e066c8bd814700424d5c1118137129604344cb8d4081db0f1c0cd8223070a0c6c3a0840328d6079c087837a81730b2c056c141004e02b43a380ed070a5794172833b069207ea056c0ed0282009c1c295e500421c7405680b9042e088c19f855301f2049c842939306ad03e6b158d40817302b407683950282009caf28319070a008438e819b1b8a1d8c07c8127025a0c7405c835704e200cc11f8207074a151c2a58d550c4634148588b610ce23fca07cc0ed1b8a0504013819b0ec602b41ca95e5070a0084b158d4101f20e9c8ef40f98a0a2e1a056c0ed0282009c18c83852bca008438e917b1eb2173c3b1821704460d3c24a80b9015a03e46a0412b89022a4a076c21d026604ac0988cf70282009c3a3819f2bca0c641c280210e3a229407641318282009caf28329070a0e5410e812b026604c41d48217092508760a08027070a3d6410b82230685067e112836e82830b740a0821d079e46d417e8711033e0ada195c6d525a617f44b5414185ba050418c84070daa4b4c1cc414186720502174c6d528210506174802125a611340a042e9872a008416e834505d20e542a585e909321b54184832a868b0894234957b0a1d0cee112836f0e3a43e4329930708c611d43ba83450e221fe423a867a85bb0e1416e937714d50b7616e80211b8a0502174c2e90675134626882608b7721c42d045b3aa1a491a126c24d06ed03b613890210e2a08fc07640f7810e03da275c5290ef50d061a080348923007c123433b8676337a0cfc6d5033e1bca19dc4911a89008601095e50d8a009a176c03511ba041c2da404f852a0bb2010c8f70676013c369896928b6217c01043498446085c2758349026d13ae1be82490482088c8bd87630dea02e42fe43a990520d5a056c54b225a02b21a7c547044645ec3b186f50dda02e41a7437d8446085c18c83950e3a1d1c6ff837d06f2197c0ad80c10fd50d2638e83191bfe197c1ca87e4868703b440442e5872a28c4af382e50182090401882a908190d061c6834883f71d1c18c81fb03363d6438e96090ed60d0427583432c121d1c3b183a9013a1ad41eb8d9d287d13ae12086c10dda153c45c4493847e242a068c62301a1013e027833b084b01fc84243a98ec6140445788f500a6477c7f743438a8e35941a143a58ec61bb435c95b1004902e6016809d01725644012854708f10d5e138842500690b964cf8319072a1c7451895e7018208fc17243438dd6099a1a0c1fd1ade55743748376863b09ac13883a50e16288427584e9006a08fc103827d081a0ddc6b088ef04b908ee01a84eb11d105f636a92d31bbe1dec37687cb0bbd013e16580270daa08ec3768223042e4b4c19d871d0682013c1f282a1063a0cfc39f8f110b1e28742769130809f0cec0be823b004e1b5437682230e962384a08854f08f21e2426f804f1a450d0601386d50e3a0d0419f8765068615a489887090b9a1dea1a1d1bf25350d0601383950f1a4b4c1a1876306ad08ee0be80270daa0cec0fd878d068a0d043b1823b026604ac6da81fd2822242a11dd6090daa5044282849304750d5e3db861d06ad05f601392d306760ce40be8dcb02621f7c3c687c506850ce62d9802682fb05f401386d506761c7411186ed06720f1caac83a9024e43ec2a185571b6a1f8c3c04339804e1b5437682170f720c7636a854b0a7a0c742b487090c421dea18ecd6f0c4249220bec027072a1b5419d874b03f616ec00f802f063a19846da83450d7a09a40fe827d023605f4a08878906721ac435785df195633749fd8c6e8673297c3a688bf10ca206c19c917f189d206e363881b1706532c55f92d1172105f696984e911de05f406545bb83f6009c96986d50b760d1409681271b6a57c401a45bb8e1a1c442dd4829818248440af95749013)) (q (ReplayFast.packedGroup 6 0x547cab5952e84c71d3c45e90eb162e2bc48f693cf015e0b949a2419b9192211445e90eb117e21940cd8263297a2ffc5e6895517c9098e4648845117a43ac6048be712aa2f3a0cdc8c9108a22f48758c1917a625545f44165a5e2152c2f484e705ee035628080a70556009e05986f2802f053400b80d5031a066c15083d104c61b1c179802702ca1d3a013cab505e622fc43c88bd031a0c0c5618ab71592009c560864d283a17046be42f3abea44d4202832a84c74cbc0f9915506e201e20cdc0170daa504406a8017031a198c15386c70ea622fc4328263156e47fc3938663054e1d4c45f886504c64b4c36a86710cd2066ca1283ad05e62eb45d743ad8e7e44d43bd85ed225614cc4b5426396e252f45ba418da5a61b540c693950e1e1c242218dde81ab0eb400bc01707ee1b1c3a78ab5117a2adc8f691ff061e046c33483be802f035400b814d04c61b1c2188ab715762b145618ab508d70f7c3bf44318a8e179427381fe85534a14012401781aa0fdc3a788bf10ca1b1c00b8abf157a52f456140178cc617942738017225a140402b84790cbe15e42494017829a139c72a83f704c6179496585bd0d8e14f42a782a9002e10c426d4017894a42f400b90c885530f4426d40698bda1dc200bc09500d21d3c45f8865117a0aa455b91ed23fe0c3c023866904161e5407f801685532dbc5b8845d055110c696483b501661b021fbc7210e4e11aa1dfc7950ab23eba131c0d5086239820a6c021029a1ac49c9866304c60c049f495b323be14f42a786d902860fdc1df4263829a098c33186b109df0ba41534263829a1ac43a5866309de535c3d7826289df0534a6b86b122da22fc363866d102e2adca018b6e82cb1c943938b84829b059438d814d0bd6445a0b2c14d09de059217fc5e5259609d20b2c9290602059413d8313074a0bfc05489310dae14f49c34165879a24a417b816515f61c9c0b2874f092b22fc1bacb0f167e2bec1148b5485ef1794273914d0e064e5436c80b30bfa1b82058cad1159e2b6c5708ad9062e02c20a6c14d05ee0dd436a870b0e121af437684ed29d10c0e5e18b89176624e45dd42f782ca03520a6c30305ee05940a680d485ef4bc40b282f701a90c0e0b2830288d71b1c5c64303950a11ac39386c70e9e2ae43198abe85ef152c17b92c70852241217bc7c90a961b54963861706060bda235c6c7031a2b32218c6c9141a17b46f441ad88ce06b2216c0a908d6468a16ecf930b2e4c6213ac4e72b8a10b4387844284d32c14a5e8b0082cb00843d7849502ca09d41e684db05420c040b2923f117a43ac45f88651056104c16e91ff041219c44d1885704d210ac0cf834916090b7691f88bd21d62bc41a4843084eb0f3426d82a1060248fc45e90eb04ea30141a48c0284eb0f349bb84db060248fc45e90eb117e219444c876704ea0d24a5e8bf684eb0c0460b8bf50c9a117433982dd0412266c13a89a289b7453438287030925125636384948933139c5134495860e059491f88bd21d622fc4158ac515922adc55a864d283a0d242ac8ac3132e179424981990e06489c52a4493a72a3b6c364953082cb4bc42a586ed0d9205944448a0c890f17dc5a0447792524e1c6c791e50dae0774448446da6120c7c72a86d30cb20924aaf405980b249e409a43b7864e0eda234c001109111969e59077249511463578b5e889b00041e841c9839248fa07cc0f91ed110f621e9238887f01fc165443da45a046c3348f250ab2383a21dcdbb2306215a208c6591105101e299884e87ff0e6c4bd427590ae09d420843f98712090c1f1d3df2a2e057a025c5e70e8e067477c8f6108be04d40178029020e0bb4025861308750f3e603915318a10f2e3a582630d6228ba1e0d30708d9071e1c781c6876f1984b1343a98ada1d5a1aec5e906b90e9e0188650848b197412243a58cbe37ca022c56f008906fe0df8562870f0084800410580ca04121c2d05507c507e601081f880d7014c035437f808e14da1bec43d0a110de620989dc86eb4b4c1ff4371876e121a011c05300450dbe0738884869f178c4928ff0822b09ec08a904486933e4ca0589f2868b4eac7c9834387a61b244ad433f8d924bd20d6d44503590cee04c809d0bb50ce638c92e10ada511467a856486530b549c6431d9002190218dc5e70366088a18cc23f2c4d0c2eb0a8b3685e7182c8938b4085cb04cc37642dd8b0e182caed8a4e85970e3c84242a996e2449c5b941e7860e079a08cc56b08ca046423b846510c109161918244847b189cab0852f0de508962b5874702b252c210ec56b1ec227e410e42239ed23be42b5821dabc2046409a4217aa2e057c1bb41fb8c364c8a0f3c1db0d39074e311908320e241f46f184b30585067e650860b1929066ea9c8bb0829b0f141fc814c82cb077405941478a460dc20a0c40b20c641c409bc10b02fe1204548413383b202ca098c523004903e618c919f0cc2279a076c963115d0306829933f0d81005e21f8017271502e617982d9056613e437940b18ac2530a056cf8b1dbe05b46e440498ffa23c2013cac5158243645614021809200847f583c70636009c1c287450486506c8bd819b020e085c1c3954f06fe3952013c02703a6008605683850632012412180b100421d0c1bc83950172026c04e84db018102e602483190e860e14121941b02b6) (q (ReplayFast.packedGroup 6 0xad6121941a84ff0c8caff426986420c6203ac57700e9098e2ba8034836741542f581b280bf020402f422984861d141f1402d803600b423c959080bf02a4097847300bd07ce2fe92c683e31034ae940cf8136033a0eac02f064608fcaa7413f904e04fcae741cf8cb21084a4f41bf845607dc92a415189ce05420cfc4e50069066e47184ea82af238435f82810069053636f933281db48740764143a1e21a7c9df40178042005a0a0ce450d1639ba08ad0950d16403a088c5eb13fe2efa00bc0170d62198c2778111002e0454369865902d639849ca81410a8e0bc437882e302862a144ba82d526c22b920a1c14d022a04440b58017028625d45b641438d8e2dfa0a0c14d0cb24e5400b86b119a251043ce8b31164e11ac5944115802e1aac57b897515c10446088811512ea005a08ac0170d62198c0a182e9029a1aac358866302862ba45738afb15ee1b4c32c831f272a2bcc0ea8af08223053400b86b10d56198c0a18ad315a22b3c57082e905e20f5418f8ae515b24f8456e40b9879209ec15a80a9014e0e9404b87e9109607c436f80b189c21b02021c3c904f6215c15a83a50152212c247836e802f005c02180b1079209ec08a9131080a138419540b1829a010c0c680170da20a1408880b903e6297c058874f117e205c0cd8141061e454c8ff820f04161d3c45e8821135622fc415819f0cd222cc07f85610ace2c0c49d879121ba56dc9348156833f2c145a090dd1e5656dc0a5815701fa1f820a0c18d03e6297c3a788bd15ce2bbc5788af70ac205020cdc14d031a044436880b903e6297c36a819b0e9e231c44988bf102e073c2f58ae9061e47fc33488b305fa45cc963853309da18bc2f695b88337297c3a788bd03362d345ac89391685066e6188c6918ae05063268f2481630534021818d002e044436880b903e6297c3a780b1117d02e636a80012bea1d9405c840882230d743d2854b24924a249634043802e044402180d58e3617ac71c4043829a005c0cd80d5028204440cf8b5d164205340218afb161e496c39391ff039a1e5c7ed94ca833f05341428721247e22f4875819f037e30bc364827900864efc9f0930d0be62d04527894313ed06fe91f88bd21d605340218b1727562ba20cfd23f1192211445f8817029a09fca8a93bf21e20cc428d8b19082e106406e82c1036a3f6c17593cb101627244e38846828348343a788bd119243ac0a0816b15ca21140cf81bf17d20d145e5419f833e2faa0a0d20d0e9e22f48758add02822b92088c0d5029a066c00b866302220f2413d816b19960e94608874f117a232487588450452098c57d91ff1642082415a843b01521fa2131c14d18221d3c45e90eb07920a141318269117a43ac17f8b3528ba2bb217fc8bd21d622fc43c82ff0be61574a6f871105b90bfe578893d12822d449e791110d9a25fa134c74f117e2bcc5a68b59166e47fc326855d0ce2542a131cb17163217cc7c98343277d08a60a68ae5108a05ac569819f037f2b3ca2e8ada833f0a14609898713122f5460e93cf222253dc98a86cd0d9618148fd41118336035408884550e9e22fc1ba814d04c6067c021826927c227cc5a0419f84fe169c9df41118336035400b8111045206fc000814d0816098c0cf8043213a09a691f88c9108a4efc316841884c7053458b8b190be6010c9df422995ca03540cd920d029a1d3c45f88bd21d605046098c0517aa08a45ef414180862b3c9d58ada822303540cd80170a66151c0888141037f2bec3a98727092905063318143247e22fc4328141247e231c44988bf10ca00042ca819f0c5e27cc5788269020247b20cfd23f1192211445f8865102e54541988739041211940cf4141829a2c5ca5e89f3198504463318143241a1d3c45f8865028204445724141982652f4602411193e62b6a06ac19b002e0bfc2738a27029a1d2c0cd84e71caa30443a788bd104243ac4628855117e2194415801705fe138c2f292cb0cc60bdc00080d50286128c0a083a105fa059c08881bf0a6644b428080a908f104465908afb02222c3a0dfc26309ce06fc181830ba79e1a7c888430395de4e741858c2a837f0534205874b15d247b48ff830f008e19c43348655097e130ca1292dd2132411c9df90f70882036404a81be81ab0bdc27385e50a8e0352131cad9273a2b5a0cdc19b035a005c0a682a100020a0c60885e904c605943a78303029a0a0c608874f117a43ac150800102ca17a4131866302860dc49e686c9075a0fdc8ff8b4b0ac253ea1fbcc5f18ea0efe326941e875b51dc08590f086e330443a788c9108a22f487588bf102e152c0a68af106e225545aa4371887a31fa181c8bf182202c20cdc017050630440a68017050617a413193770335073e3a788bd117e05340e7837115d247fc33886692a150a0e2a586d32771098e1e4827b1c72366438394348337098c0a6854b002e05943a7819b1192211445e913b21d622fc43285e90cc6050c18194bd05062ccc2b08371082e106417181c30de6191436485ed28ee45f46904371998e4a0461e43038e9e232442288bd21d622fc0a68b1715e225541ba4263829a152c00b81650e9e066c33180010aa61c1c3818e8305ca098c0a142e584f650d2131c14d0a96005c000855305fa1bcc364874f117e2194415881702ca4bc42058263297a0a0c8788d811aea) (ReplayFast.packedGroup 6 0xd9c081928f0d921c8c089874f118e224c60f8e730de10a1e1258dc4822737145d540ad8042079c127824b015a371403f835d004237145cf807f0d561abc5eb8bf90a8e1bc4364829e815b1c8401081e7049e094c125822d0e9e23144518287071e0d841b381131b8a02b41bb8bec815b0084390874f118a228c6e280ad06ee29b2056c0210e421d3c46288a3020602b41bbd4650d2902b6390874f11922114aa28dc517c20d145bb841d251e078c14a80ac822700845f78a6f06ee044c6e28c20822700841a286c716f1040e0e18113039602b41d981031bdd0dde0108be3019a0f6c31f435d802e3082143cdc50e421d3c45e90eb002e2fb45eb9465279d079e1258389050e005c6e281e6850f0e740108ae28423007c51541e7873a0084611825303ce0e2400b826f0826093c125802113462ddc1438ff5207a084482d41e780420e2400b8c21049e1abc8ef8bf8832b01fc00b415f82be36fc2598fc882bf3edc3d88db8824716f4311404b806a1fb4a814013860e4bc400983fb0712012c1e6847712a627ea025c38925e227f400983fb075a254c2ab81dd0ec61922009c04b03ce0e240108013013600a404e815f2aea1b0a025c1950096048a0cac38902b2076c64c819480970e240258f18821f12340878a1286ab1cb41aa951b22c1068608f81a1102e219419986fd285d0d3e1ed86ab019a4f2c36390f1277e1e5c06e81b5139d0cf61ce897a860b248c99e42ef87a60d12175c81710f20cc491686fd191e323498c8c9085cb1d3c91f87231a010b862d78678858b1c2438895772ae90aee5288a4d14b20d74525429da53a1bba133c2cf0aa9099615e83b083a7074c1628d2e82f305e425684bb1b7107de0fb80210455097636a92d30bea05762ef815d01ea14743f385690e122f1c6ef42518bee156c9b3923d11aa23644328893270245fa11cc7a31bda540427e41ef87921c6413a865303de09ec9c783a510961fa41708efd05ca1ffca8742298a8a2f1210bc8bf117a21e487582dc83c31d1c3a0862883a70b1469e41bd9b3e27b46fc41799f5a12d46db4147a43212946f68646825700746ee4113876610540b68dd881f70f942c740ef894a128c05f823881a7100c251403b884a00ec15d803b0e82004c2dc80ee8077034c3ad8d4100760dbc65e403b8eb600ea069c01301f645d406940fba2ea00ea077c0ef24324a843bd40d381a657842519070807735047f8803a81df41c4069c1e31f462c7c5a4833d02560de2068cd311bc901963638c848027004c031c38912f610f201dd1d51d5100e63b18786802700e46fd801280730c1c009803907aa0e2480584348073004c01c830707121d041fe82170482201a01cc30700720f540094039871209941c48013007200ec83190411dee06f409c8ef71bc60d2cac98ea9119e03ec961403b8712004c6c783890072574c11f92c5084e099a01cc389258a10d425489d502f2057c08985d90c4600e484190632082378c7ad8ea903822a6416a80d9057e024401d811f0c1a2a84289850d077900e61c492c5086a057c08981790b19004e1c480130e823d8c1fe89eb054e085c1fc84a5007209443758a3480730e24009874107fa4c8c10b824107f227ac25282a705d610d43e7900b1469004e01c801300c60e241fd8307086e1d8c8a0845480c70e244bd801300720fec0ee842907ea0eb201cc013060a0e24031808b003a057c1bb824104a2032c962803880c7004c18383891b1e0c14962806306ee09740af802f003a08aa031c241019600e60a385430dd9004e1c4801300720fec1fa900b060e479407783ac80730e249a18e5d04520c1c820843501a6440c06880651ded004e8ba83890826378c0318013060e27f482080d901a20f4c1fd803923ca08f426f83e30bfa074a01ccde3222a57540f084a50fa203cc8388e5d20fa074c01c834f2b7e04e43d38ea91026475405791ef03ab01fc87840d1a082104c1a59063086a0afc88a95d505de1294841880b102641c40e088332566145c1f8907b257e421c35c902880270e243a2824313a60754114801320520a746b740138712090c80189d31bc6104c1a58e992426470c407879f090e3e8c1098ea906de004c21c8135197a014c0684487a52607840729041143e3972114c389045111d62f9848683e357849a040a1814207c2102c747040911ae1c68f8688cb15142f4878306ea18a203ac32500e9115606585431b9a19120d7c5e7035d0f5618383d4887710ec9d84365a89255ec1b2443b844e10ea221c5e509ce594221ed449060e27f47df84310de910ee121865b0fda56242d744318ca622da19ccfdf1de90466a2283390231017633b867900ba0f5a213c22b12de50e2210c46308ea1fb2204c56b19ea06ba202c6370c5e27044d74403abc233ca1fbd49317f90816192958681ef029c07b4131817e1384098820487c7139c2f28edb0bb61c2c387871313aa109c1bd43d587f6201a1d6c0cb01664fbc10241eb864607aa025c02100963da477c836f02690dd605f84e10a760092025c04b04450dc644d867286df0c9408382b486bb283c9b342f780020bda1a2c3211b750d0e2ad872f26150c7e3d189e10a05010632f804086330c842018dba860710045c741eb842a07aa17fc5eb0cde1122178cedb272a5704a5782d685d73d8c1fe83050dbd))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac014804f058a0b4c17d80ca81ef4b8caf088fd141604d2027c3250ad6467ca22815b0e8e4c940ce80010dde399c35b9583055d01260ad87470f66131493780490e06056c3a38029005e15dc08c80750b6a0c9402792030d7e57043bc8837243d013e3a383811f86090412788068093056c2bb811900ea055400e802f005200c44c887470f66131413181fb038e16d4192804903f200048b8820903320084ac187db07a6013c9cd80f7148210049058a44809f48d40f191070d760aca024c01d005e00a40ad8577257a1d1c131917122ea01240ad81e3273601d42bb80290e8e23bc2ef86f10cae52c436481a5009e2d9409681e6809f01fc02740498bd201247ca41fb898e1eca0e3c119070601d43a3857702b616d400e8029005e1ecc13184c5098e4fdc0d58a7504da07ec2ea820507f621640e383d7005e25bc053848c838f00a40e3420582b60c941c48fc2838f1f1c32b41198232071c0108467027104b61a38a56823308740ad801d0e8e1ecc1d391fd023209541024119843a04640ad83250e8e560a08cc15b0e8e1ecc1d3801d23fa00842bb8325023213dc1de41198e8e00c4014801d005e0bb40ad87b30a560e9c10e81c7064a04e4096811900ee516c312412d803a47f42bb8029005e25bc00082b307da0b64096421d838e15dc0ad83250e8e008409c871b0b121ecc10e836f07da0b9c87990b685cf008409c821d02b61d1c3d980310052007401782ed0a56090c17342058aee0c9434b8204838f00bc014803111f6071c09583d727620e9a1ebc01d005200bc1eb41c782b600a43a387b3098a15dc2da88f1038d0f5e38c84210cea0f5a131c4970f66098c2db44778b2601444994465850e3aa221cc5950b4e17dc21c404d8b26013408642b788f2015c15b446394862bb408f8ace88ab1694a808d9e8807100c24f443d879a053c0f141d983b21534ad2443ba4722c1a21cc5ef16a90b264468e8e852328fc3728aba82df014c09c813f2685013e7e78e0d01ae3fd48518ebd02de084c3d38813210a0a44027905a8523093c80d82c9052220141a58908886f4aa42a8875d0f6a096c2d98de8874300841d044358d924f32211c07f0e9d04360868592878329240a7875514c21ed4533852d0d5a120483a9175073a0f049b68a688783297452d8a610e5e0f7c2a583c085af1c943a688c711263e9ca3685f72c5a1b3436594dd0c5d05e60bc82d6883b1c949f340418cb201021bac5e906e909a63308268867702943dc419ba946066a13fc38f04fd0c7619d831c82971ccc0a543b98a460ee21fbc38b21090d063e186fd29c10bae47988d50cce3f9a170d0331c090b6e5758b2b00ee0bac8ba848b260e27f432983210e320b6c1a0815505c10d061c7832d164a14fc1a0807f05ca22fc43283f7152a4d2c67543f7865a2c941a0807f05ca231c44988bf10ca29249a58b37196e072c7d3434199f6340c65d8ce915260fdc8b342dba60e0b6c21d853e85b71074983865306421c6416d82e19ae60b8216dc6531ba20b6c33c841d260e194c11382190b5e118c1a0441da60e194c017801d02aa0b6c1c682f085d701dc8ba8dc510be0824110954309b22cbc03f82e5117e139c175441b80fe48fa1fcc4f9056d0f0637683f90de906360c68dc487770e244bd43b588020d121d9d63b160d0dae36494108437415420e41dd9d7a416c70690a308fe3f3a0cdc5eb043505069f88dc4827b0504740406f80de106a05dca8715a501be9778611017601bc40881dd2b36032a05dc611027a17840cd95970a3a02ea0cdc0bf0192184409e85e1017614a40cd87810e02108a16bcfbd1f6612bc6e142a9a3322a02151c02114810a76086870f266d09ce4fe801684d738cc716859b1c2d08ee30c928d0de5079e559872903cd01de2a5930706d64c1c03b86ee831b0a742fc410f831a0f02052c2730bca139c135961b2bda57bc36186c104761c3c36c80b30bfa175c052810e84e7139c2f282730eca0ed42ed82a3091a153c15442a38bca09cc3b283b50bb60a8c154c2d7106a1c3c9ca42a381ce153c37a42738bca1c142eb827305461232139c7050bca175c13982a38a7a153c3f382d70ddd09ce13985e5055109ce2f283c9086a39a42428ccb05fa0a8c15b82af014e09cc16b812c8547139c2f283c90eca39a42428ccb086a0eec13982a307650eee17e87070792332c15983bb014e1f3437744358bca0cec13a4429a3d61db2212c02117a110768368464839b0c1c9474145839a051431b431b8e36067477c856b20aa1184208831a815b55d4056838087fb1c8c44f869087f30b8c364935e87eb0f6c0ea43f187be4d7a0d1c4ab0a16068c2cd87d310a640fa07ec0fd0f5a1fda1f1c52f01950f56682801703a5043609c8135021a162a1dec3ed0de1028e3d091f901450ece2fe848c876301fc9df43ad91de21ea1bcccbf16450dde4618d9686cf399ca9f86c083730c840dc435d8ada110a163c5fb058d08ee0d2823a853f479c9d54287a66a005c8ea41e795062acc9a68a8c82c309543ae41138bee4d8c9b341038a42032a077c34b0292059c254810301de54042518ded006205846d0410382ce058c78640ad804202b41438c2502060e3c00b4103804202b4613822d0e96079c1438c250e46092c089874f118a228c34a8bf1049e094c1d08a7106c2) (ReplayFast.packedGroup 6 0x19cc22c8c93001717244e1400384da01bc1968241102e023c04980030412500c005847308e206fc0fb82af09e601fc728400b8482205c0018209066e046c3c783310dfa02342f5826d0b2201842b885af0015000e12085eb04da205c00184730cfa45cc00784e7001721e404880950015003e2f5881708e645cc43c8091012a112402980610017099436385c912c9000e1208045011a205c120827304da23144518299000617ac04680bd050224ca001c08d04e602f4140803507ca0c3c00580b50122025408d8109020e0cdc4cb80e3244a473c055921d11ea02fc0018f31002a36ac7a9816d0031000e08381090e3601bc007800301221ae435d84f31b8a546415787470e8a078403f852512a2091410181a301ce3dec7678f6f1b66166c3f841a38df21bec0d18692848b04f4048836906e63cb47ab84151e9d068e005809104063b0479e8da31e823ca40b681a281cf1a2c6d48f2f1d8e22ac7a840e3811a0a0401a810911f61c6c09e841300de1d2c048808f099a388c35c86bb074238ac508951928a225441b4852501ce387a05ec30f0df6023414d80e3017a279408480351b8a091415740e3811a024404a80931e961b0c0848270817b023427084f30cfa0abc1228035021202ac1e180bd01c50abe159806e85370c3c37d85eb00de0234353829b055e13cc00282450567005c4d342af812a024c7eb832f1d390a6e04780931c6a0cbc70a424580de01fc046802f076e19841228157045a254436483fc8533090445e90eb102e0234199811b0d4e0a64387857107ca055c14086c904d204f40378017134e4f3c2b48a368533090440b833302363eba139c713061a0ccc08d878f28f21fa2136c0d50481099604880950b922862120c93503e221e4048809510a22504102c08d04ea008412641f183e2371449a8021012a024443c88511056244c4a090a7014a08120f8c1f10d8e24320f8c879105604f40488095012628044288a190676029451b8fe113990506010896c827b01bc0a0813d083609944ae413d924e09041368fbf232e371493886530f5e25e431e84f712a204f40f8424180de249c00b826d02822cac4d3872704821abc3d7895084db535c4934265ac0a249a120c74f00dd050649388bf028200844a68241049b244c41590a712410906139806e8403005c4d39403131507e685c898a834321e44158091012a068410090a703f1080643c882b1376429c0d041418042080445f89fd078a21e440b80a5054206840a0891884030804490421d9b8a081643c88170122025410483310dfa1724aa184e71385080601088bf1056429c48941f990a2270a0d0c091012a06820cdc19b137506864be88511305043e3638b2a80df01bc48c917512ad01be0108913034224d4037890d0122025404981f9052a0804a018921102a21dc3638851129a043c4a041f980de24340108913061e023c049829b041208346e2894c8343098c0d0806f121a01dc10241a1834225040fc832d00de3eec05283d0834307e4493894712ae06844ae821d22ea2462102c6c7129907ee2f790d90ac21cbc240946680df06844ae806f10fa07ea037c06f1282024404a88510b9624d402b893a83f707ec4a38957105e09041e4829883f701bc4ab81f901220254049862b124e25744a085c70be6087443f8919108a20c4120832104f636ec1b383d3040a457c475406f80de098a0d0d36d12ad01be0fd892107923eec0fc8927049a2574037894712ae1cd449a81a111d64d3c4ab41fb849a07e41d1895d0042244c853882d227207ec1328935023e23ac136891928060abc1cb893a855f0824433855b298a449c325866908b219ec4a6426da2ca255a132c021122650ec0fd424d83f2249c04682750499098e0108912849b093449082411062236cb0a893b105620fc1ed915f11d626c44ab424d82ca251a120c1f90122024c4908fe1124d08761ef8091012a171c8ae93aa840b0e4c81542039f063d143458f6c81cf1a2c71240e3811a032c1a58091012627947a487d101c6039c1b183611b4907ee78a90a683f346dc4ab413d92a2023c049813d03f238f471f86b90d02391a09ec95103e2023c0498e510d7204f20fcc08f0d061a1473886b9040507c604a808f1cee39020f3c1cb204d071e91f85f7117a44eca3693bf059a1fec20e90a5033f11ec28a403982ce00e40098dfb0f5e0c1c37a86ef116a16b42ab86d90116124412f4039860e059c01c819f0dea42149c985fc833f0fec676403982ce4c0c3ae87af060e1bd445a803921e649c4026813908c903ee1fd80ca81ef10ec56e405b80b60fbc273901480af0004150404f800200846654049809e00a419183250e22008402b804881b30964126405780ae1b0c04d803513ee578202bc09d033d013e0248053009d012602480d900ae3ed206cc049009f0004af4404980521c449088029064603ec0148323064a00d47b483210e220ea402488010d7a1b5490f40499e0200a41918325006a00842b581f1088e4c72020c0d9057a447413240298052467c32f86530cc200843a380010e363ed4020815b00924b7c01a80572bd1012666588b0808300a42b58fb5233e194c010874700021c6c020804908de332c1a840298e8e00848cf86610cbe00a417e80010ad61c6c97188fb01ed00a60ad919f0ad64c9408c87470f66)) (q (ReplayFast.packedGroup 6 0x40cc8ff40ab83e22cbc07e81f116560a9c597807f021e07dc0fc82010156292455e8b110506152c10193cd125e0d12101d3b9165e003c45e90eb00fe1b2465890f10bda26e409987c884032cac1538abd165e01fc010892b15aa2ca458881fb15fe02941a289db275107ee390800f117a43ac45f881700fe48b49c693cb07ea063410582c683f307c445341f783e20a9c598801316522cbc0fb81f9164a4f842fb83d30eee44a20fcc1f7009207e4010813906f20e2475441f992520e2c6c791e507f6075c059839883ef1e140f8c663004207c41a5815d05b62b520f8cb2f00422bac329867904124fb456a41bb8ca619dc33c871904323efc8cb84f5266210c20bec15d054d040672a85d10506188a07ec0171655011e023817c81d30c9c31c40db8056006c9f94047808e1c2436a86bd0a961384741832a808f1d0439e873f0e3e036c09d801701d22cdc5898751117e22f4463881710f2208489d8893020205746288d1b1a12454ca01804703ee34442f794a92966494c1ee8561088a03f434495b68203036c0748741002e00840ae8c0681d31d0406d80170276008439e873f0e3e1c24074855d02ba1d4445f88bd1192219443c8821108a160c36a86bd09b217242e181bb0bda49241e9810115ba350c6338a251a52335c9f690f71e2617fc20b823301ba0a5405a4101a1b2303c62c8ccf02024bac187911f25b903a60ae81f7169d036e0fb815d01b61cd439f943103e21cf45b287410e3e1c2417486d50ad20a9c35e826f09b21494074848103f6404c85f8c6b03f23512074cc5d1a5a0c3c07441fb890207ec8a590131a7631940fcc68708ba0c3c98540db83e21cd439e8b650e821cfc59b8d0b18a6344c68e830f05d2193406d82a683ef1c2438593950ee63b6a0f8c735004207c40ae8c2283e3008439a851916f5078613e8db4834700ac00d822a80df3924037855f1ca5058ea1382b682c31c6405283d12299030e9b6816100ee1d5406194af2ac218520b0c16302c240b20b1c6f50f6a44fc384867721ea1d749b686ef205a096410491b70eaa4da401085330d9201dc0d18163023658fc084813908fa561416a8337103a224c2d381e10c6d058e0d1913f0e120b3c37a87b50cee43d49b686ef260e40b43ae82590eaa4da48ba807703e23fc40b18a992b0907c689f8709059e1bd433b84590eba4db43779307205a09643aa936922ea1b2403b8163057507be21c85a708ea2d2a0d1c1ef227e1c2416786ef260e1d7481682590eaa4da48ba86f51492068c0b1c80d02c64e6a0d1c1ef0dea1ed489f87090cee43d427b936d205a1d7412c91b70eaa4da48ba80210e9601dc331898f2c7e042409c847d0586068a0f7d13f0e120b3c983880683c326cc08989ae8187030c31341c980fe283456e85f317d20fd45ee41bf801e22fc40b8ae5245a2c3a08ac457022903d637580f50efa1dec169810325c218820d1c1e3164a2924b2c8dc11fa21acc135415d8daa56d4983815c817b0fcc41c80bc834313b472a400380060b5a0cdc0030a710636001834e82db000c1bf40df8006037a082c0030209054600191bc8283000c117413d80064ce2083c003238d039e00187be81c7000c3dd40bd80061ef205ac00323c102ae05a80ab0cc60a9c03f802110be0b9445f8817017a0834071816706f248e455e83d92846322a071c663054e2cc442480b5017a083433182a700fe217c17288bd21d6059c3908abd279a10f43648f750f9102d603f80bd0d8e039c38d85e90042038c05a9109117e0c6c8748b2481cf059c33182a700fe00840738bff17e6152c08381c917ea059427380a505a20542083c02106f1039e0b3807f0042039c20d88bf06f24e8a073c663054e33ac08f91888157217c10480ab0d8e179c38d807f017a038e33182a705ca02d445f40bd80422b5205ac817245a2bfc71c8abc8157217c104807f0042059c1bc8663054e0b9445f93a315a901960328290814711cc1f2409587ce0c5c396855b0bee0bac91740938ece4db45aa409184ba2d52047c74f117e205c9168b04811b0e7401c406f9c920a241468fd880c31d842198e9480831a6c12340298146084a00cd1d500fe0a1a005c6d50319000e0378003117e002c007c07f0ea5002e48c8003117e439403740038042002c001806f001e082400c824d00820c6420d84230642282439280291429010600782090016093409e8413002b02e4021400f801e00540058817027a104c037808d03de080200ac00b0006205c03783190836108c86f8992801f000c037800f1056205c09e80910029003e007842280330254048887910a215fc0058003027a104c037820500320684511841b008500662bf800b017208140d0400b801607c200ac0151e56429c0a0401592e2500c4cc400f9056205c04880930df20ebc198897080172434363848b1299000e131882b065a429c001800b12be1b1c10e81f88017000c19682411056003c104800b025207e2005c2410006003c14285eb1056429c037871b118a21540468017069601fc02489bf03d61c94005845908e6119c23083e5136e10444a88239090243543c584c10a660bf403980411bad002e41590a70bd621e440b8091012a324c8b9800a801f20ac853806f065a15fc43c88171132024404a83370662500c08d86fb0dfa26640cd807f03f2) (q (ReplayFast.packedGroup 6 0x371202ac0ef01262d4c42f805481df024c0778b4116a62d44005808d169e1b1c1df84351585023603b800a80ab008456d808d00a903be077800b0c56024c5a98a1700421d4445f881715b612a40b38f690446046c8a98af081df024c5a9802115b6039e073916f1669024e3aa80fd1682019c00584a902ce1ed40a38b51090241c435680ef031d002e0108adb001645d4005809301fe023c0058b55169a2bc4527830f07be1f0c3aa8b4081ff4da4005408f80ce2c5a005c067162e2d345a9800b00ce03fc0938055160a008c190812b027a023c59a8ac3284609ec1a28efd149e0d9c3ff8ecc827b019c0118b5500aa003c45e90eb169e1b1c5a08ac305de48ba095c06700462d5402a800f117a43ac5a786c7158601241a290911681049e329946301fe2cd409390391585049e0ae8b55024e2bc44de82e0824f194c84b80ab02ba2d548b688c710ea2d04092d30702aa0d9207fc02115b5002e0108adb01fe08245a9922d103e23241d1800f00aa002cb0b8b5481ff2d4c6e28055127a2d3c07f86c7008e07ec5aa40ff80aa003c45e90eb169e1b1c56180491682585404840e98032505a047c6c7169d019e0338063011e2d3c3638ac2811f006407f806713fa03a45a9813b16aa1c8403f83cd1252023c10483010eca27d49cb84f90de61b5c1c480fb245103fe07f802100ce305436383bb16e903fe031806681fb030c5a740f5a0d63794257907281d345d403340e7823e2cd2046c0fd15e1019e8db8b5300a2015600b8b4e80a340e40dd403780420232011d3570ece00a400b80370172008c00b80a518c6011c2f586d513520bcca2d82e918b231bc05584810ac253342228c670bda0dd42a592310f021f74322403780321b5401480171352011c01085eb054238e400f805512de109c17986ed0f521c2c29e94f101ea07ca019c661005e0a0407495c10351007e330802f003e09e40ab83d0805b280c330802f003e07640a686df03c2032a014c34b002e2c6c12e834b002e2d8c39383df006600a43a790f1277e380445e88c90a3606d44108845082e0b0406e805080530d2c3a5806705c600b401b822d0dde1b243699157041200a41c380aa805b0d2c00b802c80cf019ca7b405180a21b3a033cdf71081014641d888701ce04f4033835280670d2c019872700a20fc4a7b86c91082230491f86af00c324b4055405187be1c9c51d80ab0d5e4efc70085ed19dd00ce1ef8727002e1d2c01986af0156008456f8037045a1a0c9af915705c608241c3403787be43dc3cd92f68067005c1ef87270e9e4efc45e90eb16ae17cc1858b4e805b008456f40299b8a005c2284023935231cca2d84ef0d5e31ba00cc2031afe008c00c87190e2e35a40be8d8c8047096401440199afe00a400c81c30316008c6c6871b008e00a403987190e3a01fc0ca8d1f15623094639811f02ee1f6497b40239b1a00b46bf86c921de00a400c818b0e321c5c38d871d00fe3a540198037004605fa01bc41301fe35e46ab82bf119900ce01482591ad100b63648d7f21de0f4c014801904b2062c07580ab030a022c9a1801d006e0144129802d0f26005c01986af024e35a407f80611aee357c6ad8d6d08b605b2030c2bf00c204946a9406183d24aec3fa87ef10dd00ce07f8d591af635ac6b882351ac500b601480ff0e021c1c1a5807f1dda0e0200cc71b008e1b2438e80190bda00cc0308a0d015e00b40954061825600646bf802901fe4e4c03f80870f9a0224030412b803217b438d80470d921c646c6842f0da60f2a093c7190e361ac435786d31a3500ce6bf81271ab900666bf8033024e35746c68d7f024e1c6c01487190e2e1c7400c81832515049e014871b0e3a062409c403383ee1c6c02380290ebe1c6438087050156049c6c581691b0a0144095847921b600cc2d8831d03dd05a638d87191b12216c59b845d16ad049e38d80471afe00a438087050a4659040fc81831b1a362c2da807f024e05a20fcc7190e2e1c6c38e817f1b1907de3af8642805b0224014cd51040202ac0148d87096a3632014c201015635440fb8205040235440fc875f0e321c6c27b8447140a00b46aa94271ad2355c6ae812500520ae43468d66840b03fc6bc420381fe1bba100c54703f303fc37a4023830e008a0fbcd85097636320bfc0191ab905f63368b6082d31c6438b83d4821f0f9c5f040ffa45603fc17a85fc81ff0c243768703242202ca055c17f01fe1ed405540ff81fe31340b48cb903ee2cac0be802117f61b1c5d480ff1a020c14087417fa2ea02aa07fc0ff02fa2cc20b4d1b7015503fe0b48209015603fc010933d22ea1b240bf8ad522ae2baa0bfc0ff015605a417e926f04121c5c0bf8e39033713e4189417f815603fc19e9175187600845f2933d0d9205f40bf94bf254d05a607f867f021f02ac8ba933d05fa043c3b18169056209bc35c825f0a060e7c2684169a67a1b648ba82fd24de0a9427886c30e1219843ac8247148d043e17e926f07f240d207fc0ab01862cac0be860f165608040fc80ab021e25848ba8cc9170203fc36486ef1cc21dc41718ba7228a2e9207fc3df061e1ca432692a722ae235446b88db041e082c33688171166209444a88450d1e454c07f8f71083211040b485990362066a100c0210f3907e605591b7172e043c0fbc0c3015507c610685aa81fb) (ReplayFast.packedGroup 6 0xc84a9691bb29b602141fb81e48063016c09e80310b46013c07180e501e20c4a027c031123e013c099840d027a000402d80210222032c4fa81e4819716a43a38159071e0dec70c80d906bd013e0998031123e1034630805a8063016c13f813d0062087c17c80a90a2100c60eb805b0716013c0ac8747019600c42bb888f01f64c4c1d340cb80b6013c09e80350aea075cafe80cb09363f1c1f187cf270d013e027813d8266016c09e85ed23e2002409f8b630be62d5a09fc6c7109a17cc566413d8386016c03f9299109a2d5a088c13300b605643a3856b29624b8408881b28267016c09d804706da58042f5849d0365024e016801e80b7005c4a7801f00b6024c0eb81cf1676007a049c0170125016e00b841300b501a603480088263335c1d98d46825f139c9ca86c103fa50ca088c5e3022104ae6d385bf1be101f691a86488033006403e4127803206f2088c0190811017600c805c821f00649984101803238e2043c0190aa501ae00c903080a72c0408f8ad0805b58e401640338e660d62016c02100a6021c0198017005a04ec02d402d810e41540168033002e3034836800908ce17ac1ea8751117e21e40874053965a119c2f5858b053a573a019cb2d14ae021c82a802d006641b40048053299e0e12029c06b16922da40808b0c805b014c23391ad0e1e00b40d64053ab9e17ac1148053004204fa076c0190ec901ae5838c6b1a561f046a44033a0da119c17480332b9e086c8d680450792575c13b8571025601aa019d06d20aa0ba4311808708ce17acac881271a0a514c09795cf022209dc233905500660a042a388031d7603b2097c3a1025a078c7d2412b8bd6564401989e6824f00642f58467010e005c998927100b5043e5ab912b0a6613f426c90d7168900b6908802c820358d457c40878a8e040423385eb0042021c0864101a0aa119c2f584fd09ca138442f84a71471021e2f584672b220e3cae782ad025e280c2c58087047e07ac7098e6b234a0bfc3cc84e1046e1f8c35f408788ce021c2a484d681d34ed41a2827b076a1f3429340e3a76a10040dc40df8bca0022062c6f90e421c9c1988bd8811b007c32992fd003e3714062801f24e2194c06f80470042304431e80e3011a1b248cb804718223714104927108b201dc0b08751001222fc45e886521d603a2046c6531b8a02ac37888ad011903a6023860b166e3e4c4d040e3a4e211646e28077008e13b477a95430d9202940048751117e22f443290eb0c162cdc7c98b3e81bf122c00f40c58ca6395436983e12abd007e00b801e812700a4622401f803e016e0148af4803f0e5404980e9003e005c09d8101117e205c99a916f079d007e00f801702762d8a00fc01901be179c02d8009002e03a4062809322da22fc45e8817105644ec07793912806046c7b49331003e44cc30082a8803f2ed400f8c9c81bf005c57a80ab002e024c062805b0012043c09d8101118e224c45e882121d622fc43c8727061e26ac071812716c617cc8cc80de824f205ca01882b1a8e2f0400f8b0681c702ac00b809300b600240878b5707460c3c393813b002e040445e88211356231c44990eb117e21e45b180df8be64eac7c989f3204e0fac1f489ad0a6a037c071885d23921fdc2e385c50ace1372087c13b002e040445f8817120e48e49c88009002e319c619947b0be60f1437e830d286d04068b695ae81ff0324098405b8ada4b84022944500b63fc2074c0e9002e04ec07780ff014a2c248cc8b6281ff17b407480a5018d03be00b8af481d304ec00b861f16c603bc00485f313e6503c21740c58276005c062839507fe2d8c5ab80e900120f34afc813b002e4cd45b1916d117e205c43283cf25da039e073800881df005c5ab40e9a2da22f487589f3080e3e4a073c0192299031600c8ee4812700641ca8017060e04ec6128bd7015603143d78c210d5e17a491893310125031656e8307027630943d78c210d5e464445e90eb018a0d2400440c5814a043c0a14093867e2f82047c1f52cad023612b8a3481070c3c1ef881880cf48b418880fc803f0a3c215400b8032020a004c00b00124da400f80928017053c005405588ba02aa00fc019011a023c02a801f008e2d54005862b142e24f45a786c7158617a41418e3916a2063458240558016008402a8021003e019c5f4804716aa002c00b800f117a232436390eb108a2dd42a585e901d22f74aa293fd2719007e005801f00124bc450140098012293a00fc01901ce1b1c00585e70012031400f8e3914c5007e015800b00ce008400f40c581de00ac073801700ce003c36388c9108a002c0048b93148a31fc062854b08d256946f481c327a608ea077c02b01ce005c363800901de07ac53140ef801603bc0738017001e22fc40b923902363da491683110d8e22f43158a171c1e1564792864d018a002c0338b5501fa2e6c66981011bd103f64648845117e20acaa2924b2a7a343a077c00b0042019c004898501222902073c00b00ee002c01080670012286c55180919406007e00c8553110204cc00f405580ee3052004c02115b601540488767015600840b3800b0012039c07740098436002409f40ef81de2d4c048800b00ce008456d8b17158601dc8ba8755169e2bc40f88b4081df015405594290015024e0468bbc80ab03bc0498b53001601543588b4f08da)))) (q (q (ReplayFast.packedGroup 6 0xc042800500ca022400789491636005c00f8080811300a4077408187a60d145844065808e00145b1401d873625ec001401780fe1c84001828503aa0ec470087970a3606d400b4003800600746e2820927da021200ec003003a3714113821904120194023807f0ca64e4c0428081166e3154390808906621bf43a888bd042e43ac23580088113007403f804718aa207c464916c8103000c93884590102207440f886b11921bda040c003003a3714104927108b2011c03f80850042031419886fd02a500760018dc504120074040800f117e219440b8085011211647824089a4e2000a040c085008e020400788bf102e000c0108dc504120cdc16580ae8103000c0328b37001e22f487588bf10f2205c04280210ca63714031820906621bf416e81610011007600e800280cf0b040a0406580ee000e0018031800a2ce200fc8bf102e019a001c047000a029c0448ac716c6028c08d92db12922d5c00f838f00ca217c1e98b5f00062d14018827f1e1616a40cb832101020d5a00fc005003e028457a40898146029c08d843f000a2bd400f80290112306a053c00500424cd4051d16f010b0084002808515bd0286a6b8028810b00749838653001e22fc4328047004201dc6e283650cee0f5c22c808515ad000e00788c700fe21d400140858c161604004855905e101a600788c7112600146428069001101d62f4810e80d700145ab406996c6409c0984061805a0232013c5ed0047587c004401da136023200bc0dd00d50016030801700460bf4002834d007500160118017001e22fc03f801d004e08249d1811b265611640f5821f000a0184055845d102e48b458040058bd65644002405389461e8c72a403ba76a05ac13d83b501d20e9406084e10dae14f42984027802e10fc01182fd019e005c0f5802700c20074196803b251e014c03485eb08ee05bcb2081808077008c17e80cf004e018400e832d002e01d40298049007501d617e85e90a9601f40c04069802e008c17e80cf01420f6442f81eb004e0184055801d065a003c4638893117e205c03f8053093201242f5800901a601a40c08533080a03dc08d858d0146360a034c5eb03c602a4086893309ee046c0af80f7135e071c4d9402780460f344948301272e03b44fa84f9004d01862a3926f0045014e023801d065a005c0118061150e02bc034806507a60f6c1a28053148901a69aa8b3680c3007400b800f117e008c9d1820907b2003c45f8817247206da00ec0610042005c00788c71126008c0f582fd10be01a4050807504ea139c0b282f715ba021400e80a9085a0d74221848d0156156429981ed0c5e30242fb8c00810b139c2f28cff071a265c2eb82f10d3245e438480ac80eb005c01182fd0042018403480a100ea09ec1e4943d062647340538303016602c203ac1ab0046005c17e802100c201a40508085000230dc0438add009207ac05a81c900ca1b241e988e10e8e00d43f6807502b658a41bd40b5801e22fc0048865037e2cfc338860a8143174c0f9408580c2008400b885f0046003c45e913b21d601fc9bb80ab15ca0024050808517c642945ed40a197de429458a4085a71a03342f68cef05a901a600788bd21d6008c331809901364ed466592d325e226544b989772c3611341944061802e01840114065801e22f4875807f03aa46349d286c900d101861e682f925c60e24010922900720fec15185fd0c62243a011c023002e003c0308013060e27f41c488bd21d601fc42683490012050c1e9812f0d924e642f680c680c31b1c011813b1599016e2eb8008809f11f400440238042013c0118944809f1b1c0118ab90d8e011c56686c7156a005c00788bf102e1b1c188922d01fa2aea011c663009e016c00b86c7010a008c05280088047019400788c9108a231c44987d700fe0d2c1d18023204e2e8c0308a68810b016c426406b858202d2030ce8f261a52640e581e701c20afc94c8175038217c405e405b8cc6008c00b8321009e01843a3805b1ed23be40ce8119026a01ac7f580f880c30294363805b001200b40558017001e2b0456688bd227643ac45f887928ee180406582cd2319016e02786a5014a1b1c0048017001e22fc432956d25da2afa027c04f00b6198c01180170642018403c80a1005a029436380ab002e003c45e913b21d622fc43c807f010a2b3203cc079036502160048085231a28341668ac1019715843fd917d033e435a050d2f104d2280a030c6c700c2008406d8091002e217c331801703660e3c03f8023014a188c844808580122ee42f994e480c3013c02dc6c7157d013e02785e9002e003c45f88650afe011c3318375014a0024a5e80ab1f2a37a40188628809f1b1c4268017001e232442288c7112622fc432807f0afe011c55d8acd028a029400494bd1b2a182c1be89f28063016c018800f117a43ac1c78133009e0c8478583d3010a46342f68f0100fe43c436481db11fe00244648845117e21940e1841916260184a5e8b1a810b016c1c781330062013c1908f0b07a609fc01081db11fe003c4648845117e21940e1841917e227a404281af0156002467094bd16250216099803103b6016c1c7804f06423c2c1e9800f117e205c03f81c322e2046c19986f91c022c82027c159071e076c05093250c76008422680ec806304cc02d815900fe00c41c782b50486) (ReplayFast.packedGroup 6 0x19dc1b28191011a1164029806500c2017c02e406180ee097406f80a1013e025c034405f8096048c8ac80ab219d0176025812321750126916802a805f17b42f98022801f0244017400b801e097402e8077000601d402486c700be002c030404980ee012202ec05d0112018a02ec00f0036097405a832d00ae165402e806300e200c4014806502ce1b1c0018dc504120234a60915701061d24702811d0bf6019a02ec0b504ba00a402b801322a6018c40a90eb0e5a1b1c00180c122a6207443595710d8e11649388002801f0c8405a832d00ae003c031805d00e1003e4fe8063064202d4007807900bb09fc36380030ca64c1c02e4079865a015c09c807903c61b1c001844b1d25030601180a10bda0ce202bc0572ba21d5403f40bd9ef243342df90c6816f37f42df8e0880ff01fc031409d813a028a024c0030d8e012205ac021003d02b67088ddb1b61016e02d8fb71f9602b46de405b80b602d40558dc280b736e40588fbc809b024c02d4007834200b400384710099001e2a3800680d3189c02d40378bee0f7c1a040078eaa030c12e80070696152c299802126d243cc01b8069017a02dc54e8ab1181629045458aa7061e17dc1aa94c126c208b44f840b784ba02dc5f68c2515ba303c1ef9461014a052465188d6816f1cc412e830f016e2c546948d2f07be072c0e28683209502de12e8b6316ae052418780b707be2c6a05ecb471a96350c6108aad19ba17dc1878149227901a60028b4704ba2d9c5ac85f713ba18d444590eb22222c72003d175000d00de1ce88b4800f030c57a80070a8e0012003c54b22ea31a412e8c750eaa2d1c2fb853326d229ec01b8c47000e222c44b90eb108a4d9cb2f9498809b01cc0028002809701a402585ef009900be05080df1bd6028c01781a6813f1b5c04f8ef48013037c0508008815712c405540b9895e02aa05ac4b3015502ce25c80aa816312f405540ad896a02aa054c4b70155029e25d80aa814b120405540098bb60022051c5dd001102862738008813f13a4004409b834a002204bc57b0011024e2f18008812315cc004408d8186004a045c0990205010616f8040808f011c68f40898d8e0144001408582f202aa021c455015500ee06a9377007640e4001403b81560294004827b00723aec03986ad0c9a0214009803b041219cc44e886b297900ee1e489f5017200ec0214039a9ae0e541ff807d0072020405583cd060240e4038813901da022475784fb02c6111c27a939704b20dda044c0ab0006021622e801281030f34150407f8d8e000e0018b6080fb000c52b4079800604b2039c00316c901c600191d48023000c008406f80062eda035c0032a4101a6001945880cb000c5ad406380062b2a030c0031741017e0018bc8809b000c699404b80063522024c003171500c60018b1e8057000c586402980062da200fc00315c500760018b488037000c57c401380062cf2007c00300ee01c2002c6ad0155000e001800f02520014001843f00c10016009801b03c60014642800300c201fc7e7401b800600669788e6107721b641d6400f8036006403b800f0042068a00dc0190036008400780030bce004c043928f1cc2152c0ff83d10612095412486b90a520244200901e8037004c03b80290006001404689a90a0d0066001801b012601fc00d82cb003d003e001806100fe4214007800300c2012400e821f00fe0d2c010824b04aa096400c954909061eac0ee40198006018403f800f005a02ac024801d04b238342f5801300422474201841f087a006200fc00500263214678401d8006003c1108215000a253c501400f800617ac007806100fe00b4024801f013e0c7c01582cb003900ae001802d0b4a02aa00ec0030bd6003c00e801b00c201fc0168013000a022c0758649195d007e001806100fe00ac73e8003005a4d0c00f402b8056000c030801d008a17ac00794570fda00841c78a031cba378c11f82a1054a4d1c1038faf13a256ea015c0030bd6003ca2b8061005a012403982a100560aac00f838f062a280a015c0ab063e182200fc021000600742f5810d001e0114080801b00c200b402480ab0026001403e84f3190a078c513815f047251cc145932d00d1003e2a5800300c214cc007801b000a007c46388930026321431b806a803f0074001804500c200b40248eb3003e13dc22c8533001e231442a807f01560a140b3838f2a52130a00fc003008a00b405580610bd60084ac894e90b2604343858571071e012c0bd8d22803b000c030802d009202ac2f5802100be11cc4fc804d0e161c4c093401b8916000a00bc56d0011004e00994530005004e00b8009000615b400d8013003a003c45f882b071204ec01083070072138c649899706ba3b6c23981990d320c9411e888f00f229141e9835b1481005e009801d0712005c09d80210056487418380390062536c2de800f117a43ac00180050bd600b4055801f0366074c311823901a213dc07a402b802e00140188ac7005600c6031801c8057008400e838900720c1c2de8013001e22f4875813b0006001400f822503a6188c82182971cbd007e0028aa706922ac200dc01d0712005c0018021000a00ac04d801b012e528c1158967060e01ba009c013003b01840014017879a0a84001c0172072000a00bc017000a294c04294230061005e0019039003a)) (q (ReplayFast.packedGroup 6 0x3c00c8005001a019a00ac731061e156c0a480a5130216ea002c02b001e2bd4003802b15da0974015800526ee1b1c01c8b8c800b00643638055000a193412e801b26f20054434820906e1006e12e802b002e00e453e401580aa00ac08f937910da207c91c8039187200545c6400d80c2003200cc00700d2005c52088f915ba072c00c8ad7008a04e400d8e93003a029c0548048803b072c2c388e510ca007200dc00700d2005c52088f915ba0974015800f266a02bc231801f0d8e1cb455a926f267a14cc36484291d1d0066007825d0062004c5728069002e290456e802b0032109460783df0d8e2dcc301926e8033001c034801714822b74015803717ae2f3c12886c70d924cf45b54013806200ea008c007167d00265258007809a006403e8007001201c47d740098012001c041807d002243cc2c74009800e01b403186f4800f005c00980410046015c004825d0246012c4ea80250052016c0038fd11b5e006a011c057001209740918013005a37b43d19501004500b600b805700120974091801300960094014805b09da001c7e88fc50b7e3cd2014c05700120974091800f002601fc04680870122029400290c0804b097400780130012012c02b8065010a02340028086802701f402b85eb0b16117c00984d526761bb2009c541002600b403b870d00ea097403c83c7002e00b42f5810100ee01d403e858d1d8a084402c94ad11de00a413040138bd601f44fc858b08be16340848099006a01dc2768709005a0a04361400980fa00b402b80930012009402780130136149402184d308de1354138826680870094009809300fa010c276858a8087015c021402580ae01cc012804300ae16ca039c05704ba189a016c25d00590196091808500fe024486090b501723842016c02b005a0192031c5eb0996018a032c05700ee01cc0328043010701b437a406580ee01cc02085eb0e16162c0328057000e428c04790bc80c701f42c5406186d600ac33f87670d92020c37686ef01120bd403080632039027e02a864d0685018e3b480630229022628f905308a61282025c04b0bd601f42c64011ac820042038c189002101b612d801080c3093c008404b805a015c0268185008600440c380f300c100e600886c700722adc008803900e20224008926f0a6600e40a78af30022012c01c806d14850226008804d24de14cc99e86c905fa012c01c876707a60f6c04f8c35029e477c92f80050226020c0228089005e417204fc19b0201027611982c10325025e32683df061e1cb4a60911106aa1bfc4798d390416083410788d5046606c406e881722a648ec0828e8c80ff01fc5a1405d8c9a01bc02e806b0ab622cca164095a6ee298200fc0af08c60f7c00f40918bde161200fc01f0175023e00f8136811b007c4ee40038782000a045c01f1815005600f80148113007c0854087803e3212041ccc90005020600f89ae80ff007c4d9407da022000a03cc01f20c101de89f800280eb1cec00140738e6e000a038c01f15d101be00f8b1480d7007c5894069803e2b4a033c01f1635019600f840a80c7007c2074061803e077a02fc01f1515017600f8a8880a7007c5474051803e2972026c7b50005012e1cf80028093345c31b4045803e078a012c0bf0192148401240418bd6015ca808ca4807710dc00140398722000a018c755000500ae8ba800280530104377402780aa4b9a012c8b90025008e0118025004e00a405380b71b5900a685485bf1ec9009e05880a90255009601280b1015237d2012ce09014e42ba011c0ad099e02cc05e401fa36e000a00ec0b10591006e00d95251555006e30085f31535005e9b4800280231d74001400f8186000a004c0990139000e001848b0011000e03f825d0076000c007802907b600aa007c00f0061000e007803104ba00ec010801f0012015c00880170096000c00e8029005601942b0872b0622585447988d50cce1994334932a802f002412e801b0076005c00885eb00ae028401180a3295e45dc04580248037002400b85eb0142008c08b80a2801f1ebc004802d039a002404085eb28a603fc12e80570916000c00d84a300e6009c0258123001e0d2c1c49073014a1b1c037400f8012097404085eb28a603fc013803900e6029402b81230096006c251800f073641ca01cc00900ae0072013c057004d003e007807c804f189c011c0a10025006e02280088027005c026400f8012015c014806500360074b1a802a8017156c39587948013002c001805104ba014c1d1805d001e00e4004806b004e008c00d801300aa0a7c032402380260174032800b0006002400d80530042007c013800f0072025400e80230061009e12e80288013097401480270012217c039402780a6003c01c83db006100263948021003e003c01c805d00a60e8c00580030d8e009c004876f11aa236c40b882b108a012475b8031082e55141059124801306642f680090be60192013c72900a6008400f831100ba0eac41888db00ca48bc0e8876f004e007202ec00b002301fc008808680a7002c03f803b0055008e149802280a3002c00186c726ee018a007c07f001740e40288053024a014c005800f00a6002c12e840b00d6426c03b8aa50ca6113c6f080730cf20234aa1808f022a00a426c92a711aa21e49d98064801f194c00740538ca64c1c12e80772136) (q (ReplayFast.packedGroup 4 0x340084001800a005c00c80010012001c00a4001801e002c00280190026006c030800f0016006400280550d8e1934398801700060004530805114ca51c401780968003001c00c830f04ba4c2c2ae82bb0002039a00dc25d002e2964007800b000a0064009c11f061e009a006c00700d60034004400b801e001400b801900260024003801b00621934398830f04ba005c00e805300ba002ca148815280a014200ec01b0ab6193400e855b04ba005c264937714d1007603088a129e9006e018825d002e2a7c037806122ae083404a4013800e00c4007800504ba005c00c801b023e007c037800d298e2074435801326f204e404080450cd63a4a00dc0070032001400ac25d00d60034008400f800e001412e800f0056005c00c801500620074011801f0035008e697800d00dd007e08f8731061e156c0a489810faa208c438817302e24524019859f0b42035c2448107241e01ec01e803f25ca0cd200ec0070e620c3c54b8ab100be240c0458a9d00c251c49e78193013a156c46a88d711b608c44508817104a21cc422864f0d12454c0a584190b3a048408e80dd0c0e054200ac015000e0064002825d001e005c558805f00c24f3c46a8817198100560038005001e006400a801b80d6003402340158032001412e800f002a006c0188d2e8037) (ReplayFast.packedGroup 1 0x42013447c80070002005ca938139008a0234748400180320014187800f0016000404f825d002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32902 : (runProg 6 (evenMask 217) (s32902,get4 s32902 0) p32902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h108 h116 h117 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4567,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1590,Z5373,Z1590,Z1590⟩,⟨Z2413,Z6871,Z2413,Z2413⟩⟩,⟨⟨(R u84 Z181 84),Z3752,(R (R Z7761 u28 28) u116 116),(R u84 Z181 84)⟩,⟨(R u117 Z1067 117),Z4820,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1773,Z5514,Z1773,Z1773⟩,⟨Z2619,(R Z7036 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u1 Z398 1),Z4022,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1223 120),(R (R Z4969 u14 14) u78 78),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5701,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u121 Z2949 121),Z7262,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z578,Z4282,Z578,Z578⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6582,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7394 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7633 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),Z4646,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1634,Z5403,Z1634,Z1634⟩,⟨(R Z2449 u79 79),Z6920,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R Z268 u14 14),Z3787,(R (R Z7791 u44 44) u108 108),(R Z268 u14 14)⟩,⟨Z1107,Z4876,Z1107,Z1107⟩,⟨Z1814,Z5559,Z1814,Z1814⟩,⟨(R Z2661 u116 116),Z7122,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z460,(R (R Z4067 u14 14) u78 78),Z460,Z460⟩,⟨(R u121 Z1274 121),(R (R Z4990 u14 14) u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2012 71),Z5782,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4334,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1443,Z5245,Z1443,Z1443⟩,⟨(R Z2213 u44 44),(R Z6762 u116 116),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3352,(R Z7447 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R (R (R Z7693 u28 28) u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z948 84),(R (R Z4735 u14 14) u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1674 1),Z5435,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6965,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z3860,(R Z7830 u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R (R Z4928 u14 14) u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1842 u44 44),Z5609,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7175,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z493,(R (R Z4091 u14 14) u78 78),Z493,Z493⟩,⟨Z1336,(R (R Z5021 u14 14) u78 78),Z1336,Z1336⟩,⟨(R u120 Z2062 120),Z5837,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3057 121),Z7327,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z725 7),Z4390,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1498 u125 125),Z5292,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2313,Z6790,Z2313,Z2313⟩,⟨Z3412,(R (R Z7475 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3690,(R Z7735 u28 28),Z88⟩,⟨(R (R u84 Z1019 84) u116 116),Z4775,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1743 102),Z5481,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7003,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3947,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z4947 u14 14) u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5642,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u120 Z2860 120),Z7218,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z543,Z4205,Z543,Z543⟩,⟨Z1372,(R (R Z5045 u14 14) u78 78),Z1372,Z1372⟩,⟨(R u57 Z2095 57),Z6206,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z7367,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4442,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1562,Z5334,Z1562,Z1562⟩,⟨(R u126 Z2377 126),(R Z6843 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z7533,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7599,(R u1 Z7 1)⟩,⟨Z864,Z4587,Z864,Z864⟩,⟨(R Z1600 u79 79),Z5381,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2423,Z6875,Z2423,Z2423⟩⟩,⟨⟨(R u84 Z187 84),Z3757,(R (R Z7766 u28 28) u116 116),(R u84 Z187 84)⟩,⟨Z1079,Z4831,Z1079,Z1079⟩,⟨Z1782,Z5520,Z1782,Z1782⟩,⟨Z2629,Z7062,Z2629,Z2629⟩⟩,⟨⟨(R u65 Z418 65),Z4042,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R (R Z4973 u14 14) u78 78),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u7 Z1981 7),Z5755,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7270 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z586,Z4287,Z586,Z586⟩,⟨(R u84 Z1425 84),Z5215,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2180,(R (R Z6674 u44 44) u108 108),Z2180,Z2180⟩,⟨Z3320,(R (R Z7407 u44 44) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R (R Z7648 u28 28) u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z909,Z4665,Z909,Z909⟩,⟨Z1640,Z5419,Z1640,Z1640⟩,⟨(R Z2453 u79 79),(R (R Z6928 u44 44) u108 108),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u102 Z292 102),Z3823,Z7803,(R u102 Z292 102)⟩,⟨Z1114,Z4887,Z1114,Z1114⟩,⟨Z1818,Z5571,Z1818,Z1818⟩,⟨Z2665,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z470,(R (R Z4072 u14 14) u78 78),Z470,Z470⟩,⟨(R u121 Z1280 121),(R (R Z4995 u14 14) u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z5796,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7294,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4348,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5253,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2232,Z6772,Z2232,Z2232⟩,⟨Z3359,(R (R Z7457 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R (R Z7708 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u84 Z997 84),(R (R Z4739 u14 14) u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1692 65),Z5441,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6972 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R (R Z4932 u14 14) u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1851,Z5616,Z1851,Z1851⟩,⟨Z2825,Z7182,Z2825,Z2825⟩⟩,⟨⟨Z503,(R (R Z4097 u14 14) u78 78),Z503,Z503⟩,⟨Z1340,(R (R Z5027 u14 14) u78 78),Z1340,Z1340⟩,⟨(R u102 Z2069 102),Z5852,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3069,(R Z7333 u28 28),Z3069,Z3069⟩⟩,⟨⟨Z775,Z4395,Z775,Z775⟩,⟨(R u126 Z1535 126),Z5312,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6804 u116 116),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3422,(R (R Z7479 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3712,(R (R (R Z7744 u28 28) u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4783,Z1023,Z1023⟩,⟨(R u102 Z1750 102),Z5489,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u54 Z2567 54),Z7010,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z3974 u14 14) u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1203 u20 20),(R (R Z4953 u14 14) u78 78),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u117 Z1911 117),Z5670,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2865 117),Z7232,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z547,Z4248,Z547,Z547⟩,⟨Z1376,(R (R Z5056 u14 14) u78 78),Z1376,Z1376⟩,⟨(R u57 Z2102 57),(R (R Z6386 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3231,Z7377,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z814 1),Z4468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1571,Z5344,Z1571,Z1571⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6850,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3471,(R (R Z7548 u44 44) u108 108),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R (R Z7608 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R Z885 u20 20),Z4614,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1605 u79 79),Z5389,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2430,(R Z6881 u116 116),Z2430,Z2430⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3761,Z7776,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1086 54),Z4843,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨Z1791,Z5531,Z1791,Z1791⟩,⟨Z2635,(R (R Z7078 u44 44) u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4058 u14 14) u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1242 57),(R (R Z4979 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1990 7),Z5762,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),(R Z7276 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z595 u108 108),Z4310,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1429 84),Z5226,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2187,(R (R Z6727 u44 44) u108 108),Z2187,Z2187⟩,⟨Z3325,(R (R Z7419 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,Z7661,(R u65 Z32 65)⟩,⟨Z932,Z4674,Z932,Z932⟩,⟨(R Z1654 u128 128),Z5424,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6942 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3833,(R (R Z7812 u44 44) u108 108),(R u7 Z305 7)⟩,⟨(R Z1125 u118 118),Z4893,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1824,Z5579,Z1824,Z1824⟩,⟨Z2680,(R (R Z7154 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z482,(R (R Z4081 u14 14) u78 78),Z482,Z482⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5001 u14 14) u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2024,Z5810,Z2024,Z2024⟩,⟨(R u57 Z3033 57),Z7301,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4368,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1475,Z5270,Z1475,Z1475⟩,⟨(R Z2236 u108 108),(R Z6777 u116 116),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3376,(R (R Z7464 u44 44) u108 108),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R (R Z7719 u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R (R Z4744 u14 14) u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1700 65),Z5467,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2535 121),(R Z6980 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z336 7),Z3880,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z4938 u14 14) u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1867 u116 116),Z5624,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7192 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z518,(R (R Z4103 u14 14) u78 78),Z518,Z518⟩,⟨Z1358,(R (R Z5031 u14 14) u78 78),Z1358,Z1358⟩,⟨(R u120 Z2073 120),(R (R Z6014 u44 44) u108 108),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7346,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z780 u14 14),Z4414,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1547 u78 78),Z5318,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2332,Z6823,Z2332,Z2332⟩,⟨Z3428,(R Z7486 u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3718,(R (R (R Z7750 u28 28) u44 44) u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u53 53),Z4798,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1755 102),Z5497,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u54 Z2579 54),Z7021,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z368 71),Z3990,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1209 84),(R (R Z4958 u14 14) u78 78),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z1954 102),Z5679,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7246 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4259,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1384,Z5198,Z1384,Z1384⟩,⟨(R u121 Z2119 121),(R Z6442 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7383,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z825 1),Z4486,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1578,Z5351,Z1578,Z1578⟩,⟨Z2403,Z6857,Z2403,Z2403⟩,⟨Z3491,Z7556,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R (R Z7627 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),Z4627,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5396,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2438,Z6910,Z2438,Z2438⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3776,(R (R Z7783 u44 44) u108 108),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1095 54),Z4868,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1799,Z5546,Z1799,Z1799⟩,⟨Z2656,Z7101,Z2656,Z2656⟩⟩,⟨⟨Z436,(R (R Z4063 u14 14) u78 78),Z436,Z436⟩,⟨(R u121 Z1265 121),(R (R Z4984 u14 14) u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),Z5773,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7281 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z599,Z4315,Z599,Z599⟩,⟨(R u84 Z1435 84),Z5237,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2204,(R Z6754 u28 28),Z2204,Z2204⟩,⟨Z3337,Z7438,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,(R Z7676 u116 116),(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4702,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1659,Z5430,Z1659,Z1659⟩,⟨Z2482,Z6953,Z2482,Z2482⟩⟩,⟨⟨(R u71 Z318 71),Z3841,(R (R Z7823 u44 44) u108 108),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z4923 u14 14) u78 78),Z1129,Z1129⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R u117 Z2761 117),(R (R Z7163 u44 44) u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z489 u78 78),(R (R Z4086 u14 14) u78 78),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨Z1322,(R (R Z5015 u14 14) u78 78),Z1322,Z1322⟩,⟨(R (R Z2054 u38 38) u56 56),Z5821,(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u121 Z3047 121),(R (R Z7316 u44 44) u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4376,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1487,Z5284,Z1487,Z1487⟩,⟨(R Z2240 u108 108),Z6786,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,(R (R Z7470 u44 44) u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3663,(R (R Z7727 u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z1010 84),(R (R Z4750 u14 14) u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6992 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3885,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R (R Z4943 u14 14) u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1871,Z5636,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7200 u116 116),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z529,(R (R Z4116 u14 14) u78 78),Z529,Z529⟩,⟨(R Z1365 u28 28),(R (R Z5037 u14 14) u78 78),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2083,(R Z6094 u116 116),Z2083,Z2083⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7356 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z802,Z4422,Z802,Z802⟩,⟨Z1556,Z5326,Z1556,Z1556⟩,⟨(R Z2344 u125 125),(R Z6837 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3439,(R Z7512 u28 28),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z163,Z3735,(R Z7754 u28 28),Z163⟩,⟨(R u117 Z1056 117),Z4807,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1762,Z5509,Z1762,Z1762⟩,⟨(R (R Z2608 u116 116) u118 118),(R (R Z7027 u44 44) u108 108),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z387,Z4002,Z387,Z387⟩,⟨(R u84 Z1219 84),(R (R Z4964 u14 14) u78 78),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z1965 102),Z5688,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2941 57),(R Z7254 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z573,Z4266,Z573,Z573⟩,⟨Z1389,Z5203,Z1389,Z1389⟩,⟨(R u121 Z2126 121),(R (R Z6518 u44 44) u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3257,(R Z7390 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z845 65),Z4510,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1583,Z5357,Z1583,Z1583⟩,⟨Z2408,(R (R Z6865 u44 44) u108 108),Z2408,Z2408⟩,⟨Z3503,(R (R Z7574 u44 44) u108 108),Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3522,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),Z4570,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1592,Z5374,Z1592,Z1592⟩,⟨Z2415,(R Z6872 u116 116),Z2415,Z2415⟩⟩,⟨⟨(R u84 Z183 84),Z3753,(R (R (R Z7763 u28 28) u44 44) u108 108),(R u84 Z183 84)⟩,⟨Z1070,Z4824,Z1070,Z1070⟩,⟨Z1776,Z5515,Z1776,Z1776⟩,⟨Z2620,(R Z7043 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z401 1),Z4025,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u120 Z1224 120),(R (R Z4970 u14 14) u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5707,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2951 121),(R Z7263 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z580,Z4283,Z580,Z580⟩,⟨Z1421,Z5212,Z1421,Z1421⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6602,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z7396,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,Z7637,(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z4647,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1635,Z5406,Z1635,Z1635⟩,⟨(R Z2450 u79 79),(R Z6922 u28 28),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3789,(R (R (R Z7792 u44 44) u108 108) u116 116),(R (R Z269 u14 14) u38 38)⟩,⟨Z1108,Z4877,Z1108,Z1108⟩,⟨Z1815,Z5566,Z1815,Z1815⟩,⟨(R Z2662 u116 116),(R (R Z7124 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4068 u14 14) u78 78),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1276 121),(R (R Z4992 u14 14) u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2013 71),Z5789,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R Z7289 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z625,Z4338,Z625,Z625⟩,⟨Z1447,Z5246,Z1447,Z1447⟩,⟨(R Z2214 u44 44),Z6766,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3353,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,(R Z7694 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z952 84),(R (R Z4736 u14 14) u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u1 Z1675 1),Z5436,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6967 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),Z3861,Z7831,(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R Z4929 u14 14) u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1844 u44 44),Z5610,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7176,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z496,(R (R Z4092 u14 14) u78 78),Z496,Z496⟩,⟨Z1337,(R (R Z5022 u14 14) u78 78),Z1337,Z1337⟩,⟨(R u120 Z2064 120),Z5838,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3058 121),(R (R Z7328 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z758,Z4391,Z758,Z758⟩,⟨(R Z1499 u125 125),Z5293,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6791 u116 116),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3413,Z7476,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3707,(R (R (R Z7737 u28 28) u44 44) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4776,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1744 102),Z5482,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2560,(R (R Z7005 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z361 71),Z3967,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,(R (R Z4950 u14 14) u78 78),Z1182,Z1182⟩,⟨(R u102 Z1902 102),Z5645,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u117 Z2862 117),Z7220,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4206,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1373,(R (R Z5046 u14 14) u78 78),Z1373,Z1373⟩,⟨(R u57 Z2097 57),(R Z6226 u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),Z7370,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4446,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨Z1563,Z5335,Z1563,Z1563⟩,⟨(R u126 Z2380 126),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,(R (R Z7535 u44 44) u108 108),Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,(R (R Z7601 u44 44) u108 108),(R u1 Z12 1)⟩,⟨Z873,Z4590,Z873,Z873⟩,⟨(R Z1602 u79 79),Z5382,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2426,(R (R Z6878 u44 44) u108 108),Z2426,Z2426⟩⟩,⟨⟨Z189,Z3758,Z7769,Z189⟩,⟨(R u54 Z1080 54),Z4832,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1787,Z5522,Z1787,Z1787⟩,⟨Z2632,(R (R Z7064 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z421 65),Z4046,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1228 120),(R (R Z4974 u14 14) u78 78),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1984 7),Z5759,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7272,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z589,Z4291,Z589,Z589⟩,⟨Z1426,Z5220,Z1426,Z1426⟩,⟨(R Z2183 u108 108),(R (R Z6690 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3321,(R Z7409 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7649 u28 28),(R u65 Z29 65)⟩,⟨Z915,Z4666,Z915,Z915⟩,⟨Z1644,Z5421,Z1644,Z1644⟩,⟨Z2454,Z6931,Z2454,Z2454⟩⟩,⟨⟨(R Z294 u78 78),Z3824,(R Z7806 u116 116),(R Z294 u78 78)⟩,⟨Z1116,Z4888,Z1116,Z1116⟩,⟨Z1819,Z5572,Z1819,Z1819⟩,⟨Z2668,Z7139,Z2668,Z2668⟩⟩,⟨⟨Z476,(R (R Z4073 u14 14) u78 78),Z476,Z476⟩,⟨Z1282,(R (R Z4996 u14 14) u78 78),Z1282,Z1282⟩,⟨(R u71 Z2021 71),Z5800,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z7295,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4350,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5257,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2233,Z6773,Z2233,Z2233⟩,⟨Z3372,(R Z7459 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,Z7712,(R u65 Z62 65)⟩,⟨(R u84 Z998 84),(R (R Z4741 u14 14) u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1694 65),Z5442,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,Z6975,Z2507,Z2507⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z3866,(R (R (R Z7844 u44 44) u108 108) u116 116),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1148 7),(R (R Z4935 u14 14) u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1857,Z5617,Z1857,Z1857⟩,⟨Z2842,(R (R Z7184 u44 44) u108 108),Z2842,Z2842⟩⟩,⟨⟨Z512,(R (R Z4098 u14 14) u78 78),Z512,Z512⟩,⟨Z1341,(R (R Z5028 u14 14) u78 78),Z1341,Z1341⟩,⟨(R u120 (R u102 Z2070 102) 120),Z5856,(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩,⟨⟨Z777,Z4396,Z777,Z777⟩,⟨(R u126 Z1539 126),Z5314,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2321 u61 61),Z6812,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3424,(R Z7481 u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3713,(R Z7745 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z4792,Z1044,Z1044⟩,⟨(R u102 Z1751 102),Z5492,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u54 Z2572 54),Z7016,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3975 u14 14) u78 78),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z4954 u14 14) u78 78),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u117 Z1914 117),Z5671,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2914 120),(R (R Z7234 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z548,Z4254,Z548,Z548⟩,⟨Z1377,Z5193,Z1377,Z1377⟩,⟨(R u121 Z2112 121),(R Z6394 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7379 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4474,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1572,Z5345,Z1572,Z1572⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6852 u44 44) u108 108),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3472,Z7552,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,(R (R Z7614 u44 44) u108 108),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),Z4618,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1606,Z5390,Z1606,Z1606⟩,⟨Z2432,Z6882,Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3762,(R (R Z7778 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z4847,Z1088,Z1088⟩,⟨Z1793,Z5543,Z1793,Z1793⟩,⟨Z2637,(R Z7080 u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4059 u14 14) u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R (R Z4981 u14 14) u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1992 7),Z5766,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z7277,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4311,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1430,Z5227,Z1430,Z1430⟩,⟨(R Z2188 u108 108),(R Z6738 u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,Z7420,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,Z7667,(R u65 Z33 65)⟩,⟨Z935,Z4688,Z935,Z935⟩,⟨(R Z1656 u128 128),Z5425,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6943,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3835,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u7 Z306 7)⟩,⟨(R Z1126 u118 118),Z4903,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1825,Z5580,Z1825,Z1825⟩,⟨(R (R Z2692 u20 20) u56 56),Z7158,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z486,(R (R Z4082 u14 14) u78 78),Z486,Z486⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5012 u14 14) u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R (R Z7303 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4370,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1476,Z5278,Z1476,Z1476⟩,⟨(R Z2237 u108 108),Z6778,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3378,(R Z7466 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,Z7720,(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R (R Z4745 u14 14) u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1701 65),Z5471,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6982 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3881,(R Z7852 u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),(R (R Z4939 u14 14) u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5627,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7196,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z519,(R (R Z4104 u14 14) u78 78),Z519,Z519⟩,⟨(R Z1362 u28 28),(R (R Z5034 u14 14) u78 78),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2074,Z6050,Z2074,Z2074⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7347,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z781 u14 14),Z4416,(R Z781 u14 14),(R Z781 u14 14)⟩,⟨Z1553,Z5319,Z1553,Z1553⟩,⟨Z2334,(R (R Z6825 u44 44) u108 108),Z2334,Z2334⟩,⟨Z3430,Z7495,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z141,Z3719,(R Z7751 u28 28),Z141⟩,⟨Z1051,Z4799,Z1051,Z1051⟩,⟨(R u102 Z1756 102),Z5498,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2584 u58 58),Z7022,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z369 71),Z3994,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1212 120),(R (R Z4959 u14 14) u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u102 Z1957 102),Z5680,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7248 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4260,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1385,Z5199,Z1385,Z1385⟩,⟨(R u121 Z2121 121),Z6470,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3254,(R (R Z7384 u44 44) u108 108),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z827 1),Z4490,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1579,Z5353,Z1579,Z1579⟩,⟨Z2404,(R (R Z6859 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3498,(R (R Z7561 u44 44) u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R (R (R Z7628 u44 44) u108 108) u116 116),(R u65 Z20 65)⟩,⟨Z897,Z4628,Z897,Z897⟩,⟨(R (R Z1631 u28 28) u64 64),Z5397,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2439,Z6911,Z2439,Z2439⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R Z7785 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),Z4869,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1802,Z5550,Z1802,Z1802⟩,⟨Z2657,(R (R Z7103 u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨Z440,(R (R Z4064 u14 14) u78 78),Z440,Z440⟩,⟨(R u121 Z1268 121),(R (R Z4985 u14 14) u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z5774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7283 u44 44) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z611,Z4318,Z611,Z611⟩,⟨(R u84 Z1437 84),Z5239,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2207,Z6757,Z2207,Z2207⟩,⟨Z3339,(R (R Z7440 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R (R Z7682 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z4706,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,(R (R Z6955 u44 44) u108 108),Z2484,Z2484⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R (R Z7827 u44 44) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R Z4924 u14 14) u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1834,Z5596,Z1834,Z1834⟩,⟨(R u117 Z2764 117),(R (R Z7167 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z490,(R (R Z4087 u14 14) u78 78),Z490,Z490⟩,⟨Z1326,(R (R Z5016 u14 14) u78 78),Z1326,Z1326⟩,⟨(R u102 Z2058 102),Z5826,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3048 121),Z7320,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4383,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1495 u125 125),Z5285,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2241,Z6787,Z2241,Z2241⟩,⟨Z3386,Z7471,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3668,(R (R (R Z7728 u44 44) u108 108) u116 116),(R u65 Z70 65)⟩,⟨(R u84 Z1013 84),Z4769,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1714,Z5476,Z1714,Z1714⟩,⟨(R u121 Z2547 121),(R Z6995 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3886,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),(R (R Z4944 u14 14) u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1893 u38 38),Z5637,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 Z2856 120),Z7209,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z535,(R (R Z4118 u14 14) u78 78),Z535,Z535⟩,⟨(R Z1366 u28 28),(R (R Z5040 u14 14) u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2086 57),Z6126,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R (R Z7358 u28 28) u44 44) u108 108),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z803,Z4430,Z803,Z803⟩,⟨Z1557,Z5331,Z1557,Z1557⟩,⟨(R Z2345 u125 125),(R Z6839 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3441,Z7516,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3737,(R (R (R Z7755 u28 28) u44 44) u108 108),(R Z164 u20 20)⟩,⟨(R u117 Z1058 117),Z4808,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1767,Z5511,Z1767,Z1767⟩,⟨(R Z2611 u118 118),(R (R Z7031 u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),Z4010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R (R Z4965 u14 14) u78 78),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z1968 102),Z5691,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u57 Z2946 57),Z7258,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z574,Z4274,Z574,Z574⟩,⟨Z1390,Z5206,Z1390,Z1390⟩,⟨(R u121 Z2128 121),(R Z6526 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7391,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),Z4512,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1584,Z5358,Z1584,Z1584⟩,⟨Z2409,Z6866,Z2409,Z2409⟩,⟨Z3505,Z7582,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3524,(R Z7594 u28 28),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4582,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1594,Z5375,Z1594,Z1594⟩,⟨Z2417,Z6873,Z2417,Z2417⟩⟩,⟨⟨(R u84 Z184 84),Z3754,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),(R u84 Z184 84)⟩,⟨Z1076,Z4825,Z1076,Z1076⟩,⟨Z1777,Z5516,Z1777,Z1777⟩,⟨Z2623,Z7047,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z402 1),Z4026,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),(R (R Z4971 u14 14) u78 78),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5753,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u121 Z2952 121),Z7265,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z583,Z4284,Z583,Z583⟩,⟨(R u84 Z1422 84),Z5213,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6614 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3318,Z7402,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R (R Z7639 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u84 Z905 84),Z4649,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1637,Z5407,Z1637,Z1637⟩,⟨(R Z2451 u79 79),Z6925,(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u102 Z286 102),Z3800,(R Z7794 u116 116),(R u102 Z286 102)⟩,⟨Z1110,Z4882,Z1110,Z1110⟩,⟨Z1816,Z5567,Z1816,Z1816⟩,⟨(R Z2663 u116 116),(R Z7128 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4070 u14 14) u78 78),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1277 121),(R (R Z4993 u14 14) u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),Z5790,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7290 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,Z4341,Z644,Z644⟩,⟨Z1461,Z5250,Z1461,Z1461⟩,⟨Z2226,Z6767,Z2226,Z2226⟩,⟨Z3355,(R Z7450 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7699,(R u1 Z42 1)⟩,⟨Z958,(R (R Z4737 u14 14) u78 78),Z958,Z958⟩,⟨(R u1 Z1678 1),Z5437,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2504 u128 128),(R Z6969 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R (R Z7833 u44 44) u108 108),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),(R (R Z4930 u14 14) u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1845,Z5611,Z1845,Z1845⟩,⟨(R (R u117 Z2771 117) u125 125),Z7179,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z497,(R (R Z4094 u14 14) u78 78),Z497,Z497⟩,⟨Z1338,(R (R Z5023 u14 14) u78 78),Z1338,Z1338⟩,⟨(R u102 Z2067 102),Z5841,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3059 121),Z7329,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z764,Z4392,Z764,Z764⟩,⟨(R u126 Z1530 126),Z5297,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6800,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3415,(R Z7477 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3708,(R Z7738 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4777,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1746,Z5486,Z1746,Z1746⟩,⟨(R u54 Z2561 54),Z7006,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u71 Z362 71),Z3971,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1184,(R (R Z4951 u14 14) u78 78),Z1184,Z1184⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5646,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2863 117),Z7221,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4223,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1374,(R (R Z5049 u14 14) u78 78),Z1374,Z1374⟩,⟨(R u57 Z2099 57),Z6270,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7372,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4462,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨Z1565,Z5340,Z1565,Z1565⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6845 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3469,Z7540,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,Z7602,(R u1 Z13 1)⟩,⟨Z882,Z4594,Z882,Z882⟩,⟨(R Z1603 u79 79),Z5383,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2427,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2427,Z2427⟩⟩,⟨⟨Z194,Z3759,Z7770,Z194⟩,⟨Z1082,Z4836,Z1082,Z1082⟩,⟨Z1788,Z5524,Z1788,Z1788⟩,⟨Z2633,(R Z7072 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4055 u14 14) u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1235,(R (R Z4977 u14 14) u78 78),Z1235,Z1235⟩,⟨(R u7 Z1986 7),Z5760,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R (R Z7274 u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z593,Z4294,Z593,Z593⟩,⟨Z1427,Z5221,Z1427,Z1427⟩,⟨(R Z2185 u108 108),(R (R (R Z6694 u44 44) u108 108) u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3322,(R Z7413 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,Z7654,(R u65 Z30 65)⟩,⟨Z917,Z4667,Z917,Z917⟩,⟨Z1646,Z5422,Z1646,Z1646⟩,⟨Z2463,Z6939,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z302 7),Z3825,(R (R Z7808 u44 44) u108 108),(R u7 Z302 7)⟩,⟨Z1119,Z4889,Z1119,Z1119⟩,⟨Z1821,Z5575,Z1821,Z1821⟩,⟨Z2669,(R (R Z7141 u44 44) u108 108),Z2669,Z2669⟩⟩,⟨⟨Z480,(R (R Z4074 u14 14) u78 78),Z480,Z480⟩,⟨Z1288,(R (R Z4997 u14 14) u78 78),Z1288,Z1288⟩,⟨(R u71 Z2022 71),Z5805,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R Z7297 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4362,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5268,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2234,Z6774,Z2234,Z2234⟩,⟨Z3373,Z7461,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R (R Z7714 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z999 84),(R (R Z4742 u14 14) u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u65 Z1695 65),Z5449,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),Z6976,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z334,Z3868,(R Z7846 u116 116),Z334⟩,⟨(R u7 Z1149 7),(R (R Z4936 u14 14) u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5618,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2843,Z7185,Z2843,Z2843⟩⟩,⟨⟨Z514,(R (R Z4099 u14 14) u78 78),Z514,Z514⟩,⟨Z1352,(R (R Z5029 u14 14) u78 78),Z1352,Z1352⟩,⟨(R u102 Z2071 102),Z5862,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z7339 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z778,Z4399,Z778,Z778⟩,⟨(R u126 Z1541 126),Z5315,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2323,(R (R Z6814 u44 44) u108 108),Z2323,Z2323⟩,⟨Z3425,(R (R Z7483 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3715,(R Z7748 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),Z4793,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1752,Z5493,Z1752,Z1752⟩,⟨(R u54 Z2573 54),(R (R Z7018 u44 44) u108 108),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3976 u14 14) u78 78),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),(R (R Z4956 u14 14) u78 78),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u102 Z1951 102),Z5672,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7242,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z551,Z4255,Z551,Z551⟩,⟨Z1379,Z5195,Z1379,Z1379⟩,⟨(R u121 Z2115 121),Z6406,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7380,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z821 1),Z4478,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1574,Z5346,Z1574,Z1574⟩,⟨Z2401,Z6853,Z2401,Z2401⟩,⟨Z3488,(R (R Z7553 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,Z7615,(R u1 Z17 1)⟩,⟨(R u84 Z891 84),Z4619,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1614,Z5391,Z1614,Z1614⟩,⟨Z2433,(R (R Z6897 u44 44) u108 108),Z2433,Z2433⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3763,(R Z7780 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u54 Z1089 54),Z4848,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1794,Z5544,Z1794,Z1794⟩,⟨Z2651,Z7089,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4060 u14 14) u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1245 57),(R (R Z4982 u14 14) u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1993 7),Z5767,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7278,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z597 u108 108),Z4312,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u84 Z1431 84),Z5234,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,⟨Z3327,Z7428,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3608,Z7673,(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z4689,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1657 u128 128),Z5426,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6947,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),Z3837,(R Z7815 u116 116),(R u7 Z308 7)⟩,⟨(R Z1127 u118 118),(R (R Z4921 u14 14) u78 78),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1828,Z5586,Z1828,Z1828⟩,⟨(R u117 Z2757 117),(R (R Z7159 u44 44) u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4083 u14 14) u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5013 u14 14) u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2048,Z5817,Z2048,Z2048⟩,⟨(R u121 Z3045 121),(R Z7305 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4374,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1481,Z5279,Z1481,Z1481⟩,⟨(R Z2238 u108 108),(R Z6783 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3382,Z7468,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3656,(R Z7721 u116 116),(R u65 Z67 65)⟩,⟨(R u84 Z1007 84),(R (R Z4746 u14 14) u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1703 65),Z5472,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2541 121),Z6986,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3882,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R (R Z4940 u14 14) u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5630,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R (R Z7198 u44 44) u108 108),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z522,(R (R Z4114 u14 14) u78 78),Z522,Z522⟩,⟨(R Z1363 u28 28),(R (R Z5035 u14 14) u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u120 Z2075 120),Z6074,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z7349 u44 44) u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z783,Z4418,Z783,Z783⟩,⟨Z1554,Z5320,Z1554,Z1554⟩,⟨Z2336,(R Z6827 u116 116),Z2336,Z2336⟩,⟨Z3433,(R Z7502 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z156,Z3722,(R (R Z7752 u28 28) u116 116),Z156⟩,⟨(R u117 Z1053 117),Z4800,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1757 102),Z5502,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2596,(R (R Z7023 u44 44) u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z370 71),Z3996,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z4960 u14 14) u78 78),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u102 Z1961 102),Z5686,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7251 u28 28),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4262,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1386,Z5200,Z1386,Z1386⟩,⟨(R u121 Z2123 121),Z6498,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3255,(R Z7386 u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u65 Z840 65),Z4494,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1580,Z5355,Z1580,Z1580⟩,⟨Z2406,Z6860,Z2406,Z2406⟩,⟨Z3500,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R Z7630 u116 116),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),Z4630,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5398,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2441,(R (R Z6913 u44 44) u108 108),Z2441,Z2441⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3782,(R (R Z7787 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4870,Z1103,Z1103⟩,⟨Z1805,Z5553,Z1805,Z1805⟩,⟨Z2659,Z7112,Z2659,Z2659⟩⟩,⟨⟨Z450,(R (R Z4065 u14 14) u78 78),Z450,Z450⟩,⟨(R u121 Z1270 121),(R (R Z4986 u14 14) u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2007 71),Z5777,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7285 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z615,Z4320,Z615,Z615⟩,⟨(R u84 Z1438 84),Z5240,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2210 u44 44),Z6758,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3341,(R Z7444 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R (R (R Z7683 u44 44) u108 108) u116 116),(R u1 Z38 1)⟩,⟨Z943,Z4730,Z943,Z943⟩,⟨(R u1 Z1666 1),Z5433,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z6959,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z321 71),Z3858,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),(R (R Z4925 u14 14) u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1837,Z5597,Z1837,Z1837⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R Z7168 u44 44) u108 108) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4089 u14 14) u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1328,(R (R Z5019 u14 14) u78 78),Z1328,Z1328⟩,⟨(R u120 (R u102 Z2059 102) 120),Z5827,(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z3055 121),Z7324,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4386,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1496 u125 125),Z5290,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2295,Z6788,Z2295,Z2295⟩,⟨Z3388,(R Z7472 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3670,(R Z7730 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z1017 84),Z4771,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1726,Z5479,Z1726,Z1726⟩,⟨(R u121 Z2548 121),(R (R (R Z6997 u28 28) u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3895,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),(R (R Z4945 u14 14) u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1894 u38 38) u53 53),Z5638,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨(R u120 Z2858 120),(R (R Z7211 u44 44) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4119 u14 14) u78 78),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1368,(R (R Z5041 u14 14) u78 78),Z1368,Z1368⟩,⟨(R u57 Z2089 57),(R (R Z6154 u44 44) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z7364,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z804,Z4434,Z804,Z804⟩,⟨Z1559,Z5332,Z1559,Z1559⟩,⟨(R Z2346 u125 125),(R Z6841 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3443,(R (R Z7518 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3739,(R (R (R Z7759 u28 28) u44 44) u108 108),(R Z165 u20 20)⟩,⟨(R u117 Z1062 117),Z4812,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1768,Z5512,Z1768,Z1768⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z392 1),Z4014,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R (R Z4966 u14 14) u78 78),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5692,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z2947 57),Z7259,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z575,Z4275,Z575,Z575⟩,⟨Z1391,Z5208,Z1391,Z1391⟩,⟨Z2131,(R Z6546 u28 28),Z2131,Z2131⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7392 u44 44) u108 108),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4554,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1586,Z5361,Z1586,Z1586⟩,⟨Z2411,Z6869,Z2411,Z2411⟩,⟨Z3517,(R Z7588 u28 28),Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3525,Z7598,(R u1 Z6 1)⟩,⟨Z859,Z4586,Z859,Z859⟩,⟨Z1597,Z5376,Z1597,Z1597⟩,⟨Z2418,(R (R Z6874 u44 44) u108 108),Z2418,Z2418⟩⟩,⟨⟨(R u84 Z186 84),Z3756,(R (R (R Z7765 u28 28) u44 44) u108 108),(R u84 Z186 84)⟩,⟨Z1077,Z4828,Z1077,Z1077⟩,⟨Z1779,Z5519,Z1779,Z1779⟩,⟨Z2626,(R (R Z7049 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z415 65),Z4030,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R (R Z4972 u14 14) u78 78),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1977,Z5754,Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R (R Z7268 u44 44) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z584,Z4285,Z584,Z584⟩,⟨Z1423,Z5214,Z1423,Z1423⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6638 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7646 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z906 84),Z4654,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1638,Z5411,Z1638,Z1638⟩,⟨(R Z2452 u79 79),Z6926,(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u102 Z289 102),Z3821,(R (R Z7799 u44 44) u108 108),(R u102 Z289 102)⟩,⟨Z1113,Z4883,Z1113,Z1113⟩,⟨Z1817,Z5570,Z1817,Z1817⟩,⟨(R Z2664 u116 116),(R Z7131 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z469,(R (R Z4071 u14 14) u78 78),Z469,Z469⟩,⟨(R u121 Z1279 121),(R (R Z4994 u14 14) u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),Z5794,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),(R Z7292 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4347,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1464,Z5251,Z1464,Z1464⟩,⟨Z2230,Z6771,Z2230,Z2230⟩,⟨Z3357,Z7455,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,(R (R Z7701 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z969,(R (R Z4738 u14 14) u78 78),Z969,Z969⟩,⟨(R u65 Z1689 65),Z5438,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6970,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R Z7835 u116 116),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),(R (R Z4931 u14 14) u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1848,Z5612,Z1848,Z1848⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7181,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z499,(R (R Z4095 u14 14) u78 78),Z499,Z499⟩,⟨Z1339,(R (R Z5024 u14 14) u78 78),Z1339,Z1339⟩,⟨(R u120 (R u102 Z2068 102) 120),Z5842,(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u121 Z3060 121),Z7332,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z768,Z4393,Z768,Z768⟩,⟨(R u126 Z1533 126),Z5302,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6802 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3417,Z7478,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3710,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4779,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1749 102),Z5488,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u54 Z2566 54),Z7009,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z3973 u14 14) u78 78),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1196,(R (R Z4952 u14 14) u78 78),Z1196,Z1196⟩,⟨(R u117 (R u102 Z1905 102) 117),Z5652,(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2864 117),(R (R Z7223 u44 44) u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z546,Z4232,Z546,Z546⟩,⟨Z1375,(R (R Z5050 u14 14) u78 78),Z1375,Z1375⟩,⟨(R u57 Z2100 57),(R (R Z6334 u44 44) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3211,(R Z7375 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R Z809 u79 79),Z4466,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1566,Z5342,Z1566,Z1566⟩,⟨(R u126 Z2386 126),(R (R Z6846 u28 28) u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z7546,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R Z7603 u116 116),(R u1 Z14 1)⟩,⟨Z884,Z4602,Z884,Z884⟩,⟨(R Z1604 u79 79),Z5384,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2428,(R (R Z6880 u44 44) u108 108),Z2428,Z2428⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R (R Z7772 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1083 54),Z4837,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1790,Z5525,Z1790,Z1790⟩,⟨Z2634,Z7076,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4056 u14 14) u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1239 57),(R (R Z4978 u14 14) u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1987 7),Z5761,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7275,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z594 u108 108),Z4306,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u84 Z1428 84),Z5222,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2186 u108 108),Z6725,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3323,Z7417,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R (R Z7656 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z928,Z4670,Z928,Z928⟩,⟨Z1649,Z5423,Z1649,Z1649⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6940,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3830,Z7809,(R u7 Z304 7)⟩,⟨(R Z1124 u118 118),Z4892,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1822,Z5576,Z1822,Z1822⟩,⟨Z2674,(R (R Z7148 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨Z481,(R (R Z4076 u14 14) u78 78),Z481,Z481⟩,⟨Z1296,(R (R Z5000 u14 14) u78 78),Z1296,Z1296⟩,⟨(R u71 Z2023 71),Z5806,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7300,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4366,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5269,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2235,(R (R Z6775 u44 44) u108 108),Z2235,Z2235⟩,⟨Z3375,Z7462,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,Z7718,(R u65 Z64 65)⟩,⟨(R u84 Z1001 84),(R (R Z4743 u14 14) u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1698 65),Z5453,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2521 57),(R (R Z6978 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R (R (R Z7849 u44 44) u108 108) u116 116),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R (R Z4937 u14 14) u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1866 u108 108),Z5619,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7187,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z515,(R (R Z4100 u14 14) u78 78),Z515,Z515⟩,⟨Z1355,(R (R Z5030 u14 14) u78 78),Z1355,Z1355⟩,⟨(R u120 (R u102 Z2072 102) 120),Z5868,(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7343 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z779 u14 14),Z4402,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u126 Z1544 126),Z5317,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2325,Z6815,Z2325,Z2325⟩,⟨Z3427,(R (R (R Z7484 u44 44) u108 108) u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3716,(R Z7749 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1047 u53 53),Z4794,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1753,Z5494,Z1753,Z1753⟩,⟨Z2576,(R Z7020 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z367 71),Z3986,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R Z4957 u14 14) u78 78),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u102 Z1952 102),Z5673,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z7244 u44 44) u108 108),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z557,Z4258,Z557,Z557⟩,⟨Z1381,Z5196,Z1381,Z1381⟩,⟨(R u121 Z2117 121),Z6426,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7382,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4482,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1577,Z5347,Z1577,Z1577⟩,⟨Z2402,(R Z6854 u116 116),Z2402,Z2402⟩,⟨Z3489,Z7554,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R (R Z7619 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),Z4624,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5392,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6902,Z2435,Z2435⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3764,Z7782,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1092 54),Z4862,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1796,Z5545,Z1796,Z1796⟩,⟨Z2655,(R (R Z7091 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4062 u14 14) u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),(R (R Z4983 u14 14) u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1995 7),Z5768,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7279 u44 44) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z598 u108 108),Z4314,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1434 84),Z5235,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2200,(R (R Z6744 u44 44) u108 108),Z2200,Z2200⟩,⟨Z3333,(R (R Z7430 u44 44) u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3610,(R (R Z7674 u44 44) u108 108),Z35⟩,⟨(R Z940 u20 20),Z4691,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1658 u128 128),Z5429,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z6949 u28 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3840,(R (R Z7819 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R Z1128 u118 118),(R (R Z4922 u14 14) u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1830,Z5588,Z1830,Z1830⟩,⟨(R u117 Z2758 117),(R Z7161 u116 116),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4084 u14 14) u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5014 u14 14) u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2053 u38 38) u56 56),Z5818,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3046 121),Z7314,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4375,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z5283,Z1484,Z1484⟩,⟨(R Z2239 u108 108),Z6785,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3384,Z7469,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3658,(R (R Z7723 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R (R Z4749 u14 14) u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1706,Z5474,Z1706,Z1706⟩,⟨(R u121 Z2542 121),(R (R Z6988 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3883,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z4942 u14 14) u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5632,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7199,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z523,(R (R Z4115 u14 14) u78 78),Z523,Z523⟩,⟨(R Z1364 u28 28),(R (R Z5036 u14 14) u78 78),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 Z2076 120),(R (R Z6086 u44 44) u108 108),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7353 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z801,Z4420,Z801,Z801⟩,⟨Z1555,Z5321,Z1555,Z1555⟩,⟨(R Z2342 u125 125),(R (R Z6835 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3437,Z7506,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3733,(R Z7753 u28 28),(R Z162 u20 20)⟩,⟨Z1054,Z4806,Z1054,Z1054⟩,⟨Z1758,Z5508,Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7025 u116 116),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z386,Z3998,Z386,Z386⟩,⟨(R u120 Z1217 120),(R (R Z4961 u14 14) u78 78),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u102 Z1963 102),Z5687,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2940 57),(R (R (R Z7253 u28 28) u44 44) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4264,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1388,Z5202,Z1388,Z1388⟩,⟨(R u121 Z2125 121),Z6502,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3256,(R (R Z7388 u44 44) u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u65 Z843 65),Z4506,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1581,Z5356,Z1581,Z1581⟩,⟨Z2407,Z6863,Z2407,Z2407⟩,⟨Z3501,Z7572,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7631,(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z4642,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1633,Z5402,Z1633,Z1633⟩,⟨Z2444,Z6919,Z2444,Z2444⟩⟩,⟨⟨Z247,Z3784,(R Z7789 u116 116),Z247⟩,⟨Z1104,Z4875,Z1104,Z1104⟩,⟨Z1813,Z5558,Z1813,Z1813⟩,⟨(R Z2660 u116 116),(R (R Z7114 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z456,(R (R Z4066 u14 14) u78 78),Z456,Z456⟩,⟨(R u121 Z1271 121),(R (R Z4989 u14 14) u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2010 71),Z5778,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R (R Z7287 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R Z620 u14 14),Z4322,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1440 84),Z5242,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2212 u44 44),(R (R Z6760 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3351,(R Z7446 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7691 u28 28),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),(R (R Z4734 u14 14) u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1672 1),Z5434,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z6964,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z322 71),Z3859,(R (R Z7829 u44 44) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),(R (R Z4927 u14 14) u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1839 u44 44),Z5608,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R Z7169 u44 44) u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4090 u14 14) u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1331,(R (R Z5020 u14 14) u78 78),Z1331,Z1331⟩,⟨Z2061,Z5831,Z2061,Z2061⟩,⟨(R u121 Z3056 121),Z7326,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u7 Z723 7),Z4387,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1497 u125 125),Z5291,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2310,(R (R Z6789 u44 44) u108 108),Z2310,Z2310⟩,⟨Z3390,Z7474,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z87,Z3689,(R Z7734 u28 28),Z87⟩,⟨(R (R u84 Z1018 84) u116 116),Z4772,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1740,Z5480,Z1740,Z1740⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6998 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3939,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),(R (R Z4946 u14 14) u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u102 Z1899 102),Z5641,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2859 120),(R Z7213 u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z541 u79 79),Z4199,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1369,(R (R Z5042 u14 14) u78 78),Z1369,Z1369⟩,⟨(R u57 Z2091 57),Z6190,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),(R (R Z7366 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),Z4438,(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1560,Z5333,Z1560,Z1560⟩,⟨(R Z2347 u125 125),(R Z6842 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,(R Z7525 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3741,(R Z7760 u28 28),(R Z166 u20 20)⟩,⟨(R u117 Z1064 117),Z4813,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1771,Z5513,Z1771,Z1771⟩,⟨Z2613,(R (R Z7033 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z396 1),Z4018,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,(R (R Z4967 u14 14) u78 78),Z1222,Z1222⟩,⟨(R (R u102 Z1973 102) u118 118),Z5697,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7261 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z577,Z4278,Z577,Z577⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨Z2136,(R (R (R Z6554 u28 28) u44 44) u108 108),Z2136,Z2136⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R (R Z7393 u44 44) u108 108) u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4562,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1588,Z5362,Z1588,Z1588⟩,⟨Z2412,(R (R Z6870 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3519,(R Z7590 u28 28),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32902 ok32902)
