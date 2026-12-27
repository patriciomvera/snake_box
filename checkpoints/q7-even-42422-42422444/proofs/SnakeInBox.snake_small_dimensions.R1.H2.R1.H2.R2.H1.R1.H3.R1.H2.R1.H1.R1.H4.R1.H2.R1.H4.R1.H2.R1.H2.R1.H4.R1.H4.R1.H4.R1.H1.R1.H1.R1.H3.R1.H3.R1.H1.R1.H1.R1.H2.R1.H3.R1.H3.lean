import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s40526 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 130854232637528) (lf 57349)) (node (lf 2617548835) (lf 1080987066072694808) (lf 2617548835) (lf 2617548835)) (node (lf 105565935550638) (lf 128656283254890) (lf 105565935550638) (lf 105565935550638)) (node (lf 1621361844068098150) (lf 6124994647185017716744) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10268778629) (lf 1026904284635267083) (lf 10268778629) (lf 10268778629)) (node (lf 12416589989) (lf 8634103141776224976940) (lf 12416589989) (lf 12416589989)) (node (lf 8486466154191170060422) (lf 136354476015736) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657386792662138928) (lf 6272586616372495335436) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879587985) (lf 128656283328618) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 8855491096656953032756) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 134699570364428) (lf 14698602707) (lf 14698602707)) (node (lf 2105581) (lf 6493992586751244533782) (lf 2105581) (lf 2105581))) (node (node (lf 84122774184073) (lf 94568200896536) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512784544503578646) (lf 128655746220096) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 141302345490593) (lf 1103496269324222506) (lf 141302345490593) (lf 141302345490593)) (node (lf 3178789) (lf 936849888300892192) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 900818893063749676) (lf 15235113123) (lf 15235113123)) (node (lf 1153027620231119008) (lf 16107913328) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1071986469458690218) (lf 720650714149552136) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1663115) (lf 963864887317676076) (lf 1663115) (lf 1663115)) (node (lf 129204361732267) (lf 105565196386356) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 1117018066946818148) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 7453340366678639755276) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 14631223350) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 1103472078725873686) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 8781442895090918227990) (lf 3195139) (lf 3195139))) (node (node (lf 1270031589404983306) (lf 100065759117336) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 135802505322647) (lf 1035951072483262528) (lf 135802505322647) (lf 135802505322647)) (node (lf 15369789635) (lf 134703463465030) (lf 15369789635) (lf 15369789635)) (node (lf 3391789) (lf 828755801064947750) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (node (lf 11611185285) (lf 8412580083304722071596) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 136354877866086) (lf 14161633475) (lf 14161633475)) (node (lf 69826572574823) (lf 855758701897170952) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 98965107228724) (lf 385055) (lf 385055)) (node (lf 97318390292645) (lf 117659824472116) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731143) (lf 9150666050922397696102) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7453160227091591118868) (lf 2007269) (lf 2007269))) (node (node (lf 47830836387863) (lf 1117010364392734806) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 1053962171786805302) (lf 1466419) (lf 1466419)) (node (lf 1108007568553853078) (lf 1103489671583268896) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3178765) (lf 909809594007109654) (lf 3178765) (lf 3178765))) (node (node (lf 10738630796) (lf 9150449835259330035736) (lf 10738630796) (lf 10738630796)) (node (lf 136901614297241) (lf 16107765872) (lf 136901614297241) (lf 136901614297241)) (node (lf 1099008066820260036) (lf 134703462809670) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3408183) (lf 999890383050309670) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 10847144912193109417990) (lf 128654404042796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630687948871) (lf 123159664640086) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192058063) (lf 6493920523659648335884) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 109964048203787) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 1035947773143072820) (lf 4228259887) (lf 4228259887)) (node (lf 184725470322704) (lf 1103489669972656136) (lf 184725470322704) (lf 184725470322704)) (node (lf 16577781975) (lf 101165002588180) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 1080989262411497483) (lf 1253401) (lf 1253401)) (node (lf 169328347856932) (lf 1116992771602710582) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418639) (lf 134701181108260) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293463) (lf 765696604954247194) (lf 3293463) (lf 3293463))) (node (node (lf 1297071879269629976) (lf 128653061865496) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12752142490) (lf 126458871218278) (lf 12752142490) (lf 12752142490)) (node (lf 135805726941383) (lf 7453115184498247565320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3227975) (lf 1071953475720249392) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548869) (lf 3318163) (lf 8781541996272953114686) (lf 548869)) (node (lf 2886000675) (lf 8634103130781108699160) (lf 2886000675) (lf 2886000675)) (node (lf 175926223028256) (lf 14631485526) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098570) (lf 7010438362724686807048) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 110511187435657) (lf 1053925882802143243) (lf 110511187435657) (lf 110511187435657)) (node (lf 828759099600830600) (lf 8855491092258906521644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 110514274869385) (lf 1080989269525135460) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507192107185) (lf 7305631306099873546252) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 13422878846) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 105565330604086) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 1103472078591655956) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640414) (lf 7010510428015306260502) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 101715094462601) (lf 8486276976612030644248) (lf 101715094462601) (lf 101715094462601)) (node (lf 101717107957927) (lf 1008923977160769600) (lf 101717107957927) (lf 101717107957927)) (node (lf 140752589668512) (lf 1103512761998884906) (lf 140752589668512) (lf 140752589668512)) (node (lf 3162407) (lf 891800694129475616) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 900819992575393836) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 15436873830) (lf 4765294659) (lf 4765294659)) (node (lf 16175177963) (lf 828753600028393480) (lf 16175177963) (lf 16175177963))) (node (node (lf 9887652990688889487364) (lf 1080958476085461003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11745452195) (lf 8486367063997741006900) (lf 11745452195) (lf 11745452195)) (node (lf 1053962173398212746) (lf 126458870612070) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023669) (lf 909804097522712588) (lf 2023669) (lf 2023669))) (node (node (lf 3556974613) (lf 16107044875) (lf 3556974613) (lf 3556974613)) (node (lf 132504104607919) (lf 128655075131446) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511405016791359471638) (lf 134702523662358) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163))) (node (node (lf 1269907) (lf 8633895965198249279512) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 8634103152771341254720) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15504007331) (lf 16443179112) (lf 15504007331) (lf 15504007331)) (node (lf 3178801) (lf 8781442903887011250214) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 963880282963492908) (lf 15369281669) (lf 15369281669)) (node (lf 6778560579) (lf 15704506474) (lf 6778560579) (lf 6778560579)) (node (lf 61030076833871) (lf 891787499989942280) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187979) (lf 12214255627) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 126455917625396) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1080992561886003306) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495))) (node (node (lf 84023517546404981246148614) (lf 131956025982983) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691405347) (lf 1035951071812173878) (lf 3691405347) (lf 3691405347)) (node (lf 66526426882073) (lf 134700912672800) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 82470352125974) (lf 3293453) (lf 3293453))) (node (node (lf 6375612447) (lf 123158725328920) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 1026938376207237206) (lf 16711622837) (lf 16711622837)) (node (lf 1099008066820014244) (lf 134703731245130) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277119) (lf 101166479114282) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 12282355879) (lf 9150548925446248644652) (lf 12282355879) (lf 12282355879)) (node (lf 12027736550504854511622) (lf 9150611998930776129622) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1080995317913796814) (lf 7305577262904345001996) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 3288473609) (lf 963875882702389312) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 119858848055348) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353737) (lf 134699301928968) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 909808494495481876) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 1080990361923141639) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973740181) (lf 123158725656640) (lf 101716973740181) (lf 101716973740181)) (node (lf 12913288357382309134366) (lf 134702523793446) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3522841) (lf 6272631663363885400096) (lf 3522841) (lf 3522841))) (node (node (lf 10805780625) (lf 1008923974476415000) (lf 10805780625) (lf 10805780625)) (node (lf 1564735) (lf 15034024062) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 5903624711100845686792) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3162443) (lf 104465953521726) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 107759119564868) (lf 548875)) (node (lf 11208532131) (lf 8855473066865280729112) (lf 11208532131) (lf 11208532131)) (node (lf 141300197744825) (lf 128657222615126) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407546245347) (lf 675614717875765256) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1138699) (lf 810742499986800684) (lf 1138699) (lf 1138699)) (node (lf 101166882275464) (lf 900819993112264756) (lf 101166882275464) (lf 101166882275464)) (node (lf 936859236700815496) (lf 1117019166055792742) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303419117745) (lf 7453232280287582666764) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10134659219) (lf 1785991) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 13423263798) (lf 62126769446957) (lf 62126769446957)) (node (lf 5570600981) (lf 134702523645972) (lf 5570600981) (lf 5570600981)) (node (lf 17249018081) (lf 747680008495218710) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349897) (lf 7084360455804573614104) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505339063) (lf 9150548936441364922432) (lf 135802505339063) (lf 135802505339063)) (node (lf 6913040483) (lf 1103490772168654896) (lf 6913040483) (lf 6913040483)) (node (lf 3309863) (lf 1071944679627227168) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3244399) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 1008906383632285740) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 1835134) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 765686709349597192) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 12080701492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1417261) (lf 963880283500363828) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 131956428750960) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 10268876933) (lf 1032199) (lf 10268876933) (lf 10268876933)) (node (lf 106114751766673) (lf 8412679167994082541622) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 1103512760656707606) (lf 135804653068487) (lf 135804653068487)) (node (lf 3547567) (lf 855766398478565398) (lf 3547567) (lf 3547567))) (node (node (lf 10805797013) (lf 105563317338136) (lf 10805797013) (lf 10805797013)) (node (lf 12416639157) (lf 1053947874377547840) (lf 12416639157) (lf 12416639157)) (node (lf 57731139264549) (lf 134702925938750) (lf 57731139264549) (lf 57731139264549)) (node (lf 3309873) (lf 909828290939273254) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 1080973873275338796) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907571875973) (lf 1026940576170016854) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438291503) (lf 1071931485487562760) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433739) (lf 1026920777309929483) (lf 1433739) (lf 1433739)) (node (lf 792728653582860428) (lf 12080627764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 1103463281693196296) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 720657310145576980) (lf 8523800663) (lf 8523800663))) (node (node (lf 118207768879251) (lf 14630871166) (lf 118207768879251) (lf 118207768879251)) (node (lf 12148170915) (lf 8634103147273783115830) (lf 12148170915) (lf 12148170915)) (node (lf 122610245066907) (lf 134702523777060) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 6494001596149522546714) (lf 3244303) (lf 3244303))) (node (node (lf 4228112407) (lf 1080973871933161496) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184537) (lf 117661166977110) (lf 136902151184537) (lf 136902151184537)) (node (lf 57731273252903) (lf 1103512764549021776) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 1071950177185366058) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 864774695634010119) (lf 1630343) (lf 1630343)) (node (lf 127005875364007) (lf 1035947772606201900) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211393167559) (lf 1035945570495938646) (lf 118211393167559) (lf 118211393167559)) (node (lf 1080995317645164718) (lf 8191020978444014092300) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 1638535) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 123157382938676) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322158224) (lf 1103463281961631756) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 206716307161176) (lf 6272586621870053474326) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 48930482233365) (lf 128651317035019) (lf 48930482233365) (lf 48930482233365)) (node (lf 9002839869819446395028) (lf 1080973874617516096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245099727) (lf 1103496269055787046) (lf 122610245099727) (lf 122610245099727)) (node (lf 3277083) (lf 747685506053357600) (lf 3277083) (lf 3277083))) (node (node (lf 15100813457) (lf 8855401009271242670104) (lf 15100813457) (lf 15100813457)) (node (lf 69823350956079) (lf 1117018065336205412) (lf 69823350956079) (lf 69823350956079)) (node (lf 1108016365720617126) (lf 7010429355525432049672) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211601) (lf 108863999901766) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359079) (lf 114356189331536) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 1053925884144992280) (lf 11476983971) (lf 11476983971)) (node (lf 106115288670369) (lf 1835226) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411962027) (lf 693629115311538184) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 614411) (lf 11543085063) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 1008906384169156660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 1117024663613931632) (lf 1663051) (lf 1663051)) (node (lf 9445818464107209818288) (lf 792710507210866700) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10403111059) (lf 1835143) (lf 10403111059) (lf 10403111059)) (node (lf 11216124835161333678124) (lf 1080973873946427446) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 565269) (lf 134700107235348) (lf 565269) (lf 565269)) (node (lf 17248821441) (lf 7231916392896497319958) (lf 17248821441) (lf 17248821441))) (node (node (lf 828746454143238280) (lf 1008905282778464280) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642841255) (lf 1053962172457893952) (lf 105015642841255) (lf 105015642841255)) (node (lf 7181459523) (lf 1103503966308384816) (lf 7181459523) (lf 7181459523)) (node (lf 3244331) (lf 792723701350400036) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369281699) (lf 900825490133614636) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 136354743648356) (lf 15235326147) (lf 15235326147)) (node (lf 62129856929895) (lf 891813890416492552) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 1026919677798285323) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 1035937877538422836) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 9150666049822886068324) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 6493929535256949604372) (lf 1859763) (lf 1859763))) (node (node (lf 810731505810817156) (lf 1026938369496236043) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16174817457) (lf 963870384271835190) (lf 16174817457) (lf 16174817457)) (node (lf 1108007568553951430) (lf 1103473178908606496) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3227913) (lf 891795195497594902) (lf 3227913) (lf 3227913))) (node (node (lf 87971266199692) (lf 8412580072309605793816) (lf 87971266199692) (lf 87971266199692)) (node (lf 106115288719513) (lf 1835208) (lf 106115288719513) (lf 106115288719513)) (node (lf 1603336999258325028) (lf 1103492972668338246) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3424565) (lf 101166210678822) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 11074117765) (lf 11074117765)) (node (lf 56628540203047) (lf 14631141420) (lf 56628540203047) (lf 56628540203047)) (node (lf 1026930679425286276) (lf 119861129756758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361578709332299202606) (lf 5903624713299868942348) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695919) (lf 1116992772206690358) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 9150548929844295155764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1712209) (lf 1103473177297993736) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 747678908983590932) (lf 7986667575) (lf 7986667575))) (node (node (lf 963853893275631750) (lf 131956428636171) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12282388627) (lf 8855473083357955145782) (lf 12282388627) (lf 12282388627)) (node (lf 122060489179290) (lf 1103492970386636836) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162391) (lf 6494019610548032061466) (lf 3162391) (lf 3162391))) (node (node (lf 35736342749209) (lf 14630977560) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819259547) (lf 131956026703984) (lf 12819259547) (lf 12819259547)) (node (lf 108203214755541699262988326) (lf 134706147213416) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3195205) (lf 101166881767472) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1188959098322862084) (lf 10201686040) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 1035951071141085228) (lf 11208532105) (lf 11208532105)) (node (lf 127008023044291) (lf 1117010363788755030) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856913457) (lf 6124994649384040972300) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14026940557) (lf 15034023943) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 1026919679543509044) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 134702523580428) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 8191075027137100775446) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573011789929414664) (lf 131949851967499) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 30239992635415) (lf 14631305280) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269340878) (lf 1103478677137915946) (lf 123160269340878) (lf 123160269340878)) (node (lf 3211553) (lf 8781442900588476366880) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454617) (lf 1080983767537811480) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953575607) (lf 1117019164847833190) (lf 12953575607) (lf 12953575607)) (node (lf 66528037642343) (lf 8781316786604770230280) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391829) (lf 936859785516154954) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 90117) (lf 3162463) (lf 122058139566174) (lf 90117)) (node (lf 2885984291) (lf 1117015863091724312) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 1117024662405972080) (lf 1581121) (lf 1581121)) (node (lf 1621361844068098148) (lf 6272568599774962565128) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 110511187370117) (lf 1035911486507892760) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879620745) (lf 9150611975841031946284) (lf 11879620745) (lf 11879620745)) (node (lf 8486466157489772093574) (lf 15034171518) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1657386792661942320) (lf 7453178237092054122508) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027071633) (lf 131954818211952) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 9150666023434607001652) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 134699570495500) (lf 14430134467) (lf 14430134467)) (node (lf 2007277) (lf 6272640665065582018582) (lf 2007277) (lf 2007277))) (node (node (lf 101715094462613) (lf 7895981166252251250712) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437512780695877238806) (lf 131954281152576) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 141302345375905) (lf 134701583630378) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195173) (lf 101165807894560) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 98967589650476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231053472) (lf 16644784248) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1071986469458493610) (lf 6125057697579801018376) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1155085) (lf 119858310512647) (lf 1155085) (lf 1155085)) (node (lf 11611234467) (lf 7896071253637961613364) (lf 11611234467) (lf 11611234467)) (node (lf 129207314768067) (lf 125359358984292) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 7453376395475658784780) (lf 811059) (lf 811059))) (node (node (lf 7748434236364146507923) (lf 15435874315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 15033876534) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106488855) (lf 1103473178237517846) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 1270031589404983306) (lf 7896026202248525037592) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 7010591510958326464662) (lf 1080987068757049408) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15369789603) (lf 134703731900490) (lf 15369789603) (lf 15369789603)) (node (lf 3440941) (lf 765703203097755686) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (node (lf 15369347237) (lf 8633941012189639344172) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 15436071014) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897071) (lf 855758702970912776) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 98964502642699) (lf 647199) (lf 647199)) (node (lf 97318390292621) (lf 14631206964) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449862223) (lf 1080990362862747750) (lf 7449862223) (lf 7449862223)) (node (lf 2007221) (lf 675621313871790100) (lf 2007221) (lf 2007221))) (node (node (lf 47832447000599) (lf 117656804900950) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 1080983769551077430) (lf 3691421747) (lf 3691421747)) (node (lf 9076798001593970114710) (lf 1103490771094913056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195149) (lf 8191291199919214952470) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 13423018008) (lf 2214846491) (lf 2214846491)) (node (lf 12953526453) (lf 16644636792) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 1103512763877933126) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3424567) (lf 91266445148198) (lf 3424567) (lf 3424567)))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 131952938975276) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027664488512300269574) (lf 8486529212276024311894) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507192058031) (lf 828743704692031500) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 12886007872) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 1053962171652587572) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 1103490769484300296) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 855765298966937620) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768341) (lf 1117018060974129252) (lf 18143619768341) (lf 18143619768341)) (node (lf 169328347856916) (lf 13423345728) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825364418591) (lf 1103512761596231716) (lf 69825364418591) (lf 69825364418591)) (node (lf 3326231) (lf 7231916395095520575514) (lf 3326231) (lf 3326231))) (node (node (lf 1297071879269629968) (lf 131951596797976) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 12752076954) (lf 128657894473834) (lf 12752076954) (lf 12752076954)) (node (lf 135805726941351) (lf 630578720528236552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260743) (lf 891817192172601406) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548871) (lf 3342687) (lf 999903577189843006) (lf 548871)) (node (lf 3422871587) (lf 8855464059666025971736) (lf 3422871587) (lf 3422871587)) (node (lf 175926222913568) (lf 15034138710) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098538) (lf 7453160220494521352200) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 13490069641) (lf 1080947482513244184) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275492) (lf 1053936879261270060) (lf 101166882275492) (lf 101166882275492)) (node (lf 114912455614601) (lf 125358956331108) (lf 114912455614601) (lf 114912455614601)) (node (lf 141303419363505) (lf 7453205258689818394636) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 13422805003) (lf 1543675923) (lf 1543675923)) (node (lf 62125695688749) (lf 7896071254737473241142) (lf 62125695688749) (lf 62125695688749)) (node (lf 5973368901) (lf 1103473178103300116) (lf 5973368901) (lf 5973368901)) (node (lf 1720444884563640382) (lf 7305658333195195957270) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 88520954912905) (lf 8855211858086892765208) (lf 88520954912905) (lf 88520954912905)) (node (lf 101717107957911) (lf 8412679173491640680512) (lf 101717107957911) (lf 101717107957911)) (node (lf 1153045214564843680) (lf 134702523875376) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3211559) (lf 8781587015776552484896) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 100067101294636) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 15705309290) (lf 5033730115) (lf 5033730115)) (node (lf 15906726117) (lf 747672310840082440) (lf 15906726117) (lf 15906726117))) (node (node (lf 1206988890464952330) (lf 94567060717612) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 15772016811) (lf 8633941016587685855284) (lf 15772016811) (lf 15772016811)) (node (lf 1053962173196812426) (lf 1080992568462671978) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007267) (lf 8781559983183671934988) (lf 2007267) (lf 2007267))) (node (node (lf 10268876947) (lf 16644104312) (lf 10268876947) (lf 10268876947)) (node (lf 12953460909) (lf 131953610063926) (lf 12953460909) (lf 12953460909)) (node (lf 122609976631495) (lf 1103489670912180246) (lf 122609976631495) (lf 122609976631495)) (node (lf 3449251) (lf 101165136936982) (lf 3449251) (lf 3449251))) (node (node (lf 14698111123) (lf 8855256894083166552088) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 8855464081656258527296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15772442819) (lf 134706147819630) (lf 15772442819) (lf 15772442819)) (node (lf 3211569) (lf 855785095410728998) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 2483200005) (lf 2483200005)) (node (lf 99517413499013) (lf 119860190609452) (lf 99517413499013) (lf 99517413499013)) (node (lf 6778560517) (lf 136355548954736) (lf 6778560517) (lf 6778560517)) (node (lf 61030076833839) (lf 909801897425715208) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187975) (lf 963870384875814966) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 128654940913716) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040730831) (lf 1117021358905032810) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 6125012668180596998164) (lf 8121147479) (lf 8121147479))) (node (node (lf 84023517546408279848181766) (lf 131956026204272) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 1080987068085960758) (lf 3691405331) (lf 3691405331)) (node (lf 8120901657) (lf 1103473179177041956) (lf 8120901657) (lf 8120901657)) (node (lf 3326221) (lf 1071939182068957206) (lf 3326221) (lf 3326221))) (node (node (lf 2080595991) (lf 1026930676404617240) (lf 2080595991) (lf 2080595991)) (node (lf 136901614280857) (lf 1053959973971509334) (lf 136901614280857) (lf 136901614280857)) (node (lf 1892455) (lf 1103512764146368586) (lf 1892455) (lf 1892455)) (node (lf 3309887) (lf 7453367404769078444074) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122439) (lf 774702707851493400) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 963864886713696300) (lf 15503581351) (lf 15503581351)) (node (lf 98531217821735768159698950) (lf 1026938371241181270) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913796782) (lf 7453151215494289850380) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5435957257) (lf 123158187737095) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1026943872423198772) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1103503963624030216) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528440295513) (lf 936830092259754004) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48930482233367) (lf 1117019160485757030) (lf 48930482233367) (lf 48930482233367)) (node (lf 101716973625493) (lf 1026930679088971840) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195735) (lf 1103486373450989606) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162395) (lf 6493992592248802672672) (lf 3162395) (lf 3162395))) (node (node (lf 12953329817) (lf 8412679151501408124952) (lf 12953329817) (lf 12953329817)) (node (lf 35738356211759) (lf 1035953272043389028) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108016365720846502) (lf 6272559592575707807752) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3195211) (lf 1071961177267748926) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3424613) (lf 1071964470836527172) (lf 286739)) (node (lf 11476967587) (lf 9150620972045170425880) (lf 11476967587) (lf 11476967587)) (node (lf 106115691323553) (lf 131955757547606) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407546245323) (lf 8781325793804024987656) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 106507) (lf 810742494416699403) (lf 106507) (lf 106507)) (node (lf 101166882259080) (lf 100067638165556) (lf 101166882259080) (lf 101166882259080)) (node (lf 110514207752328) (lf 126458467958886) (lf 110514207752328) (lf 110514207752328)) (node (lf 1153054011731837136) (lf 7453250294686092181516) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10403094675) (lf 1785867) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672337) (lf 1026930678417883190) (lf 62125695672337) (lf 62125695672337)) (node (lf 729157) (lf 1103489670777962516) (lf 729157) (lf 729157)) (node (lf 17249018049) (lf 6494019608349008805910) (lf 17249018049) (lf 17249018049))) (node (node (lf 6789122479188201341064) (lf 900818891721572376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101717107859607) (lf 963875881829974080) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181475939) (lf 1103492971191943216) (lf 7181475939) (lf 7181475939)) (node (lf 3326247) (lf 828753601907441700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 10773348927598900822020) (lf 8412535047308448284716) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13356277955) (lf 126459138850916) (lf 13356277955) (lf 13356277955)) (node (lf 15906676909) (lf 7231916385199915925512) (lf 15906676909) (lf 15906676909))) (node (node (lf 139275) (lf 12080021515) (lf 139275) (lf 139275)) (node (lf 26941055131685) (lf 119860190674996) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1035953267077333092) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 6051207677487115059220) (lf 2023635) (lf 2023635))) (node (node (lf 12147957909) (lf 1032203) (lf 12147957909) (lf 12147957909)) (node (lf 132504104607917) (lf 8486466144289054965814) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 134702523695130) (lf 122609976533143) (lf 122609976533143)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 10805797005) (lf 7896071238244798824472) (lf 10805797005) (lf 10805797005)) (node (lf 101717107974297) (lf 9150666030031676768320) (lf 101717107974297) (lf 101717107974297)) (node (lf 57731139018789) (lf 134703328460868) (lf 57731139018789) (lf 57731139018789)) (node (lf 3326257) (lf 936849888703545382) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 1117002670294368300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125357748953282) (lf 1035947775424774230) (lf 125357748953282) (lf 125357748953282)) (node (lf 110621361578709332567834670) (lf 1071931485487693832) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1695883) (lf 1035927978913873974) (lf 1695883) (lf 1695883)) (node (lf 1062946280693907620) (lf 1008923976355463220) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 1103464381204840456) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 720657311219318804) (lf 8523800631) (lf 8523800631))) (node (node (lf 118209782161559) (lf 125359358771207) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170899) (lf 8855464076158700388406) (lf 12148170899) (lf 12148170899)) (node (lf 122610245001371) (lf 1103486373316771876) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 828753601236353050) (lf 3260687) (lf 3260687))) (node (node (lf 6375596055) (lf 1117002668952191000) (lf 6375596055) (lf 6375596055)) (node (lf 16711622809) (lf 15034171592) (lf 16711622809) (lf 16711622809)) (node (lf 61029808136231) (lf 134705073340504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440961) (lf 855785096081817648) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 109961364430872) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 1053962171115716652) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486189767) (lf 1053959969005453398) (lf 127007486189767) (lf 127007486189767)) (node (lf 1076488969238724782) (lf 666609717644263436) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 1638411) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 8486529193584326639668) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360086160) (lf 1103472078054785036) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 206716307046488) (lf 828750302432985110) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48929945329673) (lf 1117024657037197319) (lf 48929945329673) (lf 48929945329673)) (node (lf 1098977826827436180) (lf 1117002671636545600) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008928926708973774) (lf 134701315194918) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293467) (lf 6494019613846566944800) (lf 3293467) (lf 3293467))) (node (node (lf 15101075617) (lf 963853891597418520) (lf 15101075617) (lf 15101075617)) (node (lf 69823350956063) (lf 125357748371556) (lf 69823350956063) (lf 69823350956063)) (node (lf 9076870067985174806694) (lf 7453151213295266594824) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244369) (lf 999907981276201030) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 122052770775128) (lf 1106053)) (node (lf 12013854883) (lf 9150666008041444212760) (lf 12013854883) (lf 12013854883)) (node (lf 141300197630113) (lf 15302606948) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407411765419) (lf 6272613635771236352008) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1155211) (lf 11543830572) (lf 1155211) (lf 1155211)) (node (lf 10994736873683535806474) (lf 8855256909476329340980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 1486230763019452426) (lf 131956026097776) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1153054011731607728) (lf 855785093665898508) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 12013723795) (lf 1835019) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 1117002670965456950) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257321074708) (lf 134700107366420) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 1157561459784024256) (lf 7674638250666331865110) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 828750302635278472) (lf 8486313005409049673752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 105015642841239) (lf 1080983770222166080) (lf 105015642841239) (lf 105015642841239)) (node (lf 7181459491) (lf 134701986414640) (lf 7181459491) (lf 7181459491)) (node (lf 3260715) (lf 891813892295540772) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 105564659515436) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 15301853284) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574827) (lf 101164197281800) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253963) (lf 1080962875676033076) (lf 253963) (lf 253963)) (node (lf 1351106279510458404) (lf 1080973873812209716) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989323) (lf 1080989263351119972) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 828744804740546580) (lf 1728691) (lf 1728691))) (node (node (lf 1237015) (lf 1026938372113596502) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 123159933534262) (lf 16174686353) (lf 16174686353)) (node (lf 999917328870719638) (lf 1103475377931894816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260681) (lf 8191246163922941165590) (lf 3260681) (lf 3260681))) (node (node (lf 10738679956) (lf 8486367048604578218008) (lf 10738679956) (lf 10738679956)) (node (lf 136902151184567) (lf 15302459492) (lf 136902151184567) (lf 136902151184567)) (node (lf 1603338648727093284) (lf 1103496271203270726) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3473717) (lf 1071957877524906022) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 15033794604) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125357547602052) (lf 1026943874704900182) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192090855) (lf 6051198665889813790732) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 927837190414745734) (lf 100064618856502) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 1433647) (lf 963869284760207412) (lf 1433647) (lf 1433647)) (node (lf 184723389923344) (lf 1103478674856214536) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130791) (lf 7453250299084138692628) (lf 16712130791) (lf 16712130791))) (node (node (lf 7896026202252887867526) (lf 15033417739) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466531) (lf 1035927978309894198) (lf 1466531) (lf 1466531)) (node (lf 120410617757850) (lf 1103496268921569316) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211543) (lf 7231889373497756303386) (lf 3211543) (lf 3211543))) (node (node (lf 35736342700049) (lf 15033630744) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819194011) (lf 136354073215096) (lf 12819194011) (lf 12819194011)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 1071957878195994672) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188963496369373188) (lf 963853892201398296) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416589991) (lf 1053965469650599980) (lf 12416589991) (lf 12416589991)) (node (lf 127008023109831) (lf 125359359737956) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856716849) (lf 6272568601973985820684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715081) (lf 15034024071) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 8855473082258443518004) (lf 12819226795) (lf 12819226795)) (node (lf 712787) (lf 1103490769752735756) (lf 712787) (lf 712787)) (node (lf 136905708437688) (lf 720658410730946582) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10330573015638421454856) (lf 136348502573176) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 34638307581975) (lf 15033958464) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610177982670) (lf 134702523826218) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244321) (lf 855785095008075808) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454609) (lf 119856969007128) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 126457259999334) (lf 12953575599) (lf 12953575599)) (node (lf 66528037642341) (lf 5682272789415183171592) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490133) (lf 1071971072872398928) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 130854232637544) (lf 155653)) (node (lf 3422855203) (lf 123155503890456) (lf 3422855203) (lf 3422855203)) (node (lf 35738356162593) (lf 131954818138224) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 6493929528659879837704) (lf 1925227) (lf 1925227))) (node (node (lf 13490004101) (lf 1053925882802143239) (lf 13490004101) (lf 13490004101)) (node (lf 12416491657) (lf 1026915281496997932) (lf 12416491657) (lf 12416491657)) (node (lf 8486466157489704943750) (lf 1035953273251348580) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1657386792259289136) (lf 6272613637970259607564) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 14027202705) (lf 136352864723064) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 1080962875072053300) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 1103464382010146836) (lf 14430134419) (lf 14430134419)) (node (lf 17181868268) (lf 6494001593950499291158) (lf 17181868268) (lf 17181868268))) (node (node (lf 88520954929289) (lf 1008900884731887640) (lf 88520954929289) (lf 88520954929289)) (node (lf 11437512784544503480342) (lf 136352327729216) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 140752589668560) (lf 1103503965905731626) (lf 140752589668560) (lf 140752589668560)) (node (lf 3227941) (lf 101165808025632) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1138823) (lf 3342697) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 981883686356418604) (lf 1351717) (lf 1351717)) (node (lf 1153027619828400288) (lf 1785982) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1062978719843958954) (lf 6272631650169745866760) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 9887652990688889487364) (lf 1026915279751708683) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 129204227498147) (lf 981890283963154484) (lf 129204227498147) (lf 129204227498147)) (node (lf 981897982089117834) (lf 1053968771675144294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 909804096448970764) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 15704342539) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 125356540198966) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 1103475377260806166) (lf 52232641372183) (lf 52232641372183)) (node (lf 3252619) (lf 909828289865531414) (lf 3252619) (lf 3252619))) (node (node (lf 155032951603210) (lf 8412535036313332006936) (lf 155032951603210) (lf 155032951603210)) (node (lf 9076653869361651925158) (lf 123158188245056) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15772475619) (lf 134704134553680) (lf 15772475619) (lf 15772475619)) (node (lf 3457325) (lf 8781415882289246978086) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3473779) (lf 1409392645) (lf 1409392645)) (node (lf 12148056197) (lf 864785694911365164) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 131957099724906) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826572574767) (lf 891787498916200456) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647215) (lf 109963377696822) (lf 647215) (lf 647215)) (node (lf 130304007577771) (lf 15033860148) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027448523) (lf 1117019159881777254) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 675621314945531924) (lf 2023543) (lf 2023543))) (node (node (lf 84022336846697872777953286) (lf 125358956118027) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 119858982273078) (lf 3557187619) (lf 3557187619)) (node (lf 8120901719) (lf 1103496268653133856) (lf 8120901719) (lf 8120901719)) (node (lf 3244301) (lf 936831192845123606) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 963880281621315608) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703129) (lf 1638526) (lf 106115288703129) (lf 106115288703129)) (node (lf 1099004218327990436) (lf 1103496271471706186) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3522871) (lf 1071947978162110502) (lf 3522871) (lf 3522871)))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 12282290339) (lf 136350985551916) (lf 12282290339) (lf 12282290339)) (node (lf 12027736546106338197510) (lf 8634103164865969160278) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407411994831) (lf 7010429357724455305228) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 5435957261) (lf 12885426187) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 1080983769416859700) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595529) (lf 1103492968507588616) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577650871) (lf 882786897804951572) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 125353386295396) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387137825643986964) (lf 963880284305670208) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1576312102153994270) (lf 1103475378334548006) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3408153) (lf 7453277323980437848090) (lf 3408153) (lf 3408153))) (node (node (lf 10625612834976808763408) (lf 136349643374616) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 11946770586) (lf 131956429357168) (lf 11946770586) (lf 11946770586)) (node (lf 131407143297191) (lf 5534689829625983565832) (lf 131407143297191) (lf 131407143297191)) (node (lf 3293511) (lf 936853188446388286) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 104460584681534) (lf 155659)) (node (lf 6644097059) (lf 9150611964845915668504) (lf 6644097059) (lf 6644097059)) (node (lf 106115691389105) (lf 125358687682646) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545428901930) (lf 675614716802023432) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 13490135177) (lf 1116976279532273688) (lf 13490135177) (lf 13490135177)) (node (lf 96768164659336) (lf 9150666019036560490540) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455598217) (lf 1053968771272491110) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507191877809) (lf 738667311682322444) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812111379) (lf 14362001419) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446959) (lf 8412580088802280210486) (lf 62126769446959) (lf 62126769446959)) (node (lf 680005) (lf 1103475377126588436) (lf 680005) (lf 680005)) (node (lf 1720444884563509310) (lf 747680007421476886) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 101715631349909) (lf 9150359763266782461976) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015777091751) (lf 8486466149786613104704) (lf 105015777091751) (lf 105015777091751)) (node (lf 140752589553824) (lf 1103486374122078256) (lf 140752589553824) (lf 140752589553824)) (node (lf 3227943) (lf 999887084515426336) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 10773132750418740527108) (lf 7896026213243641315372) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5570601027) (lf 16107962480) (lf 5570601027) (lf 5570601027)) (node (lf 15906726061) (lf 6494019600652427411464) (lf 15906726061) (lf 15906726061))) (node (node (lf 11611021453) (lf 94566456066059) (lf 11611021453) (lf 11611021453)) (node (lf 15771984035) (lf 864790092957876276) (lf 15771984035) (lf 15771984035)) (node (lf 8634058124478159274122) (lf 128657893867626) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007251) (lf 76972793987084) (lf 2007251) (lf 2007251))) (node (node (lf 99516071190675) (lf 16643981323) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686289) (lf 136351656640566) (lf 11879686289) (lf 11879686289)) (node (lf 122609976631447) (lf 134700241453078) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 1794203) (lf 9150404799263056248856) (lf 1794203) (lf 1794203)) (node (lf 9076653868811560468630) (lf 9150611986836148224064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15772442787) (lf 1103489673596534846) (lf 15772442787) (lf 15772442787)) (node (lf 3244337) (lf 882806693175001126) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 123158725492780) (lf 125906229502117) (lf 125906229502117)) (node (lf 1459221259480481796) (lf 16107159664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 69826438324303) (lf 999873890375893000) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 119858982346806) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 131953475846196) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 1117024657439916144) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 6272586620770541846548) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517546408279781031942) (lf 14630838398) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282405043) (lf 123157517156406) (lf 12282405043) (lf 12282405043)) (node (lf 1549304248486510616) (lf 1103475378200330276) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3162383) (lf 999881587628425238) (lf 3162383) (lf 3162383))) (node (node (lf 4228112411) (lf 1035937875659374616) (lf 4228112411) (lf 4228112411)) (node (lf 12953526425) (lf 1080981571735781462) (lf 12953526425) (lf 12953526425)) (node (lf 61029942616135) (lf 134704133767248) (lf 61029942616135) (lf 61029942616135)) (node (lf 3350935) (lf 909820589123387434) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 810731504870522904) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 123159933452332) (lf 15503646887) (lf 15503646887)) (node (lf 118210990497987) (lf 8855473100950141190230) (lf 118210990497987) (lf 118210990497987)) (node (lf 8855513644349823500462) (lf 7674512144379207122956) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288604689) (lf 123158187737099) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1035951071677956148) (lf 7449468967) (lf 7449468967)) (node (lf 132505178546321) (lf 134699302060040) (lf 132505178546321) (lf 132505178546321)) (node (lf 1693419988264484952) (lf 1071938082557329428) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 48929945346057) (lf 126452897923174) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319140) (lf 1035937878343729216) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195727) (lf 1103489671985922086) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195163) (lf 6272640670563140157472) (lf 3195163) (lf 3195163))) (node (node (lf 15100813465) (lf 8486466127796380549144) (lf 15100813465) (lf 15100813465)) (node (lf 35738356211743) (lf 1053967670552903780) (lf 35738356211743) (lf 35738356211743)) (node (lf 1071983720075411622) (lf 6493920521460625080328) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342667) (lf 909835988728627270) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548883) (lf 3457381) (lf 108858631192646) (lf 548883)) (node (lf 12013838499) (lf 1035911485635477528) (lf 12013838499) (lf 12013838499)) (node (lf 141300197744817) (lf 136353804124246) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307900137643) (lf 6493947543058389352456) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 221195) (lf 109962706608172) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 7896026217641687826484) (lf 1400875) (lf 1400875)) (node (lf 114362699792520) (lf 1080992568060018794) (lf 114362699792520) (lf 114362699792520)) (node (lf 1153054011731837104) (lf 765688909446594572) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013707411) (lf 1785995) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 1035937877672640566) (lf 62126769446929) (lf 62126769446929)) (node (lf 729109) (lf 1103490770289606676) (lf 729109) (lf 729109)) (node (lf 17248952545) (lf 828755799991205910) (lf 17248952545) (lf 17248952545))) (node (node (lf 720660063086346376) (lf 98966247473176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135802102669479) (lf 1026940574693621824) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181492323) (lf 1103496269726875696) (lf 7181492323) (lf 7181492323)) (node (lf 3162411) (lf 765702102512386084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3309935) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 9150404810258172526636) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 128658162139236) (lf 13624713411) (lf 13624713411)) (node (lf 1080994218402152620) (lf 792708307113869320) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 253969) (lf 963869285364187188) (lf 253969) (lf 253969)) (node (lf 26941055131661) (lf 123158725558324) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 8855491123045232099428) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 6124994653782087483412) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190661) (lf 119861129429003) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833297) (lf 8855401025763917086774) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 134700510019610) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178761) (lf 855766399552307222) (lf 3178761) (lf 3178761))) (node (node (lf 10403094669) (lf 981890282084106264) (lf 10403094669) (lf 10403094669)) (node (lf 136901614297269) (lf 14362935382) (lf 136901614297269) (lf 136901614297269)) (node (lf 1603338648727339076) (lf 134703328591940) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3375413) (lf 101166210547750) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 109962706534444) (lf 1368103) (lf 1368103)) (node (lf 109964384813188) (lf 1053962173934288982) (lf 109964384813188) (lf 109964384813188)) (node (lf 110620845065368920025317422) (lf 5534689831825006821388) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 1080963975187660854) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907596) (lf 8412679166894570913844) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 1103469878763061256) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 738671709728833556) (lf 7986798679) (lf 7986798679))) (node (node (lf 118209782145171) (lf 125359358771211) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499315) (lf 9150611981338590085174) (lf 1499315) (lf 1499315)) (node (lf 122060489244874) (lf 1103489671851704356) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293455) (lf 7231871359099246788634) (lf 3293455) (lf 3293455))) (node (node (lf 6375858207) (lf 109961364357144) (lf 6375858207) (lf 6375858207)) (node (lf 9150449853405433594008) (lf 125358956937316) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 108203214782563847118798918) (lf 16442523736) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3522881) (lf 936849889374634032) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 10200743943) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879637157) (lf 1080983768879988780) (lf 11879637157) (lf 11879637157)) (node (lf 127008023060679) (lf 9150666042126304673878) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 8781316788803793485836) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 117661167050838) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 8855464075059188760628) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 1103475376589717516) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 140754200477940) (lf 7010483406417541988374) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 48930482233353) (lf 1117024658043895920) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098979476296204436) (lf 109964048711744) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123160269373654) (lf 134701315325990) (lf 123160269373654) (lf 123160269373654)) (node (lf 3326235) (lf 7453250305681208459296) (lf 3326235) (lf 3326235))) (node (node (lf 106113677861009) (lf 123159933288472) (lf 106113677861009) (lf 106113677861009)) (node (lf 11732417495893667069982) (lf 1053968770064531558) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 62129454243941) (lf 666607517547266056) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293521) (lf 108864000032838) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 130849266532440) (lf 1138821)) (node (lf 15235080355) (lf 1080947481909264408) (lf 15235080355) (lf 15235080355)) (node (lf 869299194036617376) (lf 15436824678) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 129207851638955) (lf 828750301493461000) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1269899) (lf 11543085067) (lf 1269899) (lf 1269899)) (node (lf 10994736874783047434250) (lf 9150404814656219037748) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175328513094792527882) (lf 136354072608888) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1153054011597390000) (lf 101164465717260) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 14161207443) (lf 15301640199) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 109963377623094) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1761367) (lf 1103512760522489876) (lf 1761367) (lf 1761367)) (node (lf 3162371) (lf 792716003695263766) (lf 3162371) (lf 3162371))) (node (node (lf 828750302635262088) (lf 8855247886883911794712) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015642742935) (lf 119859653361728) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504023779) (lf 1103512762401538096) (lf 15504023779) (lf 15504023779)) (node (lf 3309867) (lf 101166076461092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 125906229436579) (lf 7896071249239915102252) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 128658296356966) (lf 14161600707) (lf 14161600707)) (node (lf 62129856929871) (lf 101164197412872) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385035) (lf 1080962874132037643) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 1117002670831239220) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449731147) (lf 1117018060370149476) (lf 7449731147) (lf 7449731147)) (node (lf 1108019663920054450) (lf 7010438369321756573716) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 47830433718291) (lf 1035945571099918422) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607889) (lf 1026940574022533174) (lf 132504104607889) (lf 132504104607889)) (node (lf 1108007568553951382) (lf 1103478676466827296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 891795196571336726) (lf 3293449) (lf 3293449))) (node (node (lf 10738679948) (lf 8633941001194523066392) (lf 10738679948) (lf 10738679948)) (node (lf 12416639129) (lf 15436677222) (lf 12416639129) (lf 12416639129)) (node (lf 125909316706469) (lf 134703462678598) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522869) (lf 8781505954281794551846) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 125355869110316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125357748953220) (lf 1080987070233444438) (lf 125357748953220) (lf 125357748953220)) (node (lf 132507192090831) (lf 6124985642184786214924) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1187857) (lf 100064014286859) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 123159933517876) (lf 3288719403) (lf 3288719403)) (node (lf 1513271052884099088) (lf 134702523547656) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130775) (lf 765693306419363860) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870386017198214) (lf 1053967664244621323) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1466515) (lf 9150666024534118629430) (lf 1466515) (lf 1466515)) (node (lf 999919527894007962) (lf 134701180977188) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227927) (lf 7305676349792728727578) (lf 3227927) (lf 3227927))) (node (node (lf 10625612834976808763408) (lf 125354526933016) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12013887643) (lf 14631370878) (lf 12013887643) (lf 12013887643)) (node (lf 131407143526567) (lf 5903588682303826657288) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162439) (lf 8781541988576371720240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188963496839159814) (lf 1026904284635267079) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11879637129) (lf 1117015864433901612) (lf 11879637129) (lf 11879637129)) (node (lf 7896134315035445444742) (lf 126458871365734) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454063665) (lf 6493929530858903093260) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456905) (lf 125357748445284) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 9150620987438333214772) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1103492968776024076) (lf 5839151171) (lf 5839151171)) (node (lf 140754200461496) (lf 6125057705276382412822) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10330573015638421438472) (lf 7084324427007554584600) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437260579116744491030) (lf 125357211287616) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 141302345490641) (lf 1103486373719425066) (lf 141302345490641) (lf 141302345490641)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453030032) (lf 1026943870544150552) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115691372719) (lf 1080992566852059242) (lf 106115691372719) (lf 106115691372719)) (node (lf 1621357445551800420) (lf 5903633718300100444168) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359063) (lf 122058139484248) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 8191246185913173721150) (lf 286725)) (node (lf 6644080675) (lf 8486529178191163850776) (lf 6644080675) (lf 6644080675)) (node (lf 175926223028272) (lf 136352864649336) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 828744803935240200) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10268844169) (lf 1053925884748972056) (lf 10268844169) (lf 10268844169)) (node (lf 12416589961) (lf 9150620983040286703660) (lf 12416589961) (lf 12416589961)) (node (lf 114912455614661) (lf 1053967671760863332) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192107217) (lf 828750301761896460) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7674638256168252833928) (lf 13422804999) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 900825490804703286) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 1103469879568367636) (lf 14698569923) (lf 14698569923)) (node (lf 69826438225983) (lf 828753600967917590) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349911) (lf 8412490000317058220056) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091763) (lf 12885934144) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709957996704) (lf 134701583761450) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309861) (lf 1071957877122252832) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 810742499382820908) (lf 55528894275619) (lf 55528894275619)) (node (lf 1597507) (lf 15302656100) (lf 1597507) (lf 1597507)) (node (lf 1071985919098699946) (lf 6493992579054663139336) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1206973497100812292) (lf 1053936877918584843) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 15772000427) (lf 8412580087702768582708) (lf 15772000427) (lf 15772000427)) (node (lf 1053955576127045770) (lf 1080990369439416422) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1666396739890462770) (lf 8191264172823892541452) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3556941843) (lf 16107233392) (lf 3556941843) (lf 3556941843)) (node (lf 16174686383) (lf 126456051843126) (lf 16174686383) (lf 16174686383)) (node (lf 103367511432038939215151126) (lf 1103478675795738646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293443) (lf 101165136805910) (lf 3293443) (lf 3293443))) (node (node (lf 1270031589404983306) (lf 8486322012608304431128) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 9076653869361651925142) (lf 8486529200181396406336) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504007363) (lf 16443179096) (lf 15504007363) (lf 15504007363)) (node (lf 3522861) (lf 828759099599880230) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 15369412773) (lf 13423181868) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 136355146301546) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 8191246156226359771144) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 12214919222) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 95119232770189) (lf 125356405981236) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 9150666053121420951658) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 8781325800401094754324) (lf 8523817079) (lf 8523817079))) (node (node (lf 84023517438318590189256710) (lf 125358956437604) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 1026943872557416502) (lf 3557187603) (lf 3557187603)) (node (lf 5973401625) (lf 134700912541728) (lf 5973401625) (lf 5973401625)) (node (lf 3260685) (lf 999881586957287446) (lf 3260685) (lf 3260685))) (node (node (lf 4228128799) (lf 119860190445592) (lf 4228128799) (lf 4228128799)) (node (lf 12416622745) (lf 123159665246294) (lf 12416622745) (lf 12416622745)) (node (lf 9003074083391570215076) (lf 134703731114058) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244351) (lf 792726999885283370) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 11543756844) (lf 15503515811) (lf 15503515811)) (node (lf 12027736550504384708614) (lf 8855464093750886432854) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407411994799) (lf 7231790286609372577804) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 2214731785) (lf 963875882433953856) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1117012566435889204) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 1103496267042521096) (lf 132506252353743) (lf 132506252353743)) (node (lf 1117028512710705334) (lf 891794097059708948) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 48929945346069) (lf 125352782102539) (lf 48929945346069) (lf 48929945346069)) (node (lf 169328347742228) (lf 119860190773312) (lf 169328347742228) (lf 169328347742228)) (node (lf 1576329145188204574) (lf 1103478676869480486) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3490073) (lf 6125057710773940551712) (lf 3490073) (lf 3490073))) (node (node (lf 1297071879269580816) (lf 981902376712192024) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 104465551409306) (lf 136354475868280) (lf 104465551409306) (lf 104465551409306)) (node (lf 135805189808295) (lf 5682263782215928414216) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342663) (lf 104465953390654) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286731) (lf 3375461) (lf 1071961172301643838) (lf 286731)) (node (lf 3422904355) (lf 1026904286380720152) (lf 3422904355) (lf 3422904355)) (node (lf 106115691389089) (lf 126458199326806) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630361895557480490) (lf 8191029983444245594120) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7379382255801213173892) (lf 83571944439832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101166211170440) (lf 1080958477025542188) (lf 101166211170440) (lf 101166211170440)) (node (lf 114362699792580) (lf 1080990369036763238) (lf 114362699792580) (lf 114362699792580)) (node (lf 132507057660081) (lf 828753600296828940) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812127763) (lf 1785863) (lf 1812127763) (lf 1812127763)) (node (lf 35737416605713) (lf 9150449851752004452406) (lf 35737416605713) (lf 35737416605713)) (node (lf 679957) (lf 1103478675661520916) (lf 679957) (lf 679957)) (node (lf 17249018097) (lf 8191102048734865047574) (lf 17249018097) (lf 17249018097))) (node (node (lf 101715094446217) (lf 774702707247513624) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015777091735) (lf 8855401031261475225664) (lf 105015777091735) (lf 105015777091735)) (node (lf 1859683) (lf 1103489672657010736) (lf 1859683) (lf 1859683)) (node (lf 3260711) (lf 87967910264864) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 10773348927599370608674) (lf 981884785868062764) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 6644342851) (lf 16644833400) (lf 6644342851) (lf 6644342851)) (node (lf 16175177957) (lf 7453250292487068925960) (lf 16175177957) (lf 16175177957))) (node (node (lf 11610988677) (lf 109963243479092) (lf 11610988677) (lf 11610988677)) (node (lf 8633859947400709554314) (lf 13423247412) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1117024664016584816) (lf 1695823) (lf 1695823)) (node (lf 2007219) (lf 1071933684510949388) (lf 2007219) (lf 2007219))) (node (node (lf 12147925139) (lf 16644137080) (lf 12147925139) (lf 12147925139)) (node (lf 16174686381) (lf 12214845494) (lf 16174686381) (lf 16174686381)) (node (lf 118211661586583) (lf 134700241584150) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 7305766419586253045782) (lf 3514795) (lf 3514795))) (node (node (lf 14698111123) (lf 900825488791437336) (lf 14698111123) (lf 14698111123)) (node (lf 106115288719541) (lf 1026926276613275712) (lf 106115288719541) (lf 106115288719541)) (node (lf 1876069) (lf 1103496270666399806) (lf 1876069) (lf 1876069)) (node (lf 3260721) (lf 891813892429758502) (lf 3260721) (lf 3260721)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 1035937877001551916) (lf 125905692565637) (lf 125905692565637)) (node (lf 125907571876035) (lf 16644030584) (lf 125907571876035) (lf 125907571876035)) (node (lf 69826438324271) (lf 74773770731528) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695889) (lf 1026920779659116598) (lf 1695889) (lf 1695889)) (node (lf 130303739076749) (lf 136351522422836) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 1103458883646619656) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 6493947549655459119124) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615582834835) (lf 14630764555) (lf 100615582834835) (lf 100615582834835)) (node (lf 1482931) (lf 8486529194683838267446) (lf 1482931) (lf 1482931)) (node (lf 122610245066955) (lf 1103478676735262756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 1071939182069088278) (lf 3211535) (lf 3211535))) (node (node (lf 6375596059) (lf 1053952274168889368) (lf 6375596059) (lf 6375596059)) (node (lf 16711688377) (lf 1117010368754810966) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616103) (lf 134704133898320) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375425) (lf 909820590197129258) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 819738704125280280) (lf 1368199) (lf 1368199)) (node (lf 127005875298467) (lf 1026940573351444524) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007083520195) (lf 9150621006130030886998) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317913600174) (lf 666609716570521612) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 5436088337) (lf 1638407) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1080987067951743028) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353681) (lf 1103512759717183496) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161192) (lf 1071938082557460500) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619751945) (lf 1080992560946429963) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098979476296319124) (lf 1053952276853243968) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123710025162959) (lf 1103490771497566246) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 828753601639006240) (lf 3244315) (lf 3244315))) (node (node (lf 12953329809) (lf 8634040080386325397528) (lf 12953329809) (lf 12953329809)) (node (lf 69823350956087) (lf 1080989268317175908) (lf 69823350956087) (lf 69823350956087)) (node (lf 1108012517094375590) (lf 828743704423596040) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3178833) (lf 936857586492899398) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3539301) (lf 111057654448202) (lf 548899)) (node (lf 15235063971) (lf 8855491081263790243864) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744801) (lf 14362329174) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407411962059) (lf 7231817306008113594376) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 352267) (lf 109962705862667) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 981884786404933684) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114362699776136) (lf 1117021365079048298) (lf 114362699776136) (lf 114362699776136)) (node (lf 1085498367919390896) (lf 7453277316283856453644) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14161191059) (lf 1835015) (lf 14161191059) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1053952276182155318) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973254165) (lf 1103496267847827476) (lf 5973254165) (lf 5973254165)) (node (lf 17248952513) (lf 765694405930991638) (lf 17248952513) (lf 17248952513))) (node (node (lf 828750302635278484) (lf 7896017195049270280216) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 135802102669463) (lf 1035947773948379200) (lf 135802102669463) (lf 135802102669463)) (node (lf 6913024067) (lf 134701986283568) (lf 6913024067) (lf 6913024067)) (node (lf 3195179) (lf 765702103586127908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1597603) (lf 3342703) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 819749698637578284) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 131956697071716) (lf 14161584323) (lf 14161584323)) (node (lf 1957999) (lf 855785093397463048) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 119858848161844) (lf 385041) (lf 385041)) (node (lf 24741897609229) (lf 1026930678283665460) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 1053967665586847844) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 6272568606372032331796) (lf 1859795) (lf 1859795))) (node (node (lf 12147925125) (lf 123159664713814) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 9150548930943806783542) (lf 12953460881) (lf 12953460881)) (node (lf 135804116066455) (lf 1103472079396962336) (lf 135804116066455) (lf 135804116066455)) (node (lf 3211529) (lf 8781505945485701529622) (lf 3211529) (lf 3211529))) (node (node (lf 10805747853) (lf 1008911879848329240) (lf 10805747853) (lf 10805747853)) (node (lf 12953526455) (lf 1786056) (lf 12953526455) (lf 12953526455)) (node (lf 1603338648727339044) (lf 1103512763743715396) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3391797) (lf 999900283486847014) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137507) (lf 117659287601196) (lf 56628540137507) (lf 56628540137507)) (node (lf 1026930679425286276) (lf 1117012568717590614) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 110621361578709332567638062) (lf 5682263784414951669772) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1695879) (lf 1080963973643681803) (lf 1695879) (lf 1695879)) (node (lf 1062944631225090188) (lf 8855401024664405458996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 1103472077786349576) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 828753600833699860) (lf 7986798647) (lf 7986798647))) (node (node (lf 819738705199775878) (lf 128657893703691) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388643) (lf 1026920779055136822) (lf 12282388643) (lf 12282388643)) (node (lf 122060489244826) (lf 1103490771363348516) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326223) (lf 747682206444732442) (lf 3326223) (lf 3326223))) (node (node (lf 1318945) (lf 117657945423896) (lf 1318945) (lf 1318945)) (node (lf 12819259563) (lf 126458468565094) (lf 12819259563) (lf 12819259563)) (node (lf 108203214782563847118798886) (lf 134706147213400) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 101166881636400) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9739988966106397196292) (lf 10201653272) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508069) (lf 119858311184428) (lf 12416508069) (lf 12416508069)) (node (lf 127007486173379) (lf 1080981566769725526) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856913489) (lf 6051207673089068548108) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 11879456909) (lf 14631370763) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 9150611980239078457396) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609906933904) (lf 1103478675124649996) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1153058410315284664) (lf 720658409657204758) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10330573015638421454868) (lf 131950456062064) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1499191) (lf 117660629778496) (lf 1499191) (lf 1499191)) (node (lf 123160269373646) (lf 1103512761730449446) (lf 123160269373646) (lf 123160269373646)) (node (lf 3178785) (lf 7674638256163890004000) (lf 3178785) (lf 3178785))) (node (node (lf 123705863905425) (lf 1026940572009267224) (lf 123705863905425) (lf 123705863905425)) (node (lf 11732696719070564040734) (lf 1080990367828803686) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 66527500755045) (lf 666607518621007880) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342673) (lf 1071965575314260038) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 1116976278928293912) (lf 12013887651) (lf 12013887651)) (node (lf 1153027620231119024) (lf 15705260138) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1071986469458690250) (lf 720650713075810312) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1400971) (lf 11543863340) (lf 1400971) (lf 1400971)) (node (lf 11745468587) (lf 900825490670485556) (lf 11745468587) (lf 11745468587)) (node (lf 120410416439491) (lf 1053967672163516516) (lf 120410416439491) (lf 120410416439491)) (node (lf 974947) (lf 101164465848332) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 15301640203) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 117659958689846) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 1103469879702585366) (lf 52232775721031) (lf 52232775721031)) (node (lf 3187075) (lf 792716004769005590) (lf 3187075) (lf 3187075))) (node (node (lf 1269787) (lf 810731504266543128) (lf 1269787) (lf 1269787)) (node (lf 135802505322663) (lf 1026943873228505152) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772459235) (lf 134703329247300) (lf 15772459235) (lf 15772459235)) (node (lf 3375405) (lf 90166933520420) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 12148121765) (lf 981890283426283564) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 131956831289446) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929839) (lf 1071957875511640072) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647179) (lf 1116991672695062580) (lf 647179) (lf 647179)) (node (lf 1351104630041640972) (lf 109963243405364) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989319) (lf 9150639029324633423974) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 7231799298206673846292) (lf 2040053) (lf 2040053))) (node (node (lf 30238650343447) (lf 1080981567373705302) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 1035947773277290550) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108003719927611542) (lf 134702523744288) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326217) (lf 8781541974282720559126) (lf 3326217) (lf 3326217))) (node (node (lf 10335977612) (lf 8855301930079440338968) (lf 10335977612) (lf 10335977612)) (node (lf 16711622839) (lf 15705112682) (lf 16711622839) (lf 16711622839)) (node (lf 130307497435301) (lf 1103503967784779846) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359031) (lf 8191246172719034187814) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 10847144912192639614982) (lf 126455380754476) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 1117015867252473942) (lf 1630279) (lf 1630279)) (node (lf 132507192090799) (lf 6272559594774731063308) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1140957193) (lf 109964048203783) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 1026940573888315444) (lf 3288719399) (lf 3288719399)) (node (lf 1513271052884099088) (lf 1103486371437723656) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16712130743) (lf 792714904183635988) (lf 16712130743) (lf 16712130743))) (node (node (lf 963870385950048390) (lf 1080989263955099748) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1482805) (lf 1080963974583681078) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 1103503965503078436) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 7453250302382673575962) (lf 3277079) (lf 3277079))) (node (node (lf 1297054836638023696) (lf 126454038577176) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12752142506) (lf 125359359590500) (lf 12752142506) (lf 12752142506)) (node (lf 127008828350631) (lf 6493884492663606050824) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211591) (lf 96764003287088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907717) (lf 1026904286984699928) (lf 9731907717) (lf 9731907717)) (node (lf 12416508041) (lf 123156846067756) (lf 12416508041) (lf 12416508041)) (node (lf 8486430125394151096454) (lf 131956429504624) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657386792662138960) (lf 7453160222693544607756) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 14026940553) (lf 126457260073062) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 1035926878798266420) (lf 12819226791) (lf 12819226791)) (node (lf 5839151123) (lf 1103496267310956556) (lf 5839151123) (lf 5839151123)) (node (lf 2105589) (lf 6272631657866327261206) (lf 2105589) (lf 2105589))) (node (node (lf 88520954929301) (lf 900814493674995736) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512784544503578662) (lf 126456722931776) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025113761) (lf 1103489672254357546) (lf 123710025113761) (lf 123710025113761)) (node (lf 3326241) (lf 909828290536620064) (lf 3326241) (lf 3326241))) (node (node (lf 1335331) (lf 1035951069798907928) (lf 1335331) (lf 1335331)) (node (lf 12819292335) (lf 1117021363871088746) (lf 12819292335) (lf 12819292335)) (node (lf 1621361843598311524) (lf 6051207670890045292552) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490135) (lf 12348883032) (lf 3490135) (lf 3490135)))))))
set_option maxRecDepth 524288 in
private def p40526 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36a8cac67b09b9077620281dca32713a434e51918fba1cd28c7c76d0fbd46361de83a4a31745040f250fda1fa031a8c4c2e52195461e0ba81dea30b04148c051838fbe1fae42c87eaa303027c17880daa1cb040406d474d80c6031c3a688570e6a01e400390cc866b0cd406d4759a1ca1d6287fc0c721fe051a256c0a1095945fe03782f301b501f6893807c8953028426784a8a2fb13242bd517b86f64372054c03d015145e639c8798a2ef03a425c8724a2eb12c4031843108c945ce0318464a2e303a425f85d10e49459e03191668eaf1d5c063516f8e0e0fda8b6c0c70e9a215c39a8078a2d7018c0b481468e4b018c392514382d2450a8b4c74d018d459e0038078a2cb0ce421150cda19a0972421c85b10861a9a8aec06322b9458e39c87aca2c3039c8afc06300f945760208074a2b705a407382df21b94566031804300ed455e202831ca1bb018c88488090f22096c009800721b94426031873d0ec2442287ed0fd04c11f2641987c8a1c3031c87081e4a2ab1d743b750e78032031c8738720a2a720243ce515185ee19ca3edc8470fb5453e088912e8fcf1f343f3514d90121dca3a7c74f018d415e06384df20ae1d328a5c2f70d2545263fd840aa24f449c0ee514780c6037c0528077228b1ce43a24297812e0a5a8a1c06301ce07140ee814522831d743bd513f90661e6a89ec7f70f9a1d2a83dc79d10121d22433c1f90b191fee40687d28e5f1cbc3fd484d8d8e1bba406c84f10991d563aa80c68fff1ffc40688668ff3216c3fc47958f2a41ec18b513ba1720d8289cc1f3084544de2c891358bee410242ec85f10ba42fa899c4cb01b544c626b8576a25f01b41c78156a25b215c3ca512b88060c72894c8470f19449e3bd8739908e1ce288ec067223944960b481dca247019406390ff0299448685c86eea23f1e5c882831a831701440c5511d807e01d285dd0bb0ddd1d0e42c8742a18f431c18d40b1813602c288dd02f101d443e04b80670412443c14c878b223321643cb50fda1fa1e3288bc1f30849445604d8059016303e405850f980ce443a3f0c0a109511e260278051037d1ca605084c509511c7e3c487910e3e1ca439a87e521f11d463a880c68e4b031c3a687510e3e1c9439a87e121f343e403c5113908e1f82888c79110121f92887c20904b94436218852508d5442e33d8a11143a191c50b510980ea00140a25107814a0c5c3a1910590b21eaa881c0a12203131406d50fba1f6031a3aec8470eb943fe3ae90fd908e1d4287dc75320e605123d8c7290f6143e60048464a1ef026c05850f590ae1d62879c0650082039c0b4883d80ea031c41e8734a1e320cc3b84457890e115a86cd0d90f1143be0e58144a1db0bfc1d450eb90ae1e223b6c8590ed91f7642b87dc8347068c874c0c70eda439e42c874ea1cb1c7c871c77703bd438641e8776a1bf04440ab475f8ebe20cc3c750dd828a01d486dc75921b3215c39a50d7891614e286ac09b21a702740de50d18e521e42867c8611053216c41450cd8f22031c3948754a197082412d50c9862e431e06387a9107b215c3a6472d8e5a20f2862c6c70e1640c43765035848e42223e2c4d30af51cc63639034843b1cc43e2421b8436087435e472f8e5e214a399c73310b9430e043819aa183054c1d450bf8d8e1c3285ec6f121770d8c85cc84b0f6f216c3db50b58d8642d2395c84d0e561f4c20347338e66212437850b7860e101a85ac34d06dd0eee36f86bf0e260eec37c46f78d7e1c3c37b50b38d7e1c3c37a50b18d8e1bc2857c215007142b6369870c879704cc1e550ab8f9e1efe42f87be87971afc1a783cb06dd1ee63dc84090e561f4a854c85d10be1ed2853c34306c542960468494a147050c1c050a18242047c35e47678e5e1d9a84fc4ef0b19427635f86f4a13707cc2c647fd90be1ff284cc3e107c60d6c157433d909e1ee2194c33d0652036a84bc22105fa0aba84ac31503b6102a849c2f9055d20e642e885f1071424636983ef06fd423e1f083e5013e084c17d82aea11b14cc29581228a8310ec2a0508b8142133421d84aca1131b0c1e1836ca1034204841d083210f17d4842c5fb1881420e62585f7187d420661c8c370bf230ca37ec7110df941fe18d907d8f1241ee42b87a8a0f301c423f86e108f9062e03580fb0316023a83bc009000a0004259852308c6051c83ac7e320e720cc3af5071869e0db2837c09f07c9085e06980d70071085610a82170d7941b603884cd08f941ae349869d05ee41a626b80daa0cf1ac435b853ca0cb1c4c37e50638db61bea401c8571005418635f86fca0bf15fc82ec4c909ed416e080833ea0b3136c3ee905790ae1fba82ac2f70ce1150605084cd094914ee2a086b30a75160e2c187048afb15f438250538d86091c2e45047814210d48235051898e01c4243843308fd410e2639042a09f15fc826c4c90aed412e03584c7091611fa824c06b01fe12340475047898a1292822c4c7091611f2821c48b09ed08f6128823d0071410637785b7207f212c408c85b102140f635d86b3077a09b41d4503b8bca408281cc117024206ea81bc4e309d6036a81ac6ef20671c2c818c849205f217c42e502d8d961524378502b8d661ab438883c10df140a62a28c5ca04f1b3437850258de21a841b0502386221a12810c21905f209ca80fc3110575) (ReplayFast.packedGroup 6 0xd408a8117090a499e2ed85e10d794996088853302b1498e17a833e9c17382c0b38e4aa4c310fc21e86bca4bf1f9c231525d812e0b9c0d140198f0e006292dd0d90ea5496602d9257a382115220dc41b0e09495616690f68ee304343b8506ba0d61612929c37722994946100915d21b2096a927c34d06d949362698484a49712d4417524980ae43da923c57f03f9471e17291c6a48b00f4921c07724834514053523f8e7e48f63fb84dea47742ac203477184121dc291cc59f0b8148c691884008d2301b406d468f8d221a3c3825237821e069a91ac0f700b20b2c87b523386ee1002918c35507c948be31882d6a45b0bd48cf522b8ce219bc914c5a50c49489e2148462a44b197406d52238222057a910c72d0d4d449e0369126a43f00ec03d521d8e861de290dc753002e119290cc4d70859485e1bb8260a42b0b7c2e786790ca941a61819068a427167c31252118b4a17ba907c75f04c14836269847ca4173a8c2e88ea8a413131c23e520786c21edc3e88406a40b131c27852038ab615ea900c2cf0e0947fe88e91c70e6947f68af91fb8e761df40ef51418a42077c8a08146a3f30b7c2e7867920fe1d4a8fbc5250299438e41790e2a3eb16cc11851f38066094a8f8c12f046e00e28f7c3cd080147b68aa81a6a3d7075c0dd51e988661212054c0e9056a02a28e3c209238d479e28e91e58b9612123b8c1a70ee20a728f1c21504a53d0686c91889d833b040b281731e813ba639c80789d833b040b68ee8a37b03a48de517981d20b741599178a3c31b0c35f83d4a38f44b414e45978e4e1ed2216c3030ce10976086820900ce0b7404b82b3238e012c41a829904ba1e643c291290e4608c4116825b0b2e0d0c36b84090fa22044421842d0b69477e2638484a3bb18b416951db8b2241028ecc30323af135406d511f85ba447c14c51d58fde136a8e9c0f521ed4746019811b06de094a8e7c30301b5473687a90ee88b310cc22c51cb81f213ca8bcc20300820a648bc8076a39318b416a51c7812e0acc1018794a38b45e403c47498532454c3a480a4a3871f5420451c1887210dc35e51bf80ee436c87751bd8cf612dc26e51bb860610028dcc7bf0f69468e3879060a2ef038c02382b9220d45ce08184f0a2e30eac0ac516b86d645a602e8138a2b71d0c052515782d243ba1d5c6e507490e8e1d186b50755451e1309111a2221192887c78b22320a7203ec06300f91e5616e8794a20f024c88350cd80ce433287ec06721f944360288138a1e702648bb506f85be45c238fc0690e3d217e0e290f290b712d426f485985c2455a42bc4bb2219213e0499146908f0274837484580e2468a420c1c522d520fe0e2915a906f12cc8b940a9812602a241ac2e5221d01e6031807880f7018c03d407780c601da12dc06704b50a6e04b829a8533025c14c41a7812a069a233c06908cd11960348464814b024c052446380d2118a235c06908d511a6034846884bf019c12f426380ce098a130c06704c10536032814c828f01940a3414980ca05220a5c0650295051603281448937026424d40a78126029a055c09301550a7604b829c893b026424e41a5812a069237ac6bf0de920ce0c391ae8f87213c3e14813909e204a3d0c85b0f411c8e42387229043211c4104785908e1e12417c85722d11c7642b871c8fd3215c41747d790ae1fa23eac7d70fa91ef63eb87bc8f4f1f5c3d347698fae1da2416c83f1059206e41f881a902b20fc40a472790be1c9a413c85f104d206642f88188f9b1f3441b48258f9a2092405c7cd10151fde3e687f69013202441a48239012208a3c3c8090f0d201e4198806900320cc400477d90661df2390c8590e411f6642c87d88f0721643c146a7908a1a9a393c8410d4d006639380188e471c8c00c47218e42006238ec71d003101d6073806300e946260339188a1df043c03290eea12f027c84b5093813e424a37ec6bf0df9418e35f9062a0cb1afc832504580e24112821c0ff2085417e081905e894b028425245c38d82170a1b8c6c306e10dce3618372a07701bc81d44a78142129a255c0a1095509ce0378272855f027c157447f80e211fa0aec06d02b9057e036815e811f01ac047415b80da056a0acc06d02b1170636085c08b931b042e445c58d8217122e3c6c10b8d0dbe361836e86eb1b0c1ba436d8d860db237dc6bf0df51be635f86f8890301c4240448380e2120a23ec07108f9453e0c1914ea36f1b6c85950718d8641c2836c43b20d940860379020a24f0c0c899415780da061c0ab4075a24e01d286fc06d02fe437a8dac5ab007146ce088914d80da055a3d2c2bf0f7620fc3d2511d81d244723cbc06d030a055a37ac6dd0de90976033879904ba1e5a882c2e101da101418b47958f2a0a723ced1050f2d068604a81cd021e0bac104829d0f3a20243b981a0890b01c4242513f8aee15e4865c5010ab51dc689f87708f9720243e5478d85d6019c0e683f50f1a432a3c8d14d0f211e363c688470f8d1fb63e687ec8ed7215c3b551b18126038c15c80470149097642388590f0a1e343d5823104ba17d418d51af80de0e4c0ab51ad806e116a8d5c4750a7d412602a9048a3530bf4339475380ce0972063c753018d469e15891a5809e03cc87b51a3820a468626380daa33f04148cec4c901b5466e01a845aa3330c9406d5197864e)) (q (ReplayFast.packedGroup 6 0x152c4e589d11e16273278bc6f11092215481787d50e1a10245ce4f0b8bf2476a776c5030a6210fc35e4ecf9bf20f541a781fd1dda15fc20080d101aa0bec1f281b103520dcc7678245046e3b7424a4eed9dda3c1606c84009ddb3b347608dff01a20f940d881a906e6055c12282370a763b7623680389d9b01b47664ec78a024b3a2dcc5930b713b066ff80db013a0f92719d2ab0c15384e3408e0b8e5a2142701d2bd204d37e699e81fc9be74a242314deb9d6e37ac7058df29bd73adc7018e131bd6181c6fc4e1382ce38ca701ce030c0e384a75bcec11d6e05940b98f4b0c0e3c5a75bcedd02da3adc3038ec69dbb3b743038eec9dfb39bc0b68e549d9f0a141b9933e9c9712943134e339bc638ac7288e311c96038c02282b50c0e1d226f6cded1c6a145c7194ecd80e214ea765c10301ea39b2764cf3d1e7e173c7854385896615cc234437d86fa1a841c24ebf8c0e447a75cc2031df93ace01e80a69c2f0ad470b4e1985c63e9270bc0a520f60a5a70ac5e504e50436086840f06ee4d04086840f269207f26fdc1cb246d379e3a180a6821b063408683d9014606fa086cde71bf6043232bc6070cad37fe04f82fb01b537ee0b0851d021e4d126f3c10d081e1aec35a81870a7a14fc0c681911bce0bfc9194de787b206fc1ad835d07ae0f6403884d302c2026c94f82f51d6637fc01d805b1c2a37ec6f38e190a2e385a6fdc4d302c24d449a786051d7237ec7654eb99d7e47fc75c8f5a9d7f3b348bc8ec89d7347fc75c4e1580e2134c94f82db00ca3d6470a8f511d9e3d8c04b8209021601ec39a912d0e3a0a742158605269e3d9275cc5171ec137ee7ab85171ea90976085810f1cad04361bb840f0d761ad40c3853d0a7e01c4269818d021a09746fd8e7d1d6b0bd42004dfba6961ad435d81870a7e01c429e84d303224a7c17a82fb1c0a3c746fd80eb1e363ad475c805b0a2e3c6275cc57f1d720b4c0584eb9a1ee18c427a4eb583663ace02c86af0d761ad410a809b06ba37fa6fdc18703221ad435d853f00e214f4269929f05ea381401f8377081e46ec79082fb1e260bfc78282db02c201dc39a90eb21f2173c78f425d9d72395417a929e821b0ddc35d86b5030e14fc0c6819102c24d3406882db05fe0bec0868eb51d6e37940748377081e46ec76380710d6a1abc35d825d007601040218eb31d7e0854219877186ba00e212ec0770e6a43ac87c85cf1d8904361bb8187269a0bec17f82db03220f6408680b501d2380c6fd8e0126a61dc2086c35b06ba0f641eb8187031a06440b083e9269a034416d82ff037e09747018ef11e06043488e87350ed6069212ec6bb0d6a14f429f8dff02c24d4c12e4dff80e2134c01c843b26a109760eb803b00b24d543cc873900ee37ec700825d1bfd4d5614e829904123bf29a9c6b50d7614fc29e84d30c0a4d3c9a8c1ed227d4d3e269843b094d4d362078400a697103c9a4c377268f0334200515ba2b61cda87fc06521fd4d160e581a722aa051a9a1c06100714d061a7933f87aa4cf636e933b8e22427299cc5a7266f1b8c35e5335819e0334337479d85ba0c5c3ce829685330b7410182b305314cce26085cd08c94cc633d831ca65f04640af532d89a6120a983c4cd260d4cae36f83b50df14ca6305932787d20a541ef532587b248c2166c2cd01ee43da991c3f926430d541ef531da63a109298fc4d720a94c76916858ca63716442db5221a4421a0298cc32b08494c5e1e79064a62b04cc1b75313847e0db2988c7130e094c3e2808556a61b18ec385530b85f61002984c6290e094c1e21d847ea60b16d4409882aa6071c3c382445d8c5e1a72229c45300461172980c43508a94bfe84e86b10b854bf63de8360a5f71ae42e352f983ae162297bc34f07c94bd6049809705794bce1268372a5e30f141ba52ef835a06fa976c3010ce50e9e37283a6a5d71c5c19c8694a5d31c642c2506b820241aa973c7150e094b96046819ca5c71c54274858ca5c30d0c1f78380a5bf1adc2e185c100c210dc22a52dd83da161a96dc6e502a60e9a96cc2a707c9183631d860ca5af167c30f52d583e61082969c3e907c14b4637281530a794b3e0d68556a59b023424b52cb8e2e0ce421252c990961bc2963c7170e094b0e9618362a58b168c2d08038a5871a8437843358132025c306432386460cd2960d2bb0b154afe37892bd8ff6102295dc1f101b50af618882bca573091c1b652b787d2102295ac6ab0c3d4ace1538620a5630a9c1ef52af84260aba956c099012e4a92955c80d10554aa6195841ea54f132427780daa54b164c30752a380ce1f9488990d10ea2003c3a952a1813212f4417529f813603d406d529d8e861f7a94dc431253311942b9d19100f11546269852b0aa207c42b952978206467294ac0650a4a215c83a814ca5270b8420283f4a523010c947c0e900f14a362d2861ea4e3038c938528b80861194944d19100ed4a1e75585d31d451e5e08c8796a50b15c42808554a507033c066842d25031694337527f8cee173432a521d814a48740ef527d880a071c03a527b82b249e61de815ea4ef07441bd8144a3ff0b948ff52758a0215ac2aa5273833a4532906c4330a6648323a4c2e504121d22938c0490149484e3159212a23f0acc101911ea4df016c87b526d882607f2935c04100f146d62d691b4a4d3) (q (ReplayFast.packedGroup 6 0xd7c1bb83d4a82b0c44205541383a24a72a08c0e1014d503e038806f0dc217baa06c37b107d502e39a8076a8130ae4052540790a21bcaa02c7f90a35500e100825aa80319042ea53ff8e5e1bca9fec64107de37e29fdc6cb0de147ee0738169038a47ec03b53f9841243329fbc5cf277143e617290f8a7eb217442653f38f061eaa9f8c6310e094fbe0b581c503c938b689090a69c4f0ad415c8e24914324fc47383111141377e6ef8e27056e38b29f6c1ad27754fae8fd915ca7d3212c3db90a6a7cf00ac00d8454a7cb154c9d553e38e4e21229f0c7e3222641cc3a8800d028d4f7e2ce85c2a7b31adc358853ea53b0bac8bd45f18f6e0d9a2f6c5f10d6217b294cd0f502893b0e0b48ec2a5171b1c384528184024efa903c43109353c860e58f20a0171edc1b050078b2216d27fec2290b753f061df93d89f7f005c00392989f1b18bc2e04f4d889a1f6439b4f47866610927a1c7350fba118a79dd29d014d3ca63198704926f457439a8259105d23ee49b84d911f63c3e038806b09293be61a192069ca310a49454e4580e201ac72885d31c8939368b1831a926f4f8449b4e4781ae01c4036857927be15da707c3e9075924de79483cf00de39347e0806d1e8e24dc7078f2901aa032c72381fd1f1a05a41df886f06f610048054e4d926e3ca40368e4d1e863efc1e98e0f00da032c0fe8ef901ce05d403680711e7601bc78786e901ae032c8af8f4d0e7a174441184f50cea18027dfc3cf1e51393679483cf126e148c707816d1e52391c1df807100de3efc06a886f06f610048034e4787a63ca2707c07100da01ac7268e0f0a46391a49bc06d00e214ec49b4ff38bde4a042f84f29a7c201b4038853b00de3ff47f98f291f6e148c37d86db127a174480153e181ae01c403685790aee1b749efc5010a7d4f7671d816b1c0d4f6e131875f02994f66037806d0dbe0d541d453d787de42b49eac40727a71f5443453d1835a06ea9e7c7b706c54bee319824d25f60db29e6c06f00da0d341d453cb8c6617229e4c07100de4f1e2ce85eea78b1cec3f193c388c6002403b53c18c3618742f45293838e4a4a9dfc2df21991c7e38f8752a77b1adc35d8222a7770d541f053b984024ede1768752a76b136c774cee90fe54ece02780f3011d4ec626a847ea75f19942d285e8a75b033c0668672a75710d425253a985c6038c3a84e17856a4ea40d380050026385a9d4c77321e2454c3a38297000e02928b7c1d505de45ba70bc2dd1c2d4e9e0e5810f02994e9628193a388861af29d0c17f02b14e7e2a985408d370b9413146978d2e1c0434d539d823a14bc0af539b83a20532766c5851d9a40da9ccc4d10c2e110c2535397876e10829cac15907594e4e0368159005a036a4d3c9a70bee26929c8c5930b2a30ca9c7c6c90dd94e3637286bca7171c6438251df8926477c24b53898dbe0efc37c53878d460d929c2c5930b694e0e372853ca7030ecc85a50b98bf64e0440a85b70d3e1a8c37790b906c94e063dd885106ca1a84377537f8c12433c384537d8d8e1bb2924c1bd249206ea9bdc59d0b814c062e185c100c24c029bcc6e50a714c162c993050c114dde31c85950c114dd6227845100714dce1e3808d0331466e00f919aa6e30fbc20452298142027c9144813902620ea9b7c6db1eb14db62c985b725fb4bf440b536b8136027c319824d05ad4da611f82d0a6cf08fc1ba525ba4b601e29b2cfc91d3e0ad47ec5363814202742ac53618d661be29afc1f908494d76046819aa6b718bc3824fd1813602747e853598c4a189c3148670a6af18dc385535588ea124a9a9c54b025242f29a8c8550de14d3e2db934d902a1eea9a5c24305a147fe04d809f066647fa9a4c09b013a06fa94dc09b013a4a6a8d5c6e123554d1625e93418cb220243aa533f8b2616da94dc1f30379428e36c90a2a467026c016801d013a0f341e18139037d47fe31882d4a2f312e494d51378d9a0e04378821d10a944763618704a04b028404e90ca9fa307ac0de4fa5813602747b2c1ed03793d8e36e86f89eb71b747acc7130df13d5686d81449ea3087c11086bc9e971af411083e49e7f025c16e87549e7b174c2344f21821e43fa785d30f09593bb604c84bb105d3b3e17581d50ea13ade100822c9d5f015c161c0f7058643da6fcc6cf0e1537b626a84829bd7102464ec7d10fa61edc4069024992f014c0474c919bf207f48dd8ecf1dda3b1c1ea834f07d2075c20080d101aa036417f82f505f60f940d881b303520dcc0ab8225050a091411b823f048e00e42818eaf19221c5434a86290fc214f43628deb08a6325c64e89d29bd7114c6f5913717da2fcc4e586470a963adc7284deb939a2fd464ecdeb1d6e37b2648cc91193a324c7858beb1e3f17ec5fb4f0b909a21543ea840916d932763648bef193a1bbc425885510221f5498d8409175d327636486ef0e62212c42a864110221f5498d840917552fbe2fc85f717dd324664e8c909d5f1b842d385ea993b32747578bf10bea300a757ceaf0c823262757cfe11dde3abc7a78e531fa20ad40b2898c9ddb0f541a786c307d2075c2af856b0afe160420080d101aa0bd417d869b07ca06c40d4837302ae08941228237048e00e42818eed0a7e1b143708f0a90bb21744244f1ba03a3f0c2e990149e3317ec2dd8f17a07e1bba785cc231e2e) (ReplayFast.packedGroup 6 0x16a435e5577a1260f7aab8c6b70d6655c2aa7d54f2aeb0f941f082fb055d55ce1a190bcaae309bc2f9556f87d20f8aab6c6b907bd55ae81f86ecaad3049485355678b4608e42e155658c5e4deaab1c6e10d794d369a685b8a69f4d3c1b3556186aa0ffc1ef54358dc650d2aafc62f299551e63239479219e37e2aaec6bf06aa1b7c35e54aba9560aba395c72b0ddd556e20083deaab30d541f3555787de3be2aaac6970bda09f424a54dda9ba14e278bcf1727095546a3c90cf2aa1554ea8587e0aa9f1ad42f454ab8b4652aaa57d4af2a9e1ca4a6c55518c8e1b3c38452c98686210c964551384da544aaa7d4af1831553635486ab0bd1552e13f85eca95f52bc3189546aa93208c3f25547843e51b2a87c7012a1d206640c8848a56f075c95b51358b221b2489a50b787d242daaa2c339083d4d369a68366a297452c34e5543a7aa534a8a8d1510d39550635c908ea1671b74859553f8a024de2a9ec59d2a771b8ca845539845254dea789026a2770d0c89d86f0aa6b0cec06d55338de2212c40887b70b7214641b355318e1e4e22a97d09328b554b617e83dea32f0cec8cb552b8dc211d429c552995e2191c576552784da4632a7fc6c929fd52bea57946caa4b0ce48c95523860e1a5aa90c63729a5547e114951d86860d829d1c4412745546e9ef85ed04ea1a5aa7ac54518b551e62ca86470c1151d62748692a8e71e14116421fa8e651d4a3e9093014251e40d68ec7037a036424f82170aae06fc84c821f0d6604e49d0818d03d6546aa57d4f5295e1c5ca8c54afa8fa51d4a399093014251e40d68ec7037a036424f82170aae06fc84c821f0d6604e49d094aeaa370ea42005519835a1c143568556aa2f134406d551586aa0fe41f055138dc6516aa88c1ed027151ce019803528e5543e274858486cb4d341b2550d860e0b4aa85c4c50b09542613685eea9e70cbca7955078d962e4aa82c4c509a21a62a81c509035e155aa80c4c5094d53fe2fb86eea9fb13a4a6c54fb8dc217a2a7cc43b099a129aa7bc48f00aa1252a7ac1ad0aae51ac356850908820a8c9638705094e1c540678217015e06fc0de813103f9470e8e18868a9e7090c169549d886a5272a78c34322755166a2c853aa9df1b6c2f945f18be21bc2a76c6a30c1d53ae0d481bea9d317ec55d54e7876e0e8aa72c3ef1c05538e01a8023027153860eb8408a9bf1afc3888704a9bb1adc2f454db8a0600e28a4d1490de1536638a8584a9af054c29d54d5865e0b62a69c6d307de1c2aa68c26d0bd9533e22184aca99b040c0de53e38b2a1b249f154cb888610d42e054c98bf2531ea5f94a3a946218a9c7c5f9271d531635b86b10a71530e32085f9218953062fd8680a97f1b3c3208708a97b2a7c1f78a90a97718ec3238bf6a97318ec3238ca68be317c442554b780720d74a5ac5050d7952ce0789056a6071afc9815223a446066aa58c33105b14c4635f9310a95f10040c683a8a95b217437854ab8426171aa54c32b05b15106a208bfca94f18ec86253e9a7d2409aa52c82d10ca1c2aa51c80d109952863208df8a93f0c1c16c549d8486171aa4dc2430b91526642586eca92f0bf434b5495a5561832a49c08d0329524617e866ea76b03ac9da4e1785c2385a90ec0e1243947c612291f0a28307248a0525d839a497203ec0eb00f9474608891d0a20f038c8834795812e1e52a47c0eb09bd50b6268942ca8031b3ca0053c581d64f129d4c09327514cc607893309d9f019c767518781ce461aa46c4c90af1522e25a8568870b03ac1c2529583a64a5293fc4c124fd49a626a9268a88f1b2ca235439813650e2a11c62d284549b6080926ca913073c0d34f3d89823cf278fc5f71e3d521e07280a6a90b0bd487251938e2a464a922c0e52489216e077885a90b303b442c485780d2215aa17c4b1285d504602294109e8f1c5c7a354838bea4c6a70ac3011c2952061f790aca4ab03e492a547f869e0f7a96bc62b25ad3d8e3888f62a70304cc9c04f5b87a23d6a84bc619212d51f6a33947521ed51ee02c8252a8f31f842538441259d51de1438696a8eb00840119473855e036425354718ba61c7aa37c1ad0ab151b60d6946b8aae51a635d83e4a8cf033406782af006e129aa32c4d728c70bf406d5461860e108aa2fc229057d51762fc86eea8b70d541d25459a6f2437aa2bcfbf04bd515635c85eea8a7167c31585c2a8a303a438f4c91881e3242a27c34f07c151362148466a4470574911819ca8970acc882544989a20bf430d866c8e3f3efc38f469b84121a6aa23c54509f614a2a22c6d50d961b446625443a8822fec31c8c00a883190431d8bf4a87f1b8c2ce85e8a87b274c2fc89cca87717d42fd8bf897df2fc45f78bea909f00f442747c58a561f12a1cc06b01e641a2a1bc75f029550d635e91c1286716a401c543188664822a17c42b093550b630d8f0aa85707b495d856f02b1424e10c9092a85301342d9844ca84f133c2a98576a84b046489753f18e2a4fc29d2c023274a0d3409c466b842209ca334c66901b219aaa11c2a705a5508633e9056a83f0394259854720b2489aa0ec7f309b54f8e9f186eea76f174c9db541b8d5a1aa42a147338e661c22a0cc1c501da43fa8a9c29722a63cfaa0bc3d3128150260e98525028d3ade15c820105be45dca0484030e8a1e148948eb704b6)))) (q (q (ReplayFast.packedGroup 6 0x6b41f083e507d20a54b27564195e2320c0d6908f06da4224b2047ff8da2050ca4087ff0a4d594e14a88292c3d52b636394aca80f501c2db50c985c203c48645651876e551638b9544ac9f1bc485cc84b109220a481792a5217e12642af85589bd737ac85c85f0ac9b02341de828eac9706b498543c184520d0c1e055f7835a57dcaba55c78686571ab24c237048a00e2b23c6e304da169c23785eeac8b423c0d8836eac8706b484790712c830ec4985563f88e617bab0bd0930672585c145563d880258ee18182ff0bd958be0d6962eaa9f53e4aa7563982fe30baafbc1ad006e3b1c28085712bed58de1e692caac6b11d424755e78dca579ab19c7a10fa158c62819338ac5f423c867c3b120e11c2631d8709219e182ab16d08f06e558aeb0889f4ab9317ecae45629811a124ab12c7d70e81501e40a9406a2a70b748a9553381e219ec17190c6a5931b34964534daa66144c28a934cac030cec2768696a07f1bb481f933e93d3152c2a289e8ab4f46e41b1554387de18ecaa15577818e201c2b24f5b86aa55dca2d45978066569a0bfc17f18310f0636c85972a3905fe35f81ad07821b7476385011e9615c489f835506ba05fc7ad962482ff3b1c35f8501035a1b747a5835d06aa15c489f90252bf20334b128ec70ae214040d686dd29f2129c29f802323a643dc0bf81bc9eb307f4ad243c19eb20f02a5cd4b92c0232c2b13c34302520d8a7acc1ad2b7e1acc35d83e107ca585c7ac5625a29a1b74a7c853eac470d74aba51f380ba47ca9b7c3cf26dd5886a4090a92a39571e11495c6a94b5294b0fc5930c151e9e11482bf0f4e4cfa1e0c1ad2b7e1acc35d85092aea0f94b0f802121260f2c8e9821f0af24c2c06783c121ee0ea49d081bc9e973d2caba421f835a087c2ac55bf835a4b3cadf855aac3f06b4847960520e20ed4985481787821be23d3c7a7102d4db61a1822926d958760c1818703755816b029574ac3701c48eb5619a4c21212afac6350e09574e01080332ba556960dd81bd28cf015c09c509981624a5c0de43d1a1320f44562509998320d3c0d6908f06e604cc83883e52aea513cb0b946721324c2c0fe95f5019e15e2a33c55928fa519cad25033a0661bc2b0bc1ad081e49240679467227e51bab0ac3e9052a51fab09c34f2c230f1c98a560f878a4c52ae0c3c9257156be12385c4aabf140c35e55478c76562a47dc1b506e5094609b825106e50f461af955f11f630640d6954707a255d4ad780210066570409c43d1835a1aec35a835d0ab63d6426783d1094e008cae9c13923a557361e792caab830f4483255a3a3a6550602d81be91f7574c60c81ad2a8e157c47d95a326161aec35a855b01425504380909cab4706b4ae995472b820d5436f955d2aea573428480210e024264ad191d3031a1be2b06d3750b81582e31d94d28df70efc37d560984ee17ba985c3e526160f82b03c3110d01581601080332b45580e22885c4abdf0c3c18480c6aa835704aa095eeac0318e465455ff85e20f7aafec44727fd42660de9249013603340679099246251f489f55d3958a557eaaf8c2e8e1318ec3698708aabf30640d695d32a2a557c6158c2d16460d0c36695471862157c31d928b10c2218c3db880d06c6145437855f988024262afac5010dca564aae9d5f5185d557e0d6862f2bf2551cae986bb2abd57ee26784a6aba70f941f082fb2ba557d660c95470abe2ee40d695f91856296c6188b7b185a18ec188928b27ae21a4afa8b22abf357043178f8d2b9a114422786bb06b60d7410b95f7894e156aafac7d506aa4b4c2035547835a551c2ac55f38a02561aaf8c63b0622562aaf7d30125be156aaf6c59d2bbd5506ae6954106b60d749ba55d78dc2575aaf5c475092957a613385eeabcf0ef4860472384061c8c3cc8296abcb09e424955e38e021722acfc2132b3d57862ce85c4a5b70ee496d55df88ea53eaaeec6e32bad576e31793deabb318bc2e455d788ea17ba8e9c1bb23a606faaeac63b0cfd574ea5582af2ba3008401b8454ab9f015414655cdab82423c2e153378d82167499b55cb84921722ae4c3110e5538ce71986eeab8f1e941b055c58b2a191c30553ffa7fe146aae1c3430d9a0dfaae0c6b90b4655d2ad1c1392b4556fe2678578ab7b027401295aaab771dc41ef4bc797ce15145e355b9813a00bcaba4b5b8d8e1b343648b5aab6f05641d155b5899e5662ad9c5950c72182a54ac6cd0d962a52ad8c5ef0bd209ac33755afaaea06ec0df802103de43daad6d0f7038156ae1f083e3013e1dc2ad4c09d013e0f8a86ac0c903fa4352ad3c1a92ae91dc61ad877096171b343658b0aab4b07f40de55a3837606fc07a81fcab430c44203559f85e20abaacec2490b89566e1ef90970d79566621a84a6ab2f1b1c85e55958c764a2aaafc55b099e557c25355938d820d6c2d186bca653165432393291bf156460f78422ab1f1b8c136859d0bd556363179302aa4f1b8ca9353d5a7aa1c2aaa0c5c12a821722ac5ce131099562632085f90cfd561e2f785eb09aa11f2ab7d4d307de4f528f5c2952add42e609291ea9e3308a478c8519217154be99183f92a5d561611485fb20171b1c4268ffda082212c351900a9e3308a42fd8f191ffa4bf635092fcab071e844255581a29a150aabfc855204d55f631b8694aaf709f42f655798dc6) (q (ReplayFast.packedGroup 6 0xfbc39853978a263c5a9cac54b12fd273e2a589cea69300b49a449838a8a152c4c1537f8a8a29225e5c54517954d3637085eaa2cb4cbc0ca511da55e51fa534ca690a8e263285cd14d0a7d427e36386cb18ed2d7e36386cd16bd426699781ba95f717dc2fd8afaa0571904802500b835a156a639c1b126152c1607c926e960318d4a6f4aab8e224e22488c2ff051116e60f6858c8b2f139c2778ec08783164c30442218522325c145421f843e24442cb821f12222c0455583c10b720882555d09f02fd244610f8c73078205fc10f871904422aac4888b050b7133265ad86ec878305fc10f81f304420f041a783552016427c6648ac32a722c82805c17f043e1c641e089118d5e57d21e0c17f043e07cc1108b01160a0f042cb891119934b8c5254911960a24443638cc92c0a2a5a664d5391585244657495391689165e0bf871903e60fe48b243c1843e2c04582817f0e3207cc1108911160a31cc0bf871903e6165ca9c8ae507822ba2639c17f17631c640f98b9b87f24e5a582c1ad20552c060bf821f03e62aac571c3c325952aae10f8a4582fe290e38c86352239244653a83c114ed165e5a18b45078317eca53951107d2518210fc21f06aa0d3c110937f15860f041148a58878354dc590421f843e165c48883c1183d2446b218c1e8b2f087c110859707822964110821f0b2e0f0461286c72c0a2b0a2cbc5972b72290cb218a45184a244436386f1109621241d88829205e0db49949649176e591c60e4a4594b2164c6128913121e2c84a94961113b1290eb218b78878305fc38a83c08b7316e4571421f8442554410f8a4314ea32545728229269a1b1c64d4a43843e0884aa88b9b148a17ec52186f3109629dc414863b294e2a3e993961e9487164c2fd8a430bf60c44a888ae8951308a48054a4595c63c645394a438452501a10fd551044205fc0d68ec707c20f9484c83e9052a028c10f8a432162212c85c87a11602517c5444a43960a2a3c6648c7704521e9e365934c843f05fc1109551035a3b1c1f083e907ca0a5484c80a30bf6290c3d38a4526fa212481790bf0abe087a522ca8b272a31cc365872a8f4f17ec0d683e107d2529c53381ad07ca0a543d38ad0948717ec5228aab1762290ca2f958326f92ab637185ea948b17eca538aad0f4e2912aa8c2212c8630945cd8c2114b2307c2fd950f8c760c44a87554fac920db2a94c6c70de221543ea88490ffa1efc817884b29ca0fbca4094d3218a076c0ec864f0c9a57bc3aa880721a2159427d81431086511c1be8349276d43161f7840697372e745cc8b9b0c7617ec862937d07d2212cb2983deaa2318eca87ce1326f94e566648311176108860bf8221272a543ca888c23213f07cc38a81ad213e4922a88d37f1845543e11093950d5e18d43828c2302fe1c641aa86bb035a4b3c2ad856d0b02028425381bd2bf2008ca19c0cd21ed4e5635a933b02fd4dfe1aa834f06ba1aec0bf81ad259e156c2b680a12bf2129c0668023249254448e95349803a04e49a4422184424dfc0bf8c231d8f15ac763537fa67a05fa995ca8d04522c0a84cc59702fe55d40de81bf0042544259dc6d30fff0fbc59d422184421ffc81581ad184540ae0bf871903e655d40de8021181302c42c647ff984606b4985817f0ffe1c54b1783c182fe06b4aba802107c20f9417d80292b720f023ffcc47035a0f9414a83e107d2313c3ff94a50da230523ffc63b18950f06ae9821f03da42642c6422182fe537c31a822103e65732110c3c104420f2e0d68c1e878308840d683cb1812164c0bf8711271213ec5618a5907822c821e5c221035a05fca6f863520564cac60483cb29be13ec4ec8b2116f21ffc2af950f176d4cae11091eb835a3092815c17f0e224caa110c17f211e55d41f2930b0442557481595d3076a0db259dc63b06224f5253cc0cf0af50f46953858c82ff05fc1e88c2694db04ec1c14365888e124a0bfcc2b18324e54536817f068229e4289851506c929e60bf86bb035a156c24c86b5259e157cb1c859306aa1ae45188a7f0d9a4dfcaa8863714f253e42f44a6dac7205fc1aa939523d629b41149537167547ae9ca963902fe0d5435d81ad259e156c2af849923d608a4a9b8b22a3d728c453f86cd23d54e560bf834f15ba58e40bf834f06aa2a643668af10b260d6c35c86bb035a4b3c2ad855f09324dfc31b954f2a5116e65a0953914e50d9611483650b7147ae378884b109220a481792a523d642fa97ed2fd0b6d37ae37086bd169b169ca194b4b8b2e0f7c849939482ff30ac60c8b4b1bd658e42cb817f035a57dca8a89e9178e057c0f583cd26b92d2e5a596392c5630c4363964c969737acafb95bf09f258e40d6951507ca0a541f083e9211e164cb1592c9169a42e49be85fb2c2e2d2aaf4c5a92bd137ae6f58c18ac9b29b4b02c229269937ae0bf96392c560d7c0d695f7211e0f841f296052c960fa414a90931bd659345e3564f811a0a3a6f5cdeb0d8e593a6f5ca7f174a318411486cb1bd558aeb158c2aacab0fa4b20c1ad07c158aeb1596392c82151456995f715b958aeb1c96412c56583c4f495f72cad58aeb2096392c560db498a908f035a595ab15d6410d8658e4b2a816102660dcc84781ad2c5559564f496552caf152c4fa5655835a1404b2583e12aea0f941c88f50ac835904b1c8c190d8e) (ReplayFast.packedGroup 6 0x57aaae0c3b514561b0c44d889f048e16742e28447148e1144227903306da0dcc1e381251302152c813884b0ff2146c27c84fb0d7a1b8452b46f782a214fa1dad72314ca0ed436f924f216a017437b8a63069a226c44f95c114ba17d45238a5f2c8e09b4b2491d107515c8e1a683b12e4e5c8c52f572787620d3444d889f0dc609b41d492b9148e591c838824523a2592237bc3b50ded5c962d384790bdd5c8e44d889f0bee17e452e8a4714c6091ca29862f06e2170c2e4956726ea044c2218a58ae4313a424b44438d6e155c2ad84432bf55c7e26784a4930b152c4c24a69930629a299cc6c32671204e33f88130b695c76320948310265302b8dc26d2e331b8cb8bc5a50bd55416a82865d0c3d432625a81d52191219640d8864ae2b128c2aa57138a0a14fab88d6c30845446ea50911b29055c3e2f28492ae1b0ee40f5841c875f0ebc85a570b875e493ab6ec593102a20b4b6e85b6ae1318ecb3e8423060e562ab83c3330e2e108ab82c0611d853b8e3698ee2a8a30b7ca285703a52e131c29c570185560a7c0bf5101813a040c880519581e246528b6c06322d95bfe25f9226adfb12cc2919226a33b03fc035919cadf7027c17c80daadf312e42188462a41b121c90656f78392461ab7ac4170e0947de0e991f6ade7186ca4856f18b3e1882b6cc3e92db15bbe39d8076addb01c403785ecadd7169495956e9a0e6051ab73c1ad0d760f82b71d6e307593fc67f885d11f69096612c85d691cf239c1f788caadcb13041009110adc70fa4a564f3780e201bc0368f371e12174c79756df8dca5b7ab70d3d9281d382e70586eeadbf0ec49e64e2182ca058c71056ddac3e089414a82d2adb718c438b83330d295b66038806f00da1b8c98086b907595b5e95982a72ad94ace31692b2a78b12cc9e2533185c64cc2b44c6292d115b56319949a847718cc11d53a182224e8240bc6df0e22205a75bc0df1d6d24de0338936a85701b4a15534581324d1287dc06521f54fae07393eaa7c301949f051118ba644449db56d38f1e1cec03b80070ea537ce0b493c520e6210400a80051be53c8604a8f20ada3196c25356cf80a642ba198d2e702fd0c86198832101b55b36028808ead9709ac2f556c98b82559c9ba56c781fe023427956c580be1152b61c1032265567614f83e2a57b4af437753c985ee43928a8d1510d252f2e5e5856b17c54df6046815303313b861ac83570dc64f242ce964726ea567480e4e3b9dc238ec0b28f2690bb21749be54b1815a52c2b60c64720015afe04e80a10ab55af60aa93d8ad77055429f966f0a795ae619d828aad6f05541d456b5a03a597ab59c3910d795ac604e80a1227e4d8ab57c14f07515ab623d866129f55aae19386630d2d56f635986b502454b7e04e809f01a248c4ade52598c5e1b0496f8243065e17242e182d90d721ac492c56a98b3a5a9e371826d2b0d5a960f992ca9c2f038c70b56a38b92170c2d08454ad4315145e8569f8bc61af2b4ec1f303815a6e2af8588ad33102c5ce569782a614fa980c6e30bdd4b7e360862f25ce05fc2cf930125be402c60c423b8b4608ec2e15695838206f40899168ad27017c09c5025a04a46e401c56918b465a12b47c039035256aaaafc35521815116372955e98e351146385687838206f40979686a6730d3499c568d872e1af2b45c54516c94c3e2b5930ead13196c31054b58dc252d2b43c09d00715a1631785c29d8702847615683835204bc0df5681a19652342ac55f38d6657ca9c6c501271959fe17882f70c4159f61f48730acf701842e054878092521ab3cc34f06dd3b4608c914c9d8710d401c4e0d8abe4fd26face0d1da23b0c6fa5677828e00344174ef78216051a706ce1f1c1a05bc77b4e1f82c6059470f567588821292b39c15907511ee63dc8360ace30c0c339566f89a611fab36c6d325c159ae1a6938ca2e345c41d151b98a1206ac8dc95fb0ab546e62aa8557094e06ac10b4ee3aa3a46e497044f18d3a13c434a4e419c823b8ab34c6e3203a1af2b33c2f30bd549ce9398192accb0ea4b31c11d0d79598680e83a4acbf1b94a5a565d8b861ae42d085a306e6596e0978038a0670d441a98038a03b0d5c819501b829e0652806d01d201a1c1c80d44f1899613c2819c359007127262a589c893831b1c81947338d8e1cca4d9c9b313815966372850506b21af2860c6e52181595e0a983a2aca704cc1ba564da6f21b94b22c6bb074939067208f309fcf3f9c7eb84051f0539060b28e40ac871b9c35e56398f86218ab17c115022e1af2b15c0cf03f9585e1ac83a483d307a406d55f7823614faa4ec0ad037931c63648c709c8f167c31682a70c42391ca4e81ad07c60c0c91854a3a9464a2a723c59f0c5a0a9c310862509a2028436095f52bee1ad4afc8e47293b0a9c2cf862d0c4a1884268949d094951ae1fd80da9c8f57d40d6946b07c6391c83455f98c5a4e2aafbc0a107ca0f7c0d683fb01b600ac25255f5815a0cc416a55d3ac8a0db2ae6c1ed25c526ce2a2854b1365279e2a2854b13cd56e64d7854716c9560e5e8854713a95576967946f0a0e129aaa8c01b005601ac038845b09252a3e547930caa5307b49aec153077a4d729a7c229269d31d6269849493df15142a589ee979f274c2a38bce9723286c2a38c7493832e442a389c0a8c31b1c9cb54078bf6))) (q (ReplayFast.packedGroup 6 0x5d261709176805300dc0178029004256ea8b1d16322b95d1e31d860aae8b135c78e56898b4a5a22ba1c09f05fa5b0a50fd11b143d31be637854714255d061758260ac8b1accb22573f85be5cf62e88b4aa28f17441759146ae771b84af4972500715ce626094709e9b010c2158f4d2e6f037c03c5735838e03bc3ab4483898e120ab99c3b704da0a2a9b8d3d326e15cc62c281030b11484633792110ce1566e13e959aae5f08249eec4c12221382e70586849e3b0c0c33747af83c61df43d74e35a7ba05d40b48f269c0b38140ba81691e393816702816b1c695cb60878146a7cb133c9f2572b807a47eab93c2b505ba0c5a8b1d163062d5bc62439430ac7310c425c8464ac6f00f403b55f7898a5662af2c7b110b1566e1ce83930839542e04b80951d011e7610182b30f3906867328e551cae39740d08e5ea31707148c58144a88f058c731542fa092163237dc6df0df54bf631694dea5c31c442c651db81de077a8b2c11902b144ee07d81fca183133421d84849ffb173c9dc8793104a17f25a5d2a308ca298e00880172199297631792ea94af18acb78438380ca019c1c14a3b8cfe50bc1e04a23a7660a224c0c63105a5227e1e695449133060c0adc11102b51cbe09493ce8db315b4a8585548a87155c2ad84cf086a51acad544ff82a6066a27ec4fd0d3e4bf227ecffd0ddd102e36491da876b226c44f86d914ca102c53185fb0bf229745238a5f0d82167427e85c5044a08e412483b5145609b437196471dc200e4b3283bd11310ed636c8a650816298c2fd8a5d0bf2297c27e859d0b8a089489d83b52a6e288a27ec6d914ca102c53185fb14ba291c89d854314ae1b2c1da8a23088e114427e8a2b0e5e26040468a5b03da0d0c85e812522ca474a27ec54314ae1b64532840b14c6291c2fd8a5d09f6111c2fc8a5f0b3a1b0489d83b51446227c13686e31dc217bc22f86bd27f6212c42487f90ffa146ca238129027640f44c0440b948e1b64532854314ae43044c084ff147640b442a87d514b613f4183840b03ae4b8a27eca5b09d2430444c82250db229941da8a23130244ec2a1889b113e464c34b86290c5e18dc5308a5d0b2617dc115822714be13f45158a6704da1b8cb23828d138202141f4901d169539360748e4d00f1226636c8a650a86295c4c083b5144644ec36585b1825217c227fd2e11136227c19c871709fe2974360862f1f1a4bac34e86b70d721ac427284ed28d6566a27fc3390db2299486089811136227c2fb8a5f09fe28ac1db826d0dc6591c148828b00a640741fc83a489ff1b6453285f7076a288caf2822b044e16c427ec54314ae050c1da8a2306861b64532913b0d96227444c902d226e21243df838305d61d4c3c592c909fa13fc39055e5876a288c89d86d92a6e2992a9ac3010cd54b8636c8a65088e44ec2a18a57076a288c39789812183150c44d889f2182296a397c4fb0252146c39793faa3af07acb1b513b8a86295c36c854514c94306046871509d24b8cb908585092a07dc26980db2d5647a22a1c6d914ca226c44f85430dc2297c2fb85f914ba291c531862f2182152c52d89810e2a13a48c9808d22961a4c19d91d70929430636c8a650a861b8452f85f714ba1ac42fc8a630c5e170c11286e514561b141da913b1445150e2a18a469fe35c9480e90c08a871b64532854314c617e452f84750bf629742ce85ef1fe257942e24ff18db229942a18a630bf2297c23a85fb14ba1674af486c11136227c9ba86f78a0a57dc35e45438db2299444d889f0a86297c2fb8a5d0dee11c452d862f0e2a13a48c9914b2a6929b625884dc8def1b64532854314be17dc52e862f2ace226c44f86f713021b64532854b0db229942fb8a5d0c5e29b452d46f7811a124c9ba85050ded29b62749193092a09f41438ff08a87226c44f84750a86198433180db0ae313b404584948a8711d42a186b70bda09ac29c96011136227c06d857114b1150e23a92e114ba1b6453283b5144617a42f786370cb609541368a6714c228ac363859306865c9c39986f12592157c42484f90a861efc53655a7a51658e41c154fd80c2094a970c6d914ca0ed4511859d2bb617bc112826d14565c9ca9b46d98db2295c99e8a5a8db353f41da8a2307a60efc4c08a2b02521b64533834307a60f3c4c08a3b0286569c97055c18cc217aaa7ed0610e22296a1dac3b514ca0f24a7e8a5d2b821c3c53185f520c6297aae0c3b514ca0f2483054fd8792091c1b686b50d721be478ac7010b850ed644d889f076a297c2fb85f914ba291c53182470c5e514c829956708a2113c9ba91b914b10ed61da8a2b2b8229742fd8a63148e53f4b958f1514753cb613580da9e2b08dc122972d1e2a26040468a5b09d25c8424a8f258866116a78ac89b113e296c27487152d561a5c3498275050218a42f68a61055e11d423794f914ae00e40a191d11e4a3cb43038f14ae5b18dc53383ef2e4e2702b95c89b113e0ce457183c32a8a5cac32d95d3869e574ab95d6010d2e139406d82ff0bda122c14854fda9fa28ecb94c34f211153f651597290dc2295ca7e8863101a1514813572994565ca4b939027109240bc3fe972b0bd2117c23a8a57288e050c83883c713015cae31b94d314cd5ca62d29727043e2972a7eca672902296c2af94fcae4f15142a58a5b14ae26042749723811a) (q (ReplayFast.packedGroup 6 0x30c16f8e6d24fe39a403884cd087615049ce8e6520be37fc72f90f90f261f3432a8605094d4e760ea81cd1ce2154c72b525b90121fd282fce6d24fe39a421d84cd00e20c1c96f825519e2417c72b81c30396073c72c8e551ce214cc2a790c124b605640ae801f2cd21694221525b81f6061c148505f8aa639c40e981c91caa396406692df03d2509473146139cb2041c0e390691cc90686001800f24b504362e584d300e2179472e82df25be184c94b80db1cda03ec6ed87c51cd6068408647c5813212c43a641a181f6376c2f28e5d0b9633c43e28e6520be39540d0837b1cce5d0486c9290a0bf11bc23a92df0bb6172c038939d06ee5d04875873522be01e40b0803b02b20474b3447c588ea03ec2698cf114f215e424b854f03ee0684933839b02b90436269807125be184c06d80fb1bb6179472e82df19e241b4299852b1caa45ec77e926721ba39940868e628c2739cc2f28e5d05be172c18182fd0cce198c7328e5f012e082487c90cd22521eb4309905f1cda19f4258831b1cd6398c159906d1cb614cc142917b1bb5184e26984750af215fc73684b129f239aa0d0c4330bca176c2f08cf12bf64e7c302861b0c26068418196f508020d5435e854f0f894e760af939d0236499a8bdce551dfa45eac08c4051cc949fe2e684b324fe11948899810a4ff12cc93f98118fe6465293fc017001219ec17180f130220c6c15885cd09661ce489480790ea6376c72e82791cb60acc72f90930c0a49fc3f487ef2329604633d80f1301f12cc91e87b2b017398417180f12e723974c05980d84ee398ac05ce61096603c472d804100f21cfc3fb9194b0075f94b3853c389824e6473a4c91a78639640ab81870232057472b81cd1cca103c9a38c90a787070c0e481c71cae39c47328ed1265e05840c4851d0a66376c734928922261ce49e1528987b6397c3cc87ad2512397413b827b1cb65cbec018e60a5134cbc29983db1cbe39a476881891bb614740b0852d0a6a02740368cf1251239d483491bb080610341ec8e610d7a0c7433a9282a5135cbc79e8009251160260c48e62b00f4b7c33b86791cda398417a8844b00b174c21484c108d5600e101980185660a5abffd1050f5f10140e387aeaffb0b2c5825155a74e45546fd57fb815a07025f3c9c917cd5fe60428496afef18c419797bea24b14ac298821a9de73e0c70e816d1de53c068138b569d6305b40b981751d6139f607391249cef39dc15b82b31cf939de73b82b51e0129f666d840519bd26164c28a7cafeb14dc35e57f3a03a0e9a774c0eb1dd229b2bf8c16902955fbe25984deafdb37646e085d31ae95fae030845aafd3016cbc9c6c12f2546b6360802123595f9e176874cad0f5a1c16b4dc39b7a145468a4d6f9ade173c2e88dc29adf35dc2e68d6e8caf0ba432b57178cb65c5a54cd0ff27c200542314a31953228c41148b46afcb1ae430c83e4a9df1694a7757e38aee5ac406d56cd81fe5b3293cc19d24f20652bf0c26d05214b7e04d809d25be06f2beec6bb0ab5009696f809b013a00940dc51ffa3fe027c423817f0d725a249ac522f8136027c9175687803a00bcbee52df922a00c400e96b103e64b7a9b8d37129010096012809b006200b400e802f2d0e04e2befc09b013e4722beec32f04a55ac606996b0afb70cbc34a57d98c5a48a2bebc6b50d7217a2bead22b0c454d2e018801d25bd3f7604d809f26953ea67d485d11fb9515635a9454afa70acc73057d19cb616cc73357cf81a2027c04e9559264648c29acc0d301a2028404f9358a8d351a42ad57cd8fce5cd2be5c26d0bde1ae41d257c984020bac86652f7813e027497b485790ae463e8c79488af8f08fcb2957c58c624c0aab5d56b27095f0e2cf8035054e0d74959921307ca13440d784a4af83027c0509212af7f08fc16957bd8dfe1632bddc3030c415ee607d8c96af6f15ac2c255098d561aa423a9508af6b1bfc381869caf6717dc50857b1a1b6052257ac6c10d862bce57d8af30bf22bd2bd7c6c10d862adc2fb8ab8af5b11c429f57ab881e46eabd4c0eb01d23652bd3d17f0bd5082e100820b06c15e96100825eaf47133c26b861ea2431b34890951caf431a8c1b0579f835a5452bcec0f9098a13cabcdc0f1062d5df6bbe81f12efd5e6618196c2af2f07cc2c45795854e4c8abbfc6ff2efe036abc9c43508b55e4617682df1b395e3e100978d85be1d4abc5d0592df15e2625893b49b6b121c6da4f3b81ca3cecb7c578783a23bdabc2c10105b15e0e0759158a57b1b3495e57818a9627442fd89caaeff15bc766577daede1bfc81b858caeeb1b042a5977920d65dd4503977b8bf2282abbcc54b13fe17dc4fe49ff8a9627fabbac5fb0bee5dd2bbbc54b14015dd62a58a10a6fb0ef49be57738d521ab4238853909921252bb8c6af108d5dbe35486ad00da01c429f576d864e09a4148506b8dfe1c0c835576ba7921a4a835c4e9232641ac97157698a9627aabb3c6632d855d9637f84eb03ee1632bb1c6e307595d8631685a50c4138ce2ca86390bf238ca954c3cf2551543614a950caebf0c1cb6e44418882153c256575d90a21bbabadc22909f95d6615183e4aeaf090cbaac6330b855ad6b5a8038a793135c9e4575385160a3404683d4aea3135c267928cae9f1404b3a574d8d821c14319926eae97018c07482dd018d) (ReplayFast.packedGroup 6 0x44a40098262a7b7003400793daa0bb025c10493be97ff0b6c17982f51cba3994104837b04c61d7c9d34bcb8cf652ca27bce7501b2033425b84c1098612f47368e691ce239ac23c84751cde2f2c2d296891c9615ac27b4bcb88ea422c2b5905d236e2fa43268bcb17fd5fc6c4281e4ab3307140e393ef9caa0e74732485f8bca39a473980dd019e0334064885f1bb603fcc348e6d1cc219f416e82b3301e0c6a42fc203044a17947348e730b960374067804100f245e439a87371cd644b442f87831cc20acc14c82310c0a5664be8485f820a39b442f84b3096e39a42f28e7490bf040472c81051cda037487a87dd0082172c04b8cf127de39a41c28837308a147400a873b0efa217c06082e705d2399473a85dd0bc65fc472a8169028a0ddc8dd840303c95fc61ce815f2cc7046cb31485f80c6217c4178e550386071c72b8e65073a4cba9f7c1051cda0104c2285cb0e6a1cfc87587f727de39742f28e751ce619dca4753ef84060b943a950d9a1b201e26f9c0fd1bb601040808e59020a39b406e80cd038a05a4c458e5d1be612c4259988d1cd639a413990c106ee147403b90db2fe137ce06e80fd1bb6041473681011cb2622c72e8169038a010404b80cf019a33c46f98e6927de09cc1bb807710be1cd417390f51cca052c1cc839f0a3a58626f9c1011cb203f46ed8169038a025c03181051cda03746f9852522ba39c439a873f0e7220bc3fb986505d2399473a92190cea137a9f7c0dd01fa376c0808e59006e05a40e28063019e121428e8e6f22ba1cd439d873921ea1df4c32814b27de39941bb8403268d623667884b1096612d47358e691ce24494860588b812e05a40e282e524a2217c94e8377096e398c73298899cea621e20691bab10b05840b49835a29a3952c00c2dd30011e5e0e981cf0392395472b8e590f2e60d46ed58838fba60bc81d90211cd2172c234588181d21cd43f7915f02ea396476584b5307961fe2998e70a0af12d482b587d81ba39b476580ff1cb261ee6ed98799cde05d48af525ba06e496cc3bc4b71cd9496e17190371cda19ec26f925b0ca961d630d9202b0e3398c13b8e5aa223147417680ff222239a4263972f30e261ce2e78e72ae5f01ac3c5878f223241cc0a5814706f609747318e65013a0a146ff8e5b01b6397c17a972eb0e34ee4c37d8131cb5601600a8017028e1d7c3a951118a3a444417685d3098261b4c02846b1cce109c02a8454b0db1f8c3f2907321a2051cb74c0130ea54446245848d1cd2399c21484c1300a44443f180132dd159de3f987ef0eba59dac35d85528ad61a603580fd01b5619e0e382e1105d619604b82e70ea1617e04198652cc3061c731410d8172030c25984b1096a12dc7348e6b1ce239d405090c1279204347305279a1b209828c2c2df05ca39848c28e5e8107054c6788185010639b493c8e6507360e84b308e690982533c1818e74acc3498482240838312054c03684b3096212dc7348e6b1cea028421d90c120da617c37185e501065982c32c19d072639746ed815302c20ddc05c84af19e206741cb838b071e399493c8e6d096639a48af96190e6a172cc33527982a6053cc3280ff24f161960a9806d02c20ddc05c84af19e260246ed819d07260e5c1c58e5d30ca39a4b0c92610b9648242438e6722b21cd4c33d0eb2e81619605c80c5095e12e42608e6b1cea028406d82fd1cbe082412d9863a1b2457ac30c43b2089617e25780a1096612d425b8e691ce239d421d847d011241a2c2ece63072639729a1d1c12685616e0378cf122ba01dc72d803b0422010c01c91c11ccd616673183931ca9615e23298558ba239cac1ace6101e2010403c87350fba602c73a84d709a239c473598352df1614e07d8ecb1bb661460209844b09f01048bc584d896e39d2a67c4bf299e39c2c25c4191cc561262918e6eb08f60d4738584581d601e2c21c1911cc54e4e96f80fb00d661140088017086239acc23984309a24e4c2e88e5d0602036a9c9c0fb00d612cc234851d0a46147c72a8e71030a45949c993c920d2395c1808e611cca073472e80f1277d6116c2298479cea49fcc20584581f612ccc21846508c6174428e85230a3e397472a8e710602061426b9392b087444c3f984b3307a6106730983f850e398ac1ec0f10cfa137ac1dd27f1ce560e6159831ab06f0e4c73155498b9a5f4499995490bf960d628f8e6eb06758647345831854e52bc2678440b05f0e3473153f9812e4fe2c16c26121fa43ac001940ab057174c260911322521194c14c017276d609e07882ed2e716096afb8e66b04701ac07f9821a5be41a2a67c4b9096639ac73680a1233944ae2a9908aa17f0fa433c85cf25be0b7c90a8653095e130425b84c3097a39a47368e711cd601c485f80070412397c17d9297233a39646ed982100f2098439e83770f6244ac20050bf887639c433c85cf0c6e0b7c12a87530f26209430090bf1bb6122c822904b269a39bc2d28bcb299d42fe3c988250c0242fc43487d522521eb418e840930431e4c87588250e6a18048af81752959607e33c85cf302e607604b80953037397cc0cc3db1cad605e16f8067219a1d5486381ff041220241588e5f0caa0f6c30283d72ae95f9e2e781a12fcd605626680710cf2173c16f8dff1cbe43e43c987cd0caa1814a7c5813850a398a82fc6790b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc4a4485dd0242395a3bac33b0cd912b601682db004e0b9401a801f19e21dc425686730bbb1774b4f44ad806a0b9416d8109023a142409085051caa12b472b8e6b0ce6172c2f28e6910ae15ec73842e585b6009c01680331cba0bb416f82e51cea398472f98570eea0abc191866e8eeb39741728e5f05d639941ed8035005a009c00f877130ae0bb473a803319e218643ba8e7130ea1414a5b8535024561d6c3a85090af51dd672e82e51cbe0bb473a861b1cd618141758e6507b6395c16f8e61005a0b6cc2b98691bb6009ca428e59018a0424a44876f0eea1ce43f6849d00124f8473758579cba0bb473a84d11cd61354734843109ae39c41728e5f05d63994062810907b6395ca44876f2226615a8c2c2ed1cea132c8c24f0b89a2185c78558b581820754648838f1cc955e60e49056a91f173c17687530f261fdca47557186ae55c4abc5867896e130425e8e6d1cd239ac0508844b08f05a40e2800500e960fe0e8806531421cd4006882f05d60b84c4a8e5cb047172c2f288371cd15fbe02096fd84ea396ab46c4b705de1d429ccc7e71cce6284678981b1cd201a425997ef08525bf491386750cf6119472a851d0a3e39d42e58e712732512490c8e5f1cca025c0e3840530ce1ddc0f2816102b205747318359023a5a32c0dc6131ce2604625a9809b07a39ca309ce73307a12dc3098e74afa3628473584b109b5184e0eb84d900e20c1c96f98090c265f42c04ce7325be01c4c048e65011641a2c04c67d314221643d987f709c15f460eb84d9060e376c083817520d2604403e572f89aa0bdc96f98689e4339741008e69276e1e4c3f38f3d308e05847908e6d314239747348201276e1e4c3fb97ef0cee39ca9fbc2f722654f86073817500ed444631b845f0bd93cb63c990eb0fce1cd4232800900f53c8607f84c9006239a43c68e5900d639cc96f80db307e39840768f2130460c0417e8e651cba397c0e384050ba243e43c7877d03c93c867398e691cea1734730806b01fe4b7c06d82db1e425bec13c826b1cbe0b4472d82b3149d3c867398e691cea1734260878d1cb239840768e5d0bda604c5a589cd051607140c48e54832f4f8423140319ce63c8421d8e6b0866399c21380311cda12c473698a10f1a2ee426d87f30fb650a472d82831cc219f45e087150b1900c6790802301fe023c01898091ca900c679084331cde01ac269803101fe036c16d8023011e10fc3c68e590276065c1428287079a0f4cbe885c51cc22dac5f884051cca1514c118e750f1a39640e2827f050a397472d972f27ed3c86269878d1cb201acb37847d0a3a14cc72a8f211cba179473a8e7325be444426f8e6d01fe3cb226fc4b709bd444616d82e33035137e0e28065314219dcb3b84de9e4362d48888e6d09a61e3472c92df1e420b6c16f981bb0d23982790d66f0b96134c23e851d0a6639540e298b31cca62849fc8f21303562d68888e6d0f1a3964269847d0a6639540e2852b0a3a59bc2e5806b19e212dc2588e751cd6499c05098b31cca41a403f8770b1670deca1b9740a2231e3472c84d308fa14cc72a81c50a3a59bc2e5806b01fe444473a98231cca4b7c1bd80db02960bf43b08e5f21a21a6a888c78d1cb239540e29110b1631e3472c98af82d639bac56c7f709b5628607580ef314162ae86d915eb1530bb4bf358a78b4a186c2f558a59dfa376ac51c0ed01d2628672c878d1bb548561719214b13f60bc732589d896a45b2c4dc7630fce11a2c4cc52508d1625e9c98ddab12b605473051639bb6399420282e101ce603472d804122c60ac41598e5f043240ec81082af1cd2172c30d91791cd5605613d8e62a42b19e418e51d98a4239ba3e6c07125be036c6ff82db05fe0bd472f8e5d1cc208248ec87530f261f3490a8607302a39aaa47c4af098e523c736589389aa12126f9c2e91cea0b74730885f1be5624606280b705b601bc96f84313122172c81082730cd6397c0198e5b05ba010473080790e6a1f74231851d02be39542928df320d239c2c48c0b722f20104c3854578ba2515ac32c1010d21610e258842b09395f4e18084d50cd9552673384292a914ec613e983b1cc11e363c6939384fe398a3c6c78d1cdd451e33e8a6c8f1b624472e8e7325be03ec03598931cce4e4c73684cb276239a4214878d1cbe37fc17e8e65252e1a447388e55097e0dec8a3478d9cba39cc9d88e690ba262449c98e6d3126399c96f80fb00d65b0c1818e6530865f4c87c8e550f261f9ca26851d0a3e05748b28e7106ee395c92384030f195f4e1bd91890f261f9c291944ca7634e4c736848b27614e4ec4998911ce64b7c07d806b272639a426a98651cbe036cc488e5d1ce60bdc73080f10cfa604c10482e51cce396cbe8804d056660e49f98230a7633974c4898651cbe0824739989301f6610c64b808f1cb65f44011803b2762172c87c878b0f06398c11882872fa56246c489893b08639bc02a8e7301f6023c82484891cda4e4c73458919ce6397473a98913026623ac48ce730cf26102c47ce5b2fa23ff2907d20f0295622e2159428b0cb135407d806b013e518a8ecd2df0ba2173c73491d91ce9603e17c8e5f012e0bcc73083011cea019416d80d901e212dc33d87570e9e1f343b686550cb2181c3838e6b1ce215ec2a98e5704ba069aa59c1d100ca0dec9ed87512246) (q (ReplayFast.packedGroup 6 0x12b6139848506ee14749d343e78ede44a410483a186f6096a0d1c2e5021200d467881190236047472b809503460e841f38e7505ee0c047308e5d3146019c25687911cd2601c7388f0b1cd6522425d90e88f23068c1f38e750602397417e8e5f04120b943c898550ea51e4608c8e57074204243c5876d034d12b60d183e71cea0c0472e82fd1cbe08241818e650232395c17285cb309e1e443a943e7834612b4730811905ea0bc408d83e6895b12b472e8c531bb6018c08c8e5703460bfc73282f91cbe628c084826b2b564972629c1a3095a397417f82f91cbe39943c68e59080a628c3ce82791cb512b6c5183a10232395c04a84ad1ce2130c6298ddb30e6628c82f508db146174c82fd28130dd314e1d087abb15239ca256d8a305ca007c01984ad096e130425e95ab1cda39a473585cb0a664834c308e671bb639cc33c9291311e1cd439e90eb0f62208c130831b0bfa0ddc15885af02ba398c1e38252895b019cc5183a10346046472b809505ca1d543d890d1095a39943d58ddb0f1a396442c86791ce51eae1d080670232395c04a82e50ea2068c06c80350f5660ac73447ab8a6612142e5874c895b036406682fb1cbe08249db81b91cd10e860d180d9019a046472b82e5004e00b405a80c3039e070c0e68e711cb23994834878d05fe39d46ed8e5d03725ce473441b98f9a39ca0d1c027005a12b472e81b901b60e8473a81a31cd61eac72c810330ca3984629905f1ce5314e01680270372036c3d58e591d960e8473a98651cc219ec25b80dd288e39942568e5d0232395c04a908d302d1eae3d58e69034639ac1d08e75005a009c0dc80db01ba00d48468c53098612dcc3393b11ce239b473086050a66482492d948ca11b0e8473a84ad30e63972629c1191cae070c2568e5d00ce046472b809505ca00b401381b901b603745a5c0c721e25fd23d5c3a11cea00b401381b901b603742568e5d0232395c17285d309821eac72c81c316951eae06e878d2e72376a0d1c3a11cea12f401680270372036c06e84ad1cba019c08c8e57012a046c17281090f5639a4629908d034639c2629c3a11cea12f424c802d004e06e406d80dd095a397408c8e57023a0b940848c53240639c23d5c3a11cea12b472e85d322210e8608c811d023633c48fb83a12fca1af21d0c1b9305219c433a81190236511c73291f7005a009c06d80dd1cae0b9408483a107ca100420183291cc20c743d5876d291239c429a9874b05333c408c811b023a47dcc148e6b0b96499c8888e68b053186c1f251f78372511c732811d023600d467896710b96499c7349111094e39aa888c02d004e06e406d80dd095a397408c8e5705ca12e45a581c31cb21e3438f8dda98a7019c04a81a28abb0e3c73141a3839e068a0dcd1f7288e39942568e5d02320474c50969f1cda39d426384c9098a39a4738855d0ba606e46ed80e901ce398472c8e6f0a3e44446298bd702a2138c93641b98f1a06e28fbc4af288e399417291f71cc60e3c64851f7895e12b472e80670232395c04a82e5018e1d543a890f121a2444c8fb8e753126133473485d3305212bc23258938232395c04a82e5095e12b472e8067018e43c48fb8e750ea2444c0848e6b291239c42698e690ba610c423251f78212135c8fb584f839a5fd608481a69e17624c78597f4b00f14ccc49569f804e00b406e98a101b6132c73655ab8236046426184c1097a39c47348e6b211a4302abdc035003e009cad5544782320fa408d83e0a76300d425784a6895b60dc256518f89824ec42f3cddb0e4a173473944ad823a046c0198cf104e612b473485df8bbe179c35e44ad99e2047408d803304e6177473a85cb0232395c172845f095a4e4c6ed918f288e073c73884cf099239ac736957b3015463e2608109314239b426284c91cd639c4218918f08c9511e67885dd2726376c73a84c10b96025439244ad99e2047408d803304e6177473a8027005a036c2568ddb276203fc73644ad805a009c06d80dd19e2047408d803304e6177473a84c10b96046472b809505ca1c94016802701b6070c72c8ecb21ca602a172c03319e20b6c172969f1cea613c13984ad1caa046c08e85dc895b00b416d8027095a5a7c73a803305ca613c139866501b639cc32d85cb300e39a406280c10212627cc5b94471bb662e40a1816908d2398c72c87e704ee1cfcc298e5ab17361240a354478f1a09fc13e80ff0116021c72c8e611cda511c33e89d0b16f61240a6589f85b600cc172984f04e6172cc038e69018a1d8c3f3984908d1615e7368ecb01fe39646ed816922bd613e17298151cc20b84c4f557b9cd209cc13a85cb2af6396cc278ddab00f12b41728cf1300e39ac30b969f1ce9185e01a80331c2a179430b835930ad5a7eb4f82e4b00f0b94c03989f06b212b4172803519e20bbc1738e751cbe179430c9857acbe624a8d0c027005a03fc8d0580785ca0b6c01680331c2a39d473982ef05c639947309807108a09d413e8e6d1cb6376c0208ee8895b0b942568e752d3f0b8cc4a51f7a91239c283ad075029912b617282db021200cc25684d509ae13447348e711cd65a7c139837730ae395429291f720eb41d4b7c585780660b9416d969f04e604641ce93baad3f12b426a8e6909a239ac21884d71ce20b940628109006a007c013802d19e2172c23287df0eda) (ReplayFast.packedGroup 6 0x33c47318287050a398472d8e732502607c04a8e751cae17842ed90a0818f172c17a826b05f6398472e8e5f31464172018c0c71bb605240d18e55021a00c426fce6506f611069c98e5c8063031c6ed84af029a00d4013802d0062036c6ff830309ee39d482298768063022c07f80311cda12d4738410d818e376c3c68e59034662bc72a40c783463bf406380b922bd031e03980c3095e05241bb81a31caa0424013873521ea43ac0a3851d018e39b425884b7021a39ac73a84411cba0dec26f8e651cc6621c08340c7806a12bc08480c30346395439a90f5028e147423e8e6f0a4239c406384eb0af1031e39a90eb017212bc013802d01b6137c72e82ff2df639940638e5e89bf05342e5814903463954013837b21f239946ff8e5e829b068c72a8109006a0534242847f0a3a137c736848b1bb63bf434d80c30172051c86d86168d3700d40a6847f09be39b42458ddb090e399c02181a31dfa121428e8e5502121a6c73881d3028e41cc39d807a8d37137c736814d0292068c72a8027005a1a6c730922d020a39948bf837b1cb91a6e01a814d08fe137c736848b1bb639cc0d18e55004e00b4c51869b038a074472c8e651d9641a43e68e7489bf05340d18e55004e00b426f8ddb1dfa1d8406181c503a2396473294850f2239823e3c0431dd24e7c73547919bb66284739915f0cfa48fa3b0c035029a12140d184df1bb63bf4c50851d1caa04243add8ab028d137e01a814d090a39bc23f851d0346395417281090f1a62c472c8e73038a137c0a38e750ec65cbc3fb981b1cc11a6e01a814d090a14740d18e5505ca042434d81470f2243fa34dc1a31df90fde1ed8e5e829b068c72a82e5021212bc26984cd098e39c47358e6d03a60264c50814d21fe098e34d8e54829b068c72a84d323b239c20a4c1a31caa0b940848149095e134c26684c71ce239ac73681d3013262848ec91228293068c72a82e5006a007c3ad847d08fe14742e581491cda05346ed878d234203fc72c808f038a09ac0b0920f1cb905360a68f0b1cc105360a48e6d006a1d6c23f847d004e00b40a68105108a4fdc8c084f6829300d43ad847f0b9611f40d18e5505ca62843e38e711cde412c6ed8f0b02923bf4730876120e60fdc868873b1cba01dc0038262a0971e34018816b1cb13c2e01a875b08fa068c0a490731dfa1cec79f47c7b14200d43ad847f0b9611f4282851d03463954172810919e2074c25a9123012a4f6c72b8e5d023e177a3adc1a30eb641cc39d8f0b1bb61f1c72e83f71cc23bf479fd8a322bd185e2438efd22b2399a220c1a3006633c425b84b51cea39c470a861706b244ac220812287ef00b4678814d05e645fc422986707ee39b23e3cf0b1bb61d6c839873b0ec2434417287cb0f8e398405c814c9e171d6c3b187f70f1a122c2448e591cda39bcbe893991cc20534b97984c8f8f0b943e380788f974a3c3e3c00704b51d6e0d18e55006a33c43e58e650f8e02d406181c50396396472b878d023e04846ed875b1cba05242428f0b24ce3b2c0dc8e748293068c72a81090a3a3bf40a44f0b829a3984172803519e212142e5926704c239d43c9867b24791d6e05a82ff0eb51f1e0d18e5502121f1a3e5c1a31caa04240e887c7828a1a6ec5898a48343068487e414d8346395403282e5021200d43e382f705e60bd41788e751cba399472f81d1012e05343a898a11cda1f2c73985cf0d36434424587611bb63bf493b47cb88fa11fc28e85cb27361d7c34d47c7834639541728109004e00b406d986901ba04046ed8e5902d207140a290fb0f2341cc00196ee8eb700b401380db03463954084803519e2074c0e281cb1ce2396472b878d0aa2047c6ed85df090a147477e97b122bd031e3ad8e61018e1dd6c0a8e5c87ef12c473a8e6b0bca185c3ba40c7834639540e8809700ca0b941bd83f7095e134c26a80c71ce239d43e4916e87ef068c72a837b04121d6c73081d1012e01941728109006a009c016814d0f321f1c3a8829d07ee193473a82f72e5e036c6ed81011cb205a486e475b834639540e8809700ca0b9408480350f22395c8258e6b0eb639741bd87cb029a1f1c3a89293096212ec72c8e6d1ce206ac82747cb895e134c26a8f3f1ce21f2c73a475b8f22395c090811f034639540e88065006633c42ef875b01b212bc26984d504e63cfc7388e7506ee1f2e3e5916e8eb733c43c88e57023e04842ef904b1cd6025c01a8033090a3c2c28e84bd0eb639d41bb8e14a0971e4472b8121023e025c01a803319e213348258e5d0bbe1214785851d0eb60ddc70a8e631cea09dc2618e731cb639c433c912b0c0a447a3adc1a31caa0744172810927361d6c3b0907322321f2c39d83f7252639643c68ddb20be459c14e505f8c0a19349768e74a09713343c88e57034639540e8809700ca0b94084803504120dec0a687990f8e1d4414e83f70c0a44ac8c48e710f1e1584839939a829b1d74894814d23ce1a6a3c8c1a31caa07440848791034d3c2e0d18e5503a2019417287510e72398c13f82771bb649ac72d4791834639540e88295012e019417280350ede43c439c875d018e0f9c72e8791060239d425b8e6d1e1641448258e672522376a785c3011cea12dc73681a3006a13dc8228ddb18a73bf48af4791895e068c72a8035004e00b401980db095a179473a84b730f9))) (q (ReplayFast.packedGroup 6 0x376c2438e67008639bc7398031093210b473a85cf08d603341068e6105e20bd41928e5f1cca43e43c790eb100e1cd49f0807900f6396405a80b902c23bf492381591ce214743838568841b39cc72e85cf1bb60c1cc5192910cf20a3439a873d044a43ac3f487b121f21d4c13092150636397c10682fb057e39943cf83ef104e183c329446b890e399c0218e7325be131c03884d901b6211406e8ecb1cc253e403c8e590cf2181439a873d0fd21ec485f88591cc910b621d807125be121c7338ddb098e068c73092910e6a43ac21680db09da53e430d8e5f21f2172c338442d9bb6121c73392df00e2068c73092910e6a43ac39c98a306060bf47328e5f012e43e48c485cb06f63954c038e711d9e0f9e6ed92df098639d41f3980d1cba130c73a84bb1cd602e42438e67008601e439a94f90c0a186c8e38e5e87cf01c40d184c7051a0c042f280db09da19c20d1c10527ed067e72c8ddb02d202e406180c5033e01bc0d18e5d1cc2398c1f38e65310e0ddc86e43e78172030c03782e5a53a39720cfd2df033e0bdc8cf41a382d202e4061803100de397441f940d06ee39948af91bb0e76100c3be97f0833f39646ed8e6102d202e406181a31cba0b947328405033e0ddc8c581e51cde00143bd873927c1067e6ed819f02d2458a172ce591bb6068c72e84af033e036c09d8cf107ce15e417294271cd612e473485e5224a09cc2168e6f032a13b4a988be685cb09741728e5687cf39646ed8169027612bc81b92a71cde065490c85e50bc639a425c8523138a39acba7853e8347067c0b480b901860314018883f281a398c1bb8e652376100c20881a304ba395c17292a72fe248643be85cb2da50b9606184af0af214748f68840834712bc06d8cf107b2068c73584b91cd25a742bc852b0a62499c35e87050c224eb20d1d69d284d067e18083031cba5034732414db0aa0432090c4cf0aa61292018c0310352395a08fc5d3021b4a8c531846a80630434090811f0346067cade80311cd2053425c8e6b278617ba0a6c10d1cc2628c0d18e550396025403282e5169504360868e75023e39740d18e55039602540188e6905ca0424013802d05ee5a7c0a680db30d204040828ddb1cb239b40b484b31cc643ec1bb837b310e39920a6c10d1cea068c72a81cb012a00c4734806505ca12bc26884d70eae39ac73887e7029904860868e75034639540e58095006239a403282e51cc2628c1f387570fce048426884d71cd639c40a6c4310a4a118a090c1a31caa33c40cf95bd021a39d47308121029a047c72e837b1cca137c73898a303960b9404a806507ce1d3c3b681092911137e016802701b600d400f8033275a600c3b894b730ea0f921f3c121021a39d40cf80311cd200d400f8027005a12bc25c80db1cd64eb430d877107c905367308121023e39740188e6903463954013802d029a12bc25994cf01b63b2c6ed883f1cb1053673098a309bd04860868e75023e39740d18e5503960b94084830305fa399472f83e7034d043608f8e5d034639540e580311cd20b942e984c1029a177c73098a302420dec0868e648bbf05340188e69023e39742e981a31caa0bc472f984917fd05360188e69023e39742e981a31caa0424013802d029a0374c5080db1cda13242628e7110ae39aa0a6c0311cd2130408f8e5d0ba6068c72a81cb012a019417287550eae43443f38121029a398484693b71bb6005c003846b028620f20a6c1a31caa047c72e8e63006239a426081cb05ca0254032875521a2174c14093b91cb504860188e690982068c72a81cb05ca025408f8e5d0ba643f208fc0311cd2068c72a8109004e00b4019811f02420374c5098a31cda3984179917f27ee467c13984c51cea39c41bb8e6b1ce6173494a4121833e047c09081a31caa072c04a80311cd20b940a68e751cc609fc2f3414d812a068c72a81cb05ca067c08f8121006239a40848033060209cc1bb814c824300c473481a3004e00b401984af098212fc73a8e71060209cc06d8359024614242828a78823f067c0d18031023e1c94736819f02420bfc2ef81a31caa072c0188e690212009c01684cb2d86036c72c985701fe1cd46ed90f502d262e2392c26d302a39840cf812105fe177c0d18e55039602540188e6900ca0b94259918f0eaa39d43d88e730cfa0c7420191ba8bbf00c40d1969f023d137e0188e690346395404a81cb02120b940a6d849224504860cf80311cd2068c72a8027005a047c180969f024212bc25980db1cda3b2cc2b810501fe396439a8e611bb643d48ab816906ee458a090c1a30062067c08f83012d3e172c0d18e55039602540188e6905ca398c13f87251bb5047eade97d70bd21adc09140c787de1962018c1a31caa01940188cf1029a031c72e811f1cae072c172809502422d2a0a4c76d2fe904860a680c71cba09ac013802d01ba628406d84c71cd9047e08f81210bbd031e0638ddb029a172c0a481a31caa0dec26f8e65016a072c09f8e5707b6397cc3190f88d371cd48af44df834639540a4837b1cca0b940a685cb006204341bb8e6309be39842f0c40d0801137e0a682e5314600c42e580c71bb64fe472f81a31caa05241bd8e6507b6395c04a874c821b0bd417d8e611cbe628c9fc40c78292068c72a84df0882053401881a31caa1e3472c81c5018e468473698a10b96) (q (ReplayFast.packedGroup 6 0x39ac136815f08d61c92309c5cb095e020c6ed80b724fe39d42688e6b22ea444c3f9983c8bcf0ac418d45e185ba60e22efd8b508d7074c72a40b79cc202dc7394209b10a396205cd23f308902de3ba80b725be173c2e88e751cd20bdcb0d40b78106376c05c806d00de01c472a80b71cba39a4104846b11a60dec7328e630502396c02080790e6a194cc44446b8172020c6ed806f1cba01b405b837708d6396c1408e628413020c6ed80b900e201bc72e806d016e515410483770dc60ea41408e5b08d75e9402090d88413398c05c820901aa1782104c0831bb601bc72e806d016e3994175846481731dd43098e7525be020c6ed82ed0172460406d8e5f0bbe0bd487c8e650f1e43ac3e48735041239a4260871e8413020c6ed915f02c2179c77e40b985da4b7c0418ddb01b212bc05c871f1cd2211426984cd1cda39c473586770f8a523c0e781d50412395c1fb8e648173020c6ed8031016e11ac05c87e502c2434490b914c8c274b7c0418ddb03460bdc73680db314212bc26a84d109ae39a47358e7122ea02643f291130fce434439f91790082396c13a8e5d0106376c0188ecf28ae457c7328377310a10042098e58888300e421d8a6d1cd5020ec2098130f6639d496f806b010639b407f8613098e036c72d84411ce619e416d98a30f1a39642e782010ea647e489482b30f5a397c42c82fb1cc91ece96f806b010639b407f8613098e036cc51878d1cb20bf41818e5f1cca1014c09879d1cb5184e0418e6d01fe4b7c3c68e5900d639a430987b31cea132c06d830105fa0c0c72e8e5f1cca43e489487ad289661ba3d9ce69010639b473986793026396caa49049091a4e4c790461381fe39cc96f806b0ba2173472e8e75060244ca041c4411ce619f43c68e590062184c72a87f51cd2201c3d987f7307a216c738853302be020c0ac48078f1a396401888591cca398c0c4912e8feb0b7c25985d1307a1fcc88991292435184e16f98a31ce61e3472c81c50c2639a4259973c8c2739bc403878d1cb2071416f80671ce619f4c5192df00d6415c738904b0116209c25b8e7520d2184c73295e50fe9209e16f80672841201e3c68e59038a0b7c03398a31ce6026405f800f1cd610ec2668e6f02d660f43f99677225214748f287528f3f134417b98688f2f0c1c73a84d71ce207fc03498a1095e084410c8e5b1cbe0acc8a987610f2d1e46730867d314613542668e751cd61e4410882191cb63afc72f4791899a39ac2698e7109aa39d413987610e4a625a3b0c1d303aa4fba392c06301320b8c2578bca895b605473784d300de018c6788e610ec2121429991251caa3bf479f87350e7243d43c884ad1cae027439280da8f23628417f82f90602399472f8e7503a2025cb4647618866399c021843b1cd63ba43a7c67d1ce51d363a6959906ee3984c518031305e3994202874f1cc60e4c1ca83891caa616cc238f548e9f0274aac474d82d26162392c72500623984731842d02c246bc77e442d84ee396c39e87b10e6a44b4018874d1cca1d3c72a8393106610b40e38e588e9f1cd4896874d1cca09dc72d873d0f6243d40678cf103a210b41bb83950712052c28e8523306510b606e80cd085a09cc810988d1cbe3b2ca258e588e9b033413b8e5b071a09cc81081ff3002397a392d8710cd7010432bc0dd00f10e76018851d0a4639541ce815e8ca743ac3ee93b7002e4cca26fc2df314600c439c912922be1f2c0b092531df9119672a81d122f502e60738e592cc24b7cc518e61314239b403985df108a39a406e806d27ee39d42e6919f01ce3964c32803102b24534329962b0dca14e481b86b70bd2273205bd2df31463984c508e6d00e6177c4228e691caa612477e8e5525be628c73098a11cda01cc2ef88451cd202e405a80b709be39c48cf806f1cba1744c02986d08c9137e77e8e5525be628c73098a11cda01cc2ef88451cd202e426f846b313201bc2e88e5c89bf1f8c3f390730e7e137ca044653b1463984073984b1cb1177e6ed98a31cc202e401882f705e60bc473a8e5d1cbe173c87c87930fce177c7348f3d1e5a14740b081591df9177e6ed98a31cc20bcc72e82f71cea173c1788e5f21f21e3c3e482f51cca039c72c85df2cc2179e0188159229a14cc1bb916f1ce1177e72a8efd314639841798e5d05ea39941bd82f71cea173c1788e5f21f243ac39a878f20e602d40a284df800a01ea235c0dd314239b496f98a31cc24fdc73a884501b639a42629333086239aa216c063204219ac72f8e5b012e0b9c020883c841b01bcb7d8e5f0e7a1ec439a87e900c64b7c06d917f06020bfc7308e751cca628c33c84bd254248541f9865682af4b7c2438e671bb6018c03880311cba46141068e6b085a39d40d18e6105224a4439a90eb09be39942358e592e86397c8c4837706f6055c72a446bb146018c01881c708d645ec738853324f5137e96f807103463984c5184c706065b0c06d90371cb213b42358e71243211d4a46446b83923bb2216c20d1cd601c472e91851bb6121c733804325be131c26c84bd085a036c42280dd1d960a4403c87ab1cb21ce40e381c9038a070c7328e711caa395c1c79288885b39cc72e85cf097a376c06687cd1cca10b472f82f11cc20a44c5192910f561cd40e890eb1caa09841bb8c90885b082487c8607221d08360388e5d230a) (ReplayFast.packedGroup 6 0x5348a6816122bd05360418ddb1cc2047c72e80b70a3a001c06e80cb019200c467883770dca0534738852d0cd601e48af8e5b0086077410a93431ccd053616f80831bb6001c25f814d0392396476598450f96002492f8792829b001c06e814c823f00c408f98372299047e73080b7000e037406680cb0192020c6ed803119e2054c08f8e690a5e14dc2998e6f043639c41398e150b9611e473a80391ce6130c171803b310219e43f4865901721c1c7658e6523de067208fc161000e03740418ddb0d3602dc0b08e610a3a001c06e80831bb600c43ee8e63106609dc08396f91cde396c735915d085a172c234944d0982399c73a95f710be186c72f40b78062057cc2e80b71cd2615408f8e6105be020c6ed80b71cd200c40af815930be001c06e871e823f00c40af811f0aba399208fc0b71cd200c40af815930be0ddc08f8e5d30aa001c06e80831bb60bac0808e59038e068208fc031306e057a05bc03102be0564c2f816106ee001c06e80cf0106376c67880b71cda3b2c0828e59033a39841c9838f072e0e2c72e8e652c320b7c0e385cb305902de018815f02b2617c1bb800701ba033c0418ddb19e202dc73081011cb2067413d838f072e0e2c72e8e652c320bac0e385cb034102de04184d90062056400383072cc2041a003c0071cda047c1068e5d016e020c6ed84df0fe660220dcc0433089001e08f80071cd201c405b820d1cba0b7c0418ddb3146018c26381b925be036c17e8e5f012e0c143a893f90e72172c94890511ccd0c160dc80071cd201c426392df01b60c0c18241b99ce606e473580991cea001c73484c7023e02dc1068e5d05be020c6ed98a300c619e42e787cd1cca0c149a292a121fa0fbc3d49214860b399426381d103aa071c72a8e711cb214cc2bf8578837339d408f80071cd202dc1068e5d05be020c6ed98a30372399418290c11ce61194bf3853303aa39c2182c20d000e39a40389103016e0c1c73a81b9060a399408f8e5d05be020c6ed98a30062172c21d847508ca057c3d586e3273a629c845443b841a001c73480b71cea06e4732811f1cba0b7c0418ddb314641b428e94b31caa14cc73881d52fce39ca0eec03102c245341c58e628373001c73484c70372047e0038e6900e202dc1068e5d05be020c6ed98a3095e047c2328efd1cca37fc72f81dd1cda10ec2208e7520a2399c02180770e6a39cc87585cf21f107760ee8e71016e083472e82df3146020c6ed811f08ca39940038e6900e212dc2588e751cd602848344441800e39a4038843b1cea12f47359103095e02dc1068e5d05be628c0418ddb023e11947328dff1cbe172c27b90f920da43ac39a86168877077473880b7041a397416f98a30106376c08f84651cca001c73480713041077605b820d1cba0b7cc5180831bb6047c2328e65000e39a403884b5098612ec7368e751cd60c0c881411f800e39a403880831bb602dc1068e5d006233c408f914d02b20ddc29785331ce212d426184bb1cda39d473592df0876440c17e8e5f231243ac39a928f252200ec733901d286a414208fc0c3000e39a40418ddb016e083472e98a300620584c2f815f0a6639c425a84c31cda39d496f912709be39943bd8e63030e077472c4007806211040618007023e14740ac985f02bd11061068e5d30aa02dc16f80831bb6628c38f413f86ee00c40b0813f3069047e003806d088212e408f8e6a888302dc1068e5d05be628c0a6411f888239b488180b7041a397416f80831bb6628cb9c8e751ce60bf42e88e5f21f21e4c87587e70e6a119c004928e800f1104736845f016e083472e82df0106376cc518e55000e172c08f8e7509964b7c38f84bf1ce2067c2bf984908d6399483496e10af111ae1bd97410f1e43ac839873527360014947411f8106376c05b820d1cba0b7cc519738800f395405b820d1cba0b7c0418ddb3146018c2358e750ba6130408f8923219a43f441780070286502a235ce55088239b405b820d1cba0b7c0418ddb314639cc2e8892328a243cc8378e6b1ce2067c2358e5f21f243ac39a8c5288d75d0c30d802b2bf5110605b820d1cba0b7c0418ddb314612ccc2a871e841b02dc18380831bb611ac1808e750bbe39b4106980b1cd10836220846b016e0be472f82db3146020c6ed8e730c2609ac72d93070419110623583011cea02dc2ef8e6d0cf612dc17c8e5f012e0bfc73282db01a201bcc5180831bb600c43098e5b042260ec73484411ce212b42e5847504e2057c72a81d1301d11060418ddb00c600c40ea989d105e00ec3f784408c270104159820300f21cd489682968bbf11ac17c8e5f060239d405b98a30106376c7398679301a396c88f85e10c0a181c3d68e6b0e7257dc9488e66841b084405b80831bb611ac17c8e5f060239d416d80d901a201bc0188e6b0c0e08349488e6700c200e421984391cd2189c2e6826b17e911ae037846b1cda440c73586130bbe39a2309c46b1cda01bc26386128bbf11ac736806f0bbe39c42648613a5be036a2efc46b1cda01bc73984b9016e628c0418ddb25be036c2658e750b9a0b8c87985df1cc511ae03780b7060e020c6ed8e7325be036c23587911cd249fc73a879709ae13441398e711cd60ddc3b098590a4a41d4b7c80050fce1cfcc22446b8106376c73980b70062184c73485e509a6133423d8e751ce2)))) (q (q (ReplayFast.packedGroup 6 0xb7c72e80c5027e39a40a6873531060e74737414d800e0404730803105be3974c299870827f00c41708e6505ba397c1718e7505be3974c17903a806302dc00380dd0106376c018819f027e3b2c25b81a11cea39742328e632f56399209fc031010608240038107027e39ac72c814d1cd202dc72a8ddb03ca39740ee873521ea43ac0ab906d260e14742e596e9108104fe05b8e55010612f425d813e83bb39640f28e5d016e39540418ddb02d208240038107033e00c40a68e6901ba01dc0ee8617000a399c82894310b961474b69907310810796c3880b71caa020c6ed81690412398400380dd22ba1cd4896820d03ca397a106c73d0f620824730819f00620534734800701ba40ec73a8e730cf2485442c8403268e3992104c19f0062030c05b8e55000e037406680831bb6041408098671cda396473a81a102d239747319887253a39920cfc03106ee067c72e80c3016e395400380dd0106376c77e90dc833f0ddc0a68e69018602dc72a800701ba020c6ed980d1cb606847368ecb020a39640b4915d028a44243a6873504ba1ec487a814b0a3a39cc1048e750bca067c6f683e71ce1082600381a11cda04147308ecb1cb219e442c83db1cc906860a68e690106376c25a84b71ce239d42f284ac829b02dc72a8007010612cc26084bf1cda3b2c09fce75033e39c2063c34f06e500c60a6813f04361cd489680b71caa072c72b80c700623974c0e81a11cc20f6c72f987103cb080cc00413f818e00c472e981d0342398405b8e55000e03740418ddb00c620f401d80050086010487d8e671cb60ddc10440318106376c0188e5b0402001c06e80c7041a1cd4875825b027e44b40f28e613002397c3a980b71caa60741ed89370396395a09fc0311cb60804106873521d6096c063800701ba020c6ed8063027e6074417420d8062396c0418ddb00820832018c0b70106376c77e80c7016e39540418ddb0062100c10d873b042a1df472c81c51cf908562078e628063079473080c7016e395400380831bb6607410c81cb038a395c72c8ecb04361cd487580311cd2609c73a91bb06ee46241fb4031800e02dc72a81c51cb23b2c0e98e710396395c06780cb0192020c6ed803119e2154410a8e670e9e1f1a10ac061086600e40ff82150ea614c42e591e88437001c06e808322be376a10cc00701ba020c6ed8063105e1a6a0f2c0c7303a068605b8e55000e040472c81c501ba020c6ed8063105e1cd4c3c40c7816e395400380dd0106376c73281d1018e39840808e5902d20b94c4a80c7800e03740418ddb00c602dc72a8e6503a2031c3a89129105e1cd40d08e5d06f61f2a0d0c1a1016e395473281d10106376c031800701ba031c417873503ba399c0f2803b0082396c104c211000e033406580c90106376c01882730b9600e476184331cd643cc73441e5816e395473281d10106376c031800701ba031c4178735043507760418ddb00860772063c1a11cca02dc72a8007019600c404b80990006003c72f8e6b018e396c10997051cce077439a90eb0742603472e41dd800e03740418ddb006206e403b8ecb0411031e05b8e65000e03740418ddb018e119472e40c7800e39940d081dd1cb23b2c08180831bb6025c72f801100060c1c05b8e5501ba40842e580c702da39cc33e80790e6a1cf43ee87e90f62208cc11831d0c0239d434b865929ca235a063c5cb0106376c008800d016e39540e8800701ba45740a287350e7a1f743f487b1304639d47398679018e4cc20eec0831bb6000c05b8e5502d249f20d0ce65034239740ee81e51cce00c404b8e5f04320264735800701965c1472d800d06ee02dc72a81d101ba020c6ed8efd0289086e0418ddb041b195c0034145828a436c8ae41e583ba00340018377016e39540e8800701ba020c6ed81e51cc2040472c81691eaa01da0f2c1dd001a0ddc05b8e55000e020c6ed81e51d963964202914283cb079439f87f73011079604181b91bb5077605b8e5503a2001c06e80831bb6018c41787350eee07940ee81b91ccd079605b8e5503a2001c0418ddb1cda3b2c0828e591cc2101473e41dd816e39540e880831bb6001c06e80cb019200c46788e6307120e540ee8e5b008245b20eec2112685068605b8e551cca074400380dd0106376c94e814d816e098a08fd0eb04b502de00380831bb6047c0808e59016e05d473740b783ca05348758007023e02dc06e80831bb633c40d083770dca077472e832d2312397c1aa820d05da39d484b86bd30d614bc734420d83ba39740a690eb03420ddc8c48e5f000e047c05b86e503ca040472c80dd0106376c031925104b6396c0078281105e516c0e1981883cb001c08f81051cda02dc25984b530fe39a20eed8370343047c3ba8031229a05344018007023e040472c81051cda02dc28e80dd019a020c6ed81a11cd214cc0ce8e710392522c1e68281080201f472d8e6507e20fbc92841a1829a1f74003811f020a39b405b851d09666154234414d8e6a001c08f81011cb20374041987a823f02dc0a68e690a6639c40418ddb1cc2047c72e84df0ef61fcc0d098111cd9068605b814d1cd214cc7388e6f1cc2020c6ed800701ba040c72c8175039207947318403080a39941c79346829b398408f8e5d05be02dc28e814d0e6a1f7487598550ea6005c233414d8106376c00380dd0062) (q (ReplayFast.packedGroup 6 0xc0c0de809d0536196437f814b07a21d240de414b8cb21c0c14d87e90296070418181bd09ae1f1c37a942707b648aa3e3c1ad14f11bd635486ff0e061b0c356830309ae15ac1ed922b273e1294a7197bd0a7e04140c184248cb30a6c3f481bd02960fa426b86370abe06b42bd91310e324e2c2c6810509d613bc21297450c562f6432c8c250dea0f3461194ad0f8b152c4e546598e32196461247598bf6301a32cc6590dea308a14dc1bd05361d260d69130853701c403684d7035a15ecbb793d9281e0a6a344c1ad0af5052e0de84d7237606b40d481c10af6052c00d86892dbe04e2344c1bd035a135c2bd814b23761b94036835500de0ef41d4429b89ae486438f967082970c0c0de81ad2262135c04e814b243259c438a92a72f7a4c220a5c7e92376135c0de81ad0af61b940e081a906aa02743fa870305361af4295814a85372d3494180510d0e1a24083414b860606f404e91bb035a06a41ed81c109ae15ec89887e90fea0d5438196310d365c7c38080dd0dca1474296858d233a041427584ef2e8a18143168807007200ec02e814b071a0e044e3414b8b960ddc1d493890e920a6c3ac814b1cf239dc41a47599bba3a2c2b98e8885370a6c3ac47498f8e1f143a447c79d0a052c73d47c58eb21f148fd8f6d1d6e3dca3e2ce1b1c621f140b5939513191d267128f951ed205d4921429b85361f1c3a487c5056a3dac70292428f8f388c7b3816924850a6e15b8203014a41ec14d47598f8e02943a28741225244b43ac87491d720a6a3acceff2f4a3c0a0a5c1c5104e1d640a5482782d205ac6f1480784de4ef48b583a88feb06f40d691bb09ae15ec0e083db0fea16944038624902707140ef48078dca59d49cf84a526725a5ca7147f5860606f40d6913109ae027478e92e7254e5ef23f4d0d320d11a2e34586890e091f3635c835906ae4dd47c647cba7064de40aa8edc8f8f028c73b8eff05723c4a3e2c0a31c4e377a3d9d26108f91eae09b812f16991ea631d961e8f2f1314252449b8976126a3c9d84509663d0a3c8c1bd00ae06ea3c7c05d00b206fa2b9c5732df11e3608b94da8eeb07d48614761877a09a41fe96568e9f15bc2c384c70a751a6e1de869a8e9b46a4b3883de8e4b18b4988424da58a09341764481a4c2120211ec5090a0e08f238fc71526111a6e136955e8cd7023414946598bf61cc232bc3c72ca5194e96285c48c2f18b415382d68c2720443db93870b6d092e09b824a8bc718c412094d48bbf04dc06345c7ad92559c96293752b951576a8e90a929a5154632d96ea8a6f1c5c31883330d3913de32f9224876740cc1b943718b3a580a09ac34d076604d41b8446b88d61b1c3648c930d9a2d143658c5909ee14c623a94d089ef1b1c5ee44df8de605dc3b38852897b169c23c85e888d71b1c641846b0d8e25443648c930d9a2d143658c59129a1b14136972517ba11d427495e90bde53dcb5e803888d71b1c64d846b15d21b2464986cd168a1a8413684bd09be0ef44fd854b0de61cbc42544df8d8e1b2464986cd168a09b43658c590d8a137c2f797cb0d6e1694ba2937889bf1b1c3658c590d92324c23a8bdc897b1b1c3648c930d96316436285fb19162f74256c475278d11ae36686c7168a0ec436386c9192611ac64d86610cc61b345a289510d9631644a686c5069a09b41d4972502aa1a44b2496b888d71b343638b45069a1b0c4a886c919261b2c62c894d08d61694a22965f095a592483844ad8d9a1b1c1d88b4488d719d436686c7168a0d3499a8bdd07621b1c3658c590d92324c4a886cd168a2534362847504da0e942f790690d6e14e2232c23f219d092e12580c68823152c2084441814201bc18095168877028426780da827f04fc74c8e8d05663a52216c701083d10462a38c5e881f27a450143f79c760fdc75d81731c0d0fde0b681671bdd0f9e38c92d4873b0ccc20f43958b5651121c8c09305ba0ad486343898bea164440943819c6a3bca182c353025e4bca176c6330b8d0b9631b8a5684c703b4863425d87021484856421ba1620fbc42a89c10faa18dca91840684330fa44e04215a132064a106c593259108261a1872f109640b20f2c62d054e18920eec391082210020d0c6b90d620e920cfc63304864f7a0abc4b503aa20ba0a6c4332d8904fe09f8fc7056e3e6209fc2b9056a3e5a060c2f70d1a0cfa05bc0ef2495020e5f78f1f2876300a018c6690ce2134431240078062055c72e80071cca0b84c4a400782ae3974c0a80c106ee055c72e80b71caa020c6ed814d1cb205a401880c5000e0374730810705c60b7409f8e751cbe39a481098910b96178c7358e5127826092060c0b71caa020c6ed814d1cb205a4018800701ba030473082dd05c2397c732915f07b61cd48e68e568183055c72e8031016e395400380c11cbe37ccb7e40c1818239940ab8e5d016e39540418ddb029a39640b4800701ba0f6c72b97ef237d030600381051cda055c72e80b71caa020c6ed814d1cb205a401880c501820374bf780770e6a60fc94c41579cc600c41758e6505da39d416f8e61310e00c473980b71caa020c6ed814d1cb205a400380dd02ae396c8ae873521d643d41758e65018a03040678cf106ee0e441c3814b2f4a515c28e85cb3065055e01882df050239820a6c031000e040473082e11cca0b7472f82e31cea) (ReplayFast.packedGroup 6 0x1ef442a8927125615149c746858d0a230486c88c711c601c4036853b0abe4f5c4bd48c1a82e21da41cc6410ab91a1646386cd11c6230449f8685127a250c1f7807100de01ac24a85ed09b218dc41c4685918e1b342fc86ef10a21cb43428f0e91831b34471807100da01ac29d93d90abe24640f68195024a04cc46086ef281e25b42fc892692db238c9eb896c9183212c42487b7205e429ca4088c091230c4444850f380de01ac14682432aa143c62748f0ea1b30f4c43bd0d910ee43b6876891891cf239c4a1458380e201ac015801b092a124c2c185bf08b543b6036806b03da066a86cd0d902c201b40358027003604e41fb50d980da01ac86c8380a1d30d3cb2050d9a1b224ac876837721d206c406a8401289d43b60eb88e300de01b446383a3279a0fa4362854b257d43a6036806b07ed439e0f68918a1bb01c403786370c8218ec47f94ef1201436e11290709fe7035c06a807100de1b6c7f950d98dfa246278dc07100de3c6a869c07100d612542748918a1a318e433f50cd8b2217d42da50c38a9242c285fc1ef293942d635d8e99215f0ab41f250ab80be5502854c2a725b20f8c35c835523764aca850c3dd0d7942660a18ee2a11b578c84e86b10b89422e3609593296d41ee317870f25fd41d601a80271e4247c4867506f8b12481204ec09d01b5417e37f8584a0bb1bfc2124a998a46065e54c8011032d3a0e04980991d05415ec4d814688d31304234504b8dca14fc9ec86bb20612ce63658b38a08b12c426d913d01493a4e04b809301323a4a81dc631232540c6a2296b4881f10442074feb8e0216327f2c6bd1d33142474c4f9183da06ea74cc50700713a3674c8e8d080a3f5433b8fda9f130404209833e9ee33e447c485d31ee11e76377884b1052314c159860a88171b2431c94ff1c66102c62988510f3a1cb4078867e9c671b247194fd383ca134495941f783ee041a7e3c4ef0d313e668148cae8eb705b43ad4f97a04218827cac0791cc200fc0034f8d854e47227c5c6b7298a3de6a7c85549eef52e46554f73835e14240914f6d81e2451a1d0c1d106f650dc1d04f6ba0ce4d327b4c09f28c93d9e813903129a53bf69c792ab2b65333677e9066966f015422d4adb8a8a2b6a4d6c4a11e85268e59b89ad0a8a268a59bc5470a962cda5e5c4b7179533166628ccd0bea32f2546c77126152a1e80e96b295072a1c54685f515053d5606984a10ab2156c83486b70c4d3d0e2b685589e7f00fc073816f00ed3cf638085b8931b27cc4c64e6f9cde460cb7c424f8c66093c11d93749e5b0a9c52b4f21876242d278fc3c32d493c4e8e194a09e17147c2908f2e9e071ad435c85ea9dff0a94111437f86fe102275ec6a1279d129626884a49be337c40b68ebc9bcb05ac6f247fb88121fec426424f849e170277ed66f27b1093e962824f0b913bb6068901d1dd93bee0418ffe8977025425d95769de708d412080389ddb1b9487697f29dd3179423f84e90ce13b760eb969a9da710243e887d30f6e20349614ecb8a0214f275fc1d131653aeea748abc9d7340bc6fc4eb79da6388477d4e999d323ddc33c8f8a9d3319f433b8f789d1b3f947e9867b1fd53a2635c83592c193a1631b83070d290bae13f83ac85cf0bac1738fa09cfb046c0af4b398d9a1b1c59c4775879a1dd21d0c2eb074139ee25f98989cf3038cb934e77812e5d2a73ac0e922bd39ce25b91949ce318a4a824e238066388a70fc6b71c3d087e2d7821e9c2f073470b4e6f8972481a678c6ab19e139b638c97969cd712cc91344bd8dc212f2734c5e52fa51e7e050879e818304140604e67a53647fa732c3c72f8d398e06f963693030ccc4c04e61807a5cda72fc1852275397637097249cb71344b794e598a3e5bfa72bc06f2df52f3e3748bce9cab18ac91c4e518126542a71dc6e5274938d603596ce9c630d64b324e27896e54ca712c6612da1388e00f91b89c3f141caf94e1b81d245e203ec17500f9385600f91d09c27059c70f4c718d8659aa5e7c6c718e121064208bce9c0f18cca794df38c3e189426a94629bdf017485743d783965cb21cac06d013e084c088805d00720bec95783d723660e540ac4ded85fa186c9574de382d645026efc61b2a0137760ea87072681376e272862f0cc211cca8d4cf18d621ae424044578866115a665c5f717e9331e31b958e8d0b136434244df8286137a432d6db10ca14da660c6c126b532fe24b91e9092932462ce93c70bd20c045ff4c8384de088a40bc159102e057a62cc719263a0f9a629ce130ddd2ffe26b866e97df1b8423a94dc97bb190439848398e1620e43414b4b87a61bf20a0c7d5218904f60a0813d21cd29b63608f2894c718c49c54a03ab62132ca7d429b81da0a6a1cec717073927ee3a4902107bd27ce4f98cc10c8e331a4f9c63b0c8232fa4c6ccc5199a18e46654951a2e245324a6c1c9038e217249bc1ad23a5234e011920890cb132caa292cb0206473a42fc54b13e52166312861f10af0bf433843898c820e22420c54b0a8a271241ed76b0d3920d608081fc906714fc08890b8904f1904a5088650bad201e12a90908feb0ab411147e9835a55d23d7cf6f1e0e05a4714474985fe09ca37ac22522690dfe855837e8d3f04cc9724659845220443db97a10b6d0f462c7869f26ae18820d0c1a10bd50a6e3d788588297))) (q (ReplayFast.packedGroup 6 0x6cbbe4977803652da4bac01b233125b600d973a92d7006cbb3496580365d0a4b1c01b2b75257e00d906a9287006cbba432180360c822a1c01b0a85250600d9100927f006cb81493d80364f222e3c01b0b8d24ae00d9710924f006c812492180365a3a0f4c01b03d1246600d965c9213006c7614905803651aa481c01b2065165e00d85969203006c80e48ff803659223b8c01b0ee123f600d937491eb006c8c048f180364392473c01b1bfd238e00d8ec091b7006ca42432380360c8a46cc01b253d235600d92ba919f006c95348cd80364a5a465c01b23e1231e00d9068918b006c91648c18036467a194c01b0651036e00d80da917f006c81b4039803600e245dd3f10e3e087a45ad06d0be522c63619308915f0e3c0ae48ab83da4b82450c5fb17b1223e1e1832b047e223a44dc72d2ebe1a0244acb710bf62dca448d5311621223e9b3829303161092446c55f25d1222e153956d03c9221e58e953914a921fe30e83e490f75b9c8054877a8de186ca36487380363a64b8a803890df51bca8c861528d921b600d91b490d7092c0a248398036553a341c0ad1f190b9614a82e487a718b43824145803651b496782a31d31032e074814480df006c09b965a80db1c54a3a406b84de2ab2015c11102b1009eb318158803700ac00d889108b601b400d8683004e032c09c83c300de01ac123828e819701b41e9832b0196006cad6806d03e6246236ec71921351a1621496e489bf152426f468380da0f3487645838e3207e421043d387a601b4037806b079a0a421e9c8f107a6246403680cb004e006c09c90f321ee5a7222ec71708b90f4e036806f00d60f0c14841e78e32445a0f0c55f1cd902d60f380b503c10e2638a8cc086ff18e4b0343658966118a06bc30d01ab17e41e940718ed6069a036c38906fe01bc03885ed06ca238c06b80d5019601b403592111fe61b8c37084010b062414446897b11b2250424a83ef02863cc47048f0b02ea3ccc9238ef48b070d9443b8ff301aa01c403785ed01ae484437183d50dc21acc337868312ee222c49f85490b051a0e37083650d0615142a5887a8d071b8437186b306ca01b42c1888f11b6250c0a18f490bf625942e9c24728a5160e06a840100de01c42f6863711c601ac01587331ece174c2af8495119a51fc6ef855486ff0dfc490438986fe0e242c1837f06ca2464878890510e623fc2a585d380de01c42f6863711c63d9c4e096d911890e268db90d311fd0dfe1bf83890b07434c484438981aa0e241bf870f213a1b7c20086dd06ca238c038806f00da24648788873118a23d41f781431e123cbc2e88f3486ff0e242c185cb06ca238c06b80d50ce20dfc43f896512be3f04467840107de3c4c3418f3686ff0e242e9837f0d09174e1df887686ff20e41c480d50b96035c33888770ba60f241bf45d386ca032c038806f00da3dc478d81fd267a21ac4368f110ba63d3a436c0d5080201ac0b6852311ce390a435c07100de01b40358e4902da3b221bfc0d50802172c06b867111c601c42fa897711762354367834307de0dfc2e7886a90730e2406a85cb01ae19c4038806f00da01ac7e086850d0620e476481751c221744700468581aa10042e580d70ce20d94471888b111e21bc2fa864107de403a341c16b02d21a0a1c4c5830d0a258c0358071120a125426c8493088e0e24869897487130e244bd45838d0a160c495483980e201bc0368f0d1e7217447a44583910e2254493806b00e2125406580d709ea4cec36f86b1267a238c1b2887701aa01bc1e49757067e0a34112889b0b06223c437883910d9160e2a38582913722d44a188391195160e035806f0196035403884950926035c27a933b0d625d5c19f828d06ca009c43b83c92d261b0403685831be9225686988878d0a0d9443b88e301aa241443983c91f82242445788c508020fbc44389030e1e42cc31792ff11ea089484c48879212172c06b80d500e201bc33a90dd0ce2403c7de886b8ba24022342c36510ee1b244508685124e17e437788550faa21ac43988fd11360a0412188871129226e2fc806f00d6514c14688ab1201221e471806d00d60c44702941490d71b244508685124e17e437788510e5a01c4035849509b221acac4896490d722843648685124e238c2fc86ef10a21cb40358071092a1364811886b00e201ac47186c90bf21bbc428872d092a1364811889b0b96035c06a8e470cda152c78d486b8bf20d94037806b10fe21ac7238243110e0a34455c30707a51a1686986c90d0a212c37883650a9621ca342c8a106ca1edc455868510e623f431785c920a60894457812906cd22ae48c90f127cd2286a7f884b102216442fb85b5088e2246478868580e201ac249468380de01ac7228e2a86cb21dc1de836487a71b241e9436586ca23c21e9c63918a50d96037806b06ca0c1c14683d32b9a24621e9c919044a0f4c1b2830711c601b403581ed032a04cc45d90f311210f4e47183d306ca0c1c463807100da5474a9b87b50a8a40bc87988a10a76157ca408977062222aa1e9c87707a624aa1b2d0e706ca4b8c48c436590ee0f1c34288c7123221dc1e9807100da01ac0f68195024a22c41b28975117e25ac85396ed0f76125431b872d09b21a0a1b2c4fb00e201ac2a293fb10961fe41b2851a916301ac0368195024a21dc1e988b1214e) (q (ReplayFast.packedGroup 6 0x1dd64e587590f8d1d861db92df02a602343b0877509fe036c23894d7119a42923e3c5f70bf6329a3acc6e90a92272c34d85fb224a1d644e886c70dd2152c65891091d7515263748549210107ee45f81fb01b51e9e45f8496826b1b0c1a68135169a43ea2a4c7a7076e31642a447a78a92272c2fd87a7179a1f1c4f8854b0bf627c48848ad7213e32c609486f10be242f442585b30d4a50123d3c7a71962272c88485fb159932c64e5854504da17ec65889bf15df13ec09486cb27f6212c3fc8aee99631b8c9fd88550faa212c3fc86cb0bf613ec5778125025227e470f8c5da56e4f42577d12f0be11e9e2a487c721ba272a2a4c9cb0bee17ec65389cb0bf62f946589127221209b44e585fb15de272c2fd85492162212c3fc86e3225618dc2f585a518ba280427d81290f4e44be2d9851aa2571524655c9c107d2387a2a4cc5d0a9228023d3cc5d0f4e32aa893c9cb0bf632c437483bd011a09b414786e3221e4b7cb238ef31f3243f613686e302fe544c2d283e921fa17aa658c9cb0bf632c2707c1551c1d272e89389cb184e3b1c6445127a24e17e461389cb1d8e3212893cc271396449c7638bd4a24f272c892c4750dca4b7c136964721da14c4af485a52d7a531401c8bff010a0bdc24980610519448e2b5953ea23f02341de92df221e0a3c721803924c2124a88cc3b7066e107288bc8bf0b1906861fe827103421072888c6b70bd5068637182f505ee0682887c3592d5d272e4e58c27186e17e46318cb3176217e464285f9174e151487991009397272c61b50e7877231624e5cc2713962ec45be854b02c209b43718c3b1c3e0fa48804e1f86aa443c1f049ebaa0656924e5cc2725be27ac1db83e703ce0bd419b80db1c3e272c45f847325d2231ca684e1f984e0edc1f381e705ea4b7c19b80db221209b48738bd51c3e15b42aa92e9093e1284a8049eb984e27ac5b587c7137127ae8888a0f13d6151488083e927da27da888cc270dd20ef43e387591792151488083e92a251f1e1de81ed04da1b8c96f9647011a0674bf0828f026204ac4808b4d0072463498085eb04260c0c23988452462036c3e38586a21f45941d651098dc64e041a69103a5be3c8483a83b1219e09b446583a91cba0562879c3e927d9439e13686e303d60ee404697e1051e0cac87386b70d5616a48f1947b02620702873c3b9011a5f84192826d21ce43ca64ecc9d080d440685888550faa270487fc679080d43f631b89c09e370fe41db95129c2b41c412284650d860d5496f86e304da0ea470a8839169a498498043af869a0ebc78d8111075143ce37185eb21e64c0287dd30124c25a9a879c4730cdd43c67189672a1db09b4aee50e78dc609b4bf085eb064a199496f8291066e036a09ac24502693c6e47f970a949b293486e8f1aa1cb0f0cb3c834f211208dc12286c30f56434a86ec5fb1781434e3c69562a16b0a54ba350b38a0637aa526d0b31e362f148698a4d14a22a2455d4a4da1a62f148598f1b0ff642d452650d9909240bc42588290f52585498650d3977242cc3fd81f30786079c19b8bb7035a492285ac1f30e321b1c0f0858d07d213647f983071c1542ce3fd8bc517720cac7e0cff307d2078278dc7fb178a3f0478d90b12f022f7c834c3cd18b13c6e42587b716263c6c8349569156d42661e68ff0a1170d3c1e193129f832c4c5e286c70ff63f0455b834321760494834cbdf17aa07cc9e84fc18ff63c6e1a78bdf17aa583c0f98fc11d8e4f440ad8f1a912b0fa4874487b8c6e59f23fdd06917762f1458887fb10f617ec44a906b21622f942a28ec7179921ee0d686cd109a212c414906b16e22a7cac28a3921160fa443d83e309320a5415392a516dd422e4268849205e1cc4a50930d0c6e2db4b758b6ea0d7212481781ad2902157c47bd2cf0d764c2a450d0a715951fee4508b67109a21243df902f0d9a0fbca69948109862f6455988f727fa4484395966d2b861fec18a81c5250141a61a7904bac962eda81bc1ad069e4c2a80ec353203940ce19c91730d2d40c632d92ea9d9715ac76550258946187a80ec1ed03824fc48d29272a01f16242b58b78a013152c4e14ff38e3244e27f8c71926bd3f962b58e6c913718ec44d4fc198b239b41e2856b108131660f9929b18b239b20f0c1e127e91d665f9875918093ef6332866701b53da633293af099a4a3245ac8b525193d561e688649e730c7c19680da9e6f0334180808f05193cd60759178957b2af44c985491561293655a975b14993cce13393bc9e63057c0cc4f2faeb6291a793d5a912eb0cdc4ba41fb83f6163278dcbc91626272c0a183c31e4d006e00d90b49e27006c7b4409d80360272788c01b20953c3e00d8fe49d33006c74c4f0d803640c2784c01b211537be00d8dee9de7006c779424f8036093a77ac01b1ea92a1e00d8a869ddb006c7764a8d80362a326f9c01b1be53a2600d8e889d93006cbcc4c598036316241ec01b1079219600d88649d87006c8cb46538036194a3e6c01b0f990ece00d83b2847b006c11e424d8036093221dc01b08751e3600d878c9d83006c9604b4d80362d326f5c01b1bd51eae00d87aa8f97006c3e54e4980363fc227bc01b09ed391600d91029c87006c9a14e2b80365c120d1c01b0345381600d91ce9c03006cbbf4dff803659a26efc01b25892ab600d97e292f7) (ReplayFast.packedGroup 6 0x219414597e100a6240412983a90b52081487697b920ba478a03fc13504be01fc55a838b026a01fc2a4825f157e42c4424902f0ae218dc33086630e1a4a2a2b8c0870a921b8c13697171cba17b423d84a724ea04d412f807f15650e2e03f8135010e1a6c12f81778a96264a03fc135010e1a6c0bb807f0433152c4d7407f8a92021c34d813504321b8c13697171cba01fc2f6847b094e49d40bb854b138d01fe2a482190e2a4b7c330866300fe233c130c0db03e2163203fc549010e09b472e82190ae218dc38a81770dd601fc1f4870b10d21f5497c840880ff198c330826d0dc64b7c03f9763040a036c29c84ef20be499a10cc177026a021c34d89c882ef1524043813504da3974371971702ee086413085ed08f6129c93a8b6684c305dc10c8549010e04d41368e5d0dc65c5c5b38661094e49d210cc13516d105de1308759071615240438135216221543ea826d1e061dd40bb83e9080e0c1c34b83ff0b2d05de85888530ece1b8c1368f030bda086438a976302761614277906f03ae04a40bb47b387fe036a3bac6e304da021c2a4869b0bda11ec38a971725be3b0c34a8631043e27721c5c549010e09b42f6847b1cba1b8cb8b84a707151d662a48261010e09b472e86370cc2198c2b887330e1b157c38a92df0e1915c6712838ba4ea3092130c135177108662af85332dc5081635b852f260101fe1368e5d25be1aec480807f07164e0a0d2c0612b9d01fe331866125be036c761807f2fc104d62a4808704da11d429882610cc6152496f857101b5021e2a486e9040a1dd4043813504be2a7c55e8549010e1dd409a825f157e272c36381a50e2a09b410c87b309ce1a5c183858b03ae452210cc6e30c6e32aa09ac0870eea04d455885450a9206943ba821904da17b43d984e709a6536210cc549010e1dd409a8abf04321f1a043c7750a920814043968b0a9208143ba808716ea06941368759139709b42af87330c6e17b426987b28eb31b8c3ac85eb0bda1adc836855516cd1d662a4871525be1984331870d9d8211de27780da810f1dd43748759108215240d287750dd609b437192df077a443c3e383e92d421c3443487d5080e0c1cbf08081010e2d34b5393010bd611dc4ccc66301b51c3638a870b0e1a18dc2af85eb0bda16142d392088eb31dd42a481a50e2a1b8c13687590cc2139c2f585ed0d2e1adc83684d3060e15542c581d708d645223acc549034a1dd43ac87b30c6e4b7c33188d5133115ee2bd858a9333152438a89992d361cca3d9c26d0dc63c0c2f585ed0d561eca4ccc9d518762bbc5e847598eea1d624cbc5450a96265a465c21f1875217e197903a903f151442f47758a92069496f84e92d5609b413085e791aa4b8a130c66108e617b2102c26d0dc64b7c1db833910ca5cccbf0805304c2179c10297b915c6094a2f3c3b706725f84b99805304da1b8c96f910f0f8e021c5a683fd2b82036a130c053076e09b43719647011a0ebc102825284bf0ec470a42198c6e08620d2c26d0dc6152496f85e7034a0edc19c88652e665f8402982052212094a102c03306ae59ca0d2c205034a2da2102c1a5040a097c1d88ab484bf069470a8ab4840b06942f389e904da1b8c2a48205216221543ea825f1c3e0fa41c389c1080e18dc18385eb0bda1a5c35584c70f65097e2f389e9040a42c442a87d510961edc13685cb06ee3ed4033820b04be44a4a8983e9103e2704a568409080e4ecc26181c927523a72102c775194506960d285e70a9209841d8820511960fa4371826d2e2e27a457889c1295a18dc2af8add29a217ac35b8f78919709b43718e1e840b27a413686e325be387c1f483ff0eea270431b9601040a53423bac9e9140a2bbc63045e784da1b8c2a492df077a443c3e385e707fa0ce4bf080870102036c5a695c08bcf179c09a86e9178e15243e38ab50eea2da23e3c3bd04da1b8c96f918d2f963c0c26a866301b63b0c04397e0826b0ef413686e3221e4b7c09a47598a921d643bac3bd1b4e09b4371910f25be0fa440f8081169a5a9c980835524c11d661de826d0dc64b7c8c697cb1e06135433181e91d863f9a2f3c7590a9109862a487590bce27a413685cb0cea0ddc7da877505620cbc7eb82df04c241f418c477593d21dd22f3d1090a921d644f4964704da1b8c2e5867506ee4b7c46587c707d23ed46d389991fae5f8414582df010a0984480912907521eb40138e5f0d6e3e0c8f180ed0bcd266618384070fa62bc44cc8ad3101a430a465d1090a921d644f4964704da1b8c2e5867506ee4b7c7da8da70f8e0fa440f808512020ea40138e5f0b4a16a47c188cb1fae0a2c07682df04a60984158907e91970cbc0bf481f84da5f841478307044a32723e3c26d0dc6585cadb4759877a0234bb697e1065e0cec3ac86e306aa05fc47186291ed11dd687e8ba48eb30ef437192df2f96081623980da834b172c2a486750bfa2074875881f0eda09b41bb91090eb22bac09494f518b61b2c63d85f1217a08141a381ad04be06947ab475993fa172c2a486750bfa209439f881d21d653d413692df077a0234bf0828f060e08945cf8aeb011a0ef4b23826d0dc6172c1bb8c9d07d25d048c68e29243e24022a4c6e9139615243ac80830eea17ec2fb92df2a522844661854b0d8e32c457d8af5069a0ec4790836d20ea232c71d9275191d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d84a29862b0b3e39542bb819b01021b04371826d2b1e4f1cb78843318c249a471882810252152c775867d1dbd1d862bb819b0bf202043b0816113262f3c3788849205e30f46218c1d21e64c323b0c57702c20d7c040877500fe1b0437486e30b3a09b4ac781a1278e4cd4b53884109aa009c011843329c63c7404785c129ce37d4279870103fa16144e58bc48aef066c45889c300fe18acab385f925be1d842e38e8913be15dc60e49c380fe514c124862b2ace167c72a80810d824b7c371826d2b1e4f1c31b843318c22404b538dff1e1e447c08e83ad07d2279c4e08c249163066c2fc81851886066c2fc81850eea19a404088b10a8a277c61e83bd0c764002458c5f9181d1d862fc8bbc8aef053c0958f72830b02043ba807f030a0686ac786e304da4f1c26a8f1d25be3b848c68c0a830b01fcac786e304da4f1c26a8775266a4b7c06d82f71e3a2ee40c289c2833702043ba807f213e066ca298225034214a6094854b0be1068603f819b0c5602043ba92df0ec206842a28bcd13e214a42e341a18ec2066c040807f0c561dd496f81a10b8e278c294c08d03da2af20d0c07f28a608943ba909f13a2439c5b886f10be2215409287d50f8e2f620cdc1a103361dd461f8c4d0a9604a4acb90b10682212c4248829205e4ca462241a183360584040877500fe1b04371859d04da563c9e384d50aed066e0d080810ec21dd4334909f116231dc50e8cc30a8a13ec1de8c05011a4fec80088490b9a1ff40f685290276066a458c775116228062a28c12916322c43ba866913c631141de96c091631dd461f41a181021dd403f86c125be1b8c2ce826d2b1e4f1c99a84d501b63c7417b81a1030a15de1aa88b0830b563c371826d278e13542ce92df077a4634887828b07465f847708ca7030a10cc2e084f31fd5068603f958f05ee02043ba9029140209b41de83a32fc206140d08fe71745020603f8577193a02046ed86a51585316e1a692b88db317e403f8ab90d4b0ec412390708b630cac0f340818102152c04085b10bf2327403f85770eea316c62181290d8e42c4acb85f110961a9411287f90a36111c2e485c50e021adc2d086d91839020603f877518b615dc2d885f90102277a4fcc633271516c603f857701021dd42d8854b13c516c63ba807f18b615dc0408c9d19561b2466682250b623b1c4fc4ccd993a01fc2bb80810eea316c65589e30a9633326edd27529f2448a666c6c90de2212c3fc8129217a1a9428d84470b92171438086b70b4232c636c8c2099573b1c6474c9d8eea01fc62d8761179317e461447618eea30b22bbc6e50d824b7c31594531caa2bd4ab383551c8502060a983bd0dca01fc36092df0102092411c87612a5202349be819b0f1a3c4429e97ad08da24047768577271a23342de84968ec301fc04082390492054c3ba8c5b0d824b7c39783551e1902060a983bd0eea01fc36086e9010254a404687610f9a0a3c0cd871b04d23ca482d408182a60ef403f877518b61b9436092df193a1cbc2e295d1179202046559256993b01fc64e863302fd32ae48084331e2132760a9807f0b861dd43978c5b8dca1b0496f859d04da563c87693c71cba11ecb2c8c5b18c2329c3158c9d0cdd329e12482390071327617b95e1034a3cda630d2df18bb4f7cab382490071316e372826d278e11ecac792df077a595c7248f1d0492514a36cd2750db2129a605c59d0dc61b049e385eb08e622c208bc1172d252f260f684fe872f0e5c01348b18dc63c7401397628eeb01fc31787751162464c19d84e900da4b7c38a914b179213dc5b4c71516d245425e4c33b1bb6036a5b4c4d70b091f3604683bd05251dd65b487cd25be01fc31795671162171c01a801f1792167ca2992df12420ffc12f877501160a0c27b8696979301fc45892df0c5e2e962e38afb806a2bea5b4c07f116218bc96f85c7006a2bd457dce2318312bd6360859f2cb12bc62a28c0a8f9b22c403f862f25be171c00f95670f9a1b04371859d1e1e30623bad2df197e12540678774855f0abc178949695af4b7c47e8ddf0b812b4e32e93aa957b04ac80d42718dc6198c13885ea956b122413c93c6938f1b94b5d48b1a4b201fa434c36b2d8a1722432d5fb295d20f638b83e9081a55f44e0439d9e8e4b7cb6d85371d920e72397c5a11999117619c845c8a933b240ca407f8a92219403f8869138e573441e89e91876152443295cd10ca152438a807f0e5e0d3445890b110962124414902f13db30cc9948c348e5f27748588849205e212c414854910ca1c5403f8c33158e1cbc60d834127da4ca41f48c35295a157c43749e98a8a5da24e3c54910ca21a442f871500fe17dcae6883d1326271c458821e938f01fc434854910ca573441e8bcf0bee264c4e38ac893930d9c09287c6938f17dc65889de907b13a438a92df25c616142b7883d1d8618a434b967123524c824ccd7f923a5264e2a5854513d921a65dd807f0bee2ef2432cc2700fe17dc61447c798ba4fb23bad0c11be51d6602f845a8e1b0fe4b28469b83f24b8a2b8c1eb08490ebe0948af886531c5c31b86610cc6270419480db07d2564209ac13507510e3eb49910d092d0e2e96f89992db5097e27284ed01b508168b2944e826b0d341c7815902220dba043c545179101fe371854925be09b40438e5d0d3601fc1db8339075e) (ReplayFast.packedGroup 6 0x2df2481c903048a08dc58b4abb8a02540cac046618bda53e455d45e7ad56179c33084732aa92dbe0f992e28d3f0f1c34f46578cae2ccc1b9813716d71e344194b338d760d4c85c490386da0dd409b8902963b01bc1b94b1780de240c1b74affa5be17b434b826b04bd2aee2aa86b3222127362618ddc913f10043e2c34f20e24abc1ef474d85ea57fa256c25f0d2d04b637084ac810304b40408bbd0a5317e45e04081810204b403f8abb113e4964294874d12563c7c25e85f717e62dac32387c51ecd12f692c8beb097a273255dc07f156f18c4bfb823f065e408416c828d05160f1c9d9475f8d961b34599474d80fe2c4c2fb8b148a5304b46658bec810304b403f86e901021d345268abb04861d7c183832b0a5217e45fe8b71180a52ecab74529825a2aec3668bf717ea14a45b6475f8c661d7a3a6c081113e18c4096871525ce0cbc35797b50d2a139c3a6489fa4b204b45f085f717bd1d7e16c80af2d4514a65768bfa810305fc040889f0b1d020609685292f5e020455c85f715c62ada294c12d15fe2aec0bf85290bf21d7c5fe452995761ba49f4812502522f5c9e881ed0a512bfe096807f02fe087c38a8cc117da2c4c5f5875f8b2a1d7c9f44ae38c5e0cc255dc07f162a17e458c4a918cc2036a514ca790b15270e123865686531b1c385412d825a067c0968329048e0ca4096859d0d824b7caf093df0e021bae5dc95d1018e0d3c2ef9575035a434c0d8858d22fa1622194c32900fe270c51486eb15c62b2c5108a9f15222aec1888abf15db0fbc86293d326192b8e51486eb0652270c03f851517822c441a183630f6a40bc5b18bbf178a28e61f7930c9463136496e4a29955e04b451486cd2a6e55cc11281252bc2568c0d68bb6945301fc58849c3938615145dc8bb71fca2ed24e1caaf00fe2ee45db8bc5162207cc3639573116304949e8488fac7a51fa443d6f10bd90ca692c812d80fe1ba4526812d0652163e2a28bb4865328a461d812d138628a4194839d0c620ac433a807f16720cbc3788849205e2df47b394810c6e1a5438a8c9f12aa254c443432986521c5c2c7888f116128a65e2807f025a270c5148a310d8640dc9f88bd2946301fc588863116721bc45188f6720d618dc5e987152fb528c65b28a9f16de083627d820c9453270c0968a2906522f44600908b09f6164c9648abe945301fc1948b1c9387087c5dd492b878e1b0cb0881332039247657183c32ba5234e469808e916301fc6358abf13aa08245ab48878c9e20f204ec103013920f681388550faa3d9c26194e5218a072413147758d9a0d0c9a9475f8a1e4b22096c12d00fe1ba4526832f00fe1ba4526863125be2ee438a86950d3a198433184768b1f4b7c7aa439d80fe2c92194c63125be5b6c29b839d06661c5c331883d125504b6096832913aa1d7c25ec54b043d0ca60969009065201fc37492df043e43942c783e90ff601fc3ba88b11ece409c31b8855097a1f5420383070d2e05fc27384a724ea306a3bac775168d163e03f821f25be4394443947f21263974a2786e10b1e4b7c5d48f670c6e17ac0d487ab11fe031a2c7c07f110e51fc84982950dc2147446783ef1ece409ca7294ad0c6e193c326884b10aa07242f588290faa163c203860f01da026448e9576919f43a45ca4887a1d22cf22f8c0cd04d60882096c32925be0f1c361834f20e259e411b8245025a2d34869432986522afc2f886eb17e63004b028a548ebf328c7638c8a8be32afc61d807f110d0ca6194875f0be21f143748be700fe4b7c4e18a4d0e320fec84d88cf1cd917c63af8329043e2b1c03f821f216221243df83e9295a157c4e086370dc217c4ae1834304aa44dc2f5813b20cd1d7e3af8bdf113f3b1c5db475f80fe1ba44e191d714990ca644f83290f8a01fc3748a4d13860ce4514432980fe1ba4526889f0b96087c55b832900fe1b1c2f88343217a22c43af94e507de058c89b4a299fe605fa4e5c1f302fd0ca638b833925be3fcc21183290d2e40cc2629285183117c636389a5025217c459e8ec71461227e03f86e9149a227c5dd89c380fe1b1c4e18aaf13960ed41a182292a3e1574b108ee30f6a18dc2af813b0f7e201c7b549cb8d8e28e4b028b6e93872a4458b960514511d7e85888490f7e40bc42587b70a3a0d0ca9b83631162534ca40966d2122074c77b875f277122c60bf8ec717291dd67638b3c8ec30f9c0bf46d99d8e05fa2bbc66108f617b2294d43d13a10e5e02c805d038106862ce93c70866561a0cdcbc918590616149838d0519020655d85f9157101fe03f81a128a6091c0cd85290bf22b240c2854b00fe0684a29824702c2066c0408ad100fe514c1248e550b3e1b0496f86e304da563c2bb93c70c6e10cc4e0890107d20e5cbb141a180fe1a940cd85290bf2068457f81850a961b64554910107d24fb457046d98a5217e40cd81a115da1b6496f83b707ce079c1fe833701b622fc561856d25d106860cd807f0eea02040d08aae8a5301fc3528528830b06144e187610bf201fc0c29453048e066c56445779caa18ac2cf86c10dc609b49e38e31086631820c2c18500fe066c3b085f90aee1a944cd457780fe15dc0cd81850ec217e456447618eea278c3ba807f03362b342bbc3bd18b514a60cd87751599066e040807f0aee1d84a29822503362f3c294419b80fe)) (q (ReplayFast.packedGroup 6 0x234834859918ca2b545c5880718d5166e03f89e9133a27da2ccc08d03da4b7c23a86e12e464d54271919b2b622d3402f8bfc842b28244dc960b141d012e34f824d041a17ec50b804a824f0f340f5821480972bac4a98955193e54dc9f4804b0a1e049c964859b0b321c743c0823116670ac40bf4a17849a083459985fb186a41a42fd8a1696671a7c10685fb049a2774106824d0bf61dd456349f795e61dd4503469f8d3e093410685fb184d1a7e1da8081166a1a7c126820d0bf6020403f89e9133b11d4370899d0a9627da1b7cb33078642241b7824516d52cd6106824d0bf630d42fd80291486285e5be8c3b110f18ec7b343b598c209361da824d033e05fa096c351048e0dcc576859d0d8204b413390d2876b00a40cd824d810200a41da8b17033e01fc96f824d03da1a260ce812b0b8e1c0479e858909d6138c3449248849b093404083b500522c5c576819f0eea27644eb854527d2179e0928936849b020412683b500522c5c576819f0d9a265c37888490ffa2b0c4ca8ac1028613ec293855f2a0604e449b43b581020934366820d0bf20ed4834808d1592179c59a8b79184a201c60f45e7841a17e41268081159201fc0ce812527d2151460743b5849a08342fc8ac90eea277a126c081048e4b7c1a88373025e094432988fd088e377c2f38701024a093481a8a17041a1ba45a38267025a088c1da89b313060c4440f93d70abe16242c28965110d0ed636686f110961fe422386cd041a146c1da84fb16ee30443ff8c16968f08342fc8b470a96277a5a3c20d0bf22d1c7638c1c968f1b34378884b0ff217e45004895912a101a500c51b09f6303a126c23b060a23f4126420d97be01fc0148b2b041a02040468a01166a2d1a5fec05b03812d1e0148c20966b49d42b58beb25b92bbe5a386e108ea324496e469f83da1a7a54dc349277d2806106808100fe00a454d8acd033a049450093e8833b02340f69493033a2aee997961c95370204106807f026607b40dd932f26e5285e1238351078e0db24d5ccbb0bee330a106cbdf041a2ff44d549f18c8e3d9a4d5c029010201fc374908118421b8423a899d8ad62aea106cbfd005201fc5b48c37153626ac50b8a0b13e208344ce4a9b986e00a45fe8c5b16d201fc54d8b5315de2cd262dcc370052316a636c96f255a258261bc02917fa2da403f8b5f18da30dc4f14c6d805201fc5954c378052409c42487fd25be30dc6108c1309f6050c293855f10d6087a630c0290dd24202521c3c303ce0cac5214bfd80522ff46164bdf805230b258bc12d2bda2c5c5ef4c0b8e3239b484d856f09d622fc19289051fe52ff66058bfc98b71dd45664c0ba5be02041a882510bce1c041238373025e194c2278447024a302c62d854b0052278a62dc02900fe2d7c378884b0ff2146c27c8cb0981701fc0148b5f16d21bc442587f917ed0d4635c835106a623f4ad74bfd805201fc5668b2b00521dd44f14bf78a3613ec6094bf598ce17dc6364bedaf66282a5f0c46f09252f7e2ce86c125be1b8423a96352bd21bdc47e4ba58546088a433c71910cd2bb61248370900f0d0c31d8aed29a615741838863044a0a343e1880696e314042b5952a96d315142a589f08cc3466caf586e108ea198459b4b5980fe2d4c2fb8b58968f57b40968b17860219ba57fc32b21312ba62a28c669553283c4d283ef13712a461518f328cdf132c337438b8b663ff2014caa9005214dc318838b0d864b9c5484aa9871600a4845808109d20e2c548c07f124f40dc60c438b8052020403f86e90bc6198c1c584ed011658044dd93ac8cc70cbc318819f0486526c7038663204214dc246828c871700a42f1808110be0cbc318807f0dd24b7c1c585370d2e18dc4938663044a2ba45548a9095d35de48528f2525992a4603f8b5b15221bc2554c145035a135c8dd91a907c52a465a38a9115d23d9c55385f715512a46a788b46924f00a4197838b0d2e4b7cb558a908cc310dc85c438b8052020419792df09ca1984b6d838b0c6224148d4970707c606cc16a438b8cc20204272838b0051198657f80290dd201fc0408631065e1984331823509ca178c42f92df01b60a7c60c946d2c96249c0d6913f06ba11b4afb96291eb12bfe014808109ca2c5c2f1885f25be15e40a24663aea64084169466181021394014832f0cc211d496f80db0cc62bfa330c0810052217c27292df01b615e4331826b0cc2306258bc0810052217c60c45e3815e178a4ddc495092e11bc22d49a7904617f23afc6c90ebd179e96f89ba805300a431785e70102269c036c4e916d201b24ddc2471231269e014862f01024b7c5d240298bce02040148b7117be57345f040298bce020403f86e925be2fb40bf84e90e2a2fd458b89430b0a4b8c2af81d7134e26ec2fb89e90ade235476186972ce20bf4180947f07be00a4ba983d50d761ad41ae82530522008c71a49bba6e226ea5fac71521352d1e03f8b4697db0204ae685e7185217dc6134beba9f257dc2494be1942a17dc5a4c54b141d28562a58a14934f01fc2a589a69377152c4dd4b47969217dc5a34bd986ba2f625efcca90bee328a5ecc2472aea044c06341af835e588a5e8c35d1ee52f261a7932893fb152c4fe4ba38c5e1b0496345e781024b7c0bf84e90bcd2dc64658b1780fe02040bf84e916de087c10dcb250436) (q (ReplayFast.packedGroup 6 0xa40ec824704a20d041a893e31105094627d837304a20494097851b088e21e432941d993be0d7c81388510e5a00a49f1834106960d240ec8a0b06fe38cc06a8987052a0c1c11f936911f60f920ecd027109620a43668029207e55ac95684490896087c00cc2b1045a21d400c417b8d8605ec1828ae282f7277436188bb13b5019e0a1902710a61d9c428872d10361b342ca825908c20dfc719863901aa43442eb831500ce095c8a9829703b21e6426f817b0e7200fcc2246498c5e414a18cc319160e0c643248b648f3b1ae423c4649863226bc281c0290c910c6618c8b0888f3094448c431988f22c2c01486ed10a21cb440d884b10520c642818b8d171e165431c937701aa43442ea84b12df203c482c4503873a0c6458580290a062dfc12385af06be2c2c37688510e5a206c5c1879d1f3d140e5bf80290dda21243fe850302862e0c7198295081613ec293855f28da2e523cec59504b238cc31c80d521a2080c3ce80f1062e4fcc1174649828605747a44503805226fc20589b886f31ba428143198632217c1bc86490c5e192e36192e68c930c642748b7716fe26c40a18b0b00521bb4428881b08c22df40148b0b2ad640fc02686ed10a61d9c0ae8f45276a14640bc437980521ba41ea8da906f218bc97343798dd20f5401485d906f228f45c5975b154517664c889b92eb625f21bcc14302ba3caa18cc0290dd23ffc1ea8319048e18bc829845102ba3d241bc88e912310de60a189b6860b4dac182824e863300a458586ed109620445d08319088e4e145cf4319971200a43748fff07aa404458586ed10a2206c12c83190b2a192422f85d902ba3d241bc84fb27c519262498287050a46947ef8f9f22ee3ab218cc35f0cea0ac411f832f2fee3e7c7ef9021009a0c647e187ad04ae51ca230c5950c9211842ea42598b2a192c12c491d96625d6c5164915a6522fca467c5951c6618e406a82950bae0c1c168825514451bae06c86ea8d4b037c352472f8b3a1cba465d381125505169b1814490d74d8c43548998e2a3f1a2b4c4b50ad1169e07785a68b3303bc2cc406b8b5201aa44ac2f51f11223e38992a89073040c9234807806a388a3ffc0951d051f861cd8e7c827b019409e425d8da209722a1d6bf0a851eae01a8e3a8723038c1c8478185c62f2a375c0d3127d1a960249242816f072405b4569839215a234fc0ed2ffd1a264c98c6e8cc303d4ba64657a5be250a2d3c4b309b516660e481e28a6356a44b1450387aa3ffa23cc04b073b1ba41ea80291ffd02065668aa11526221c568404b81023994040819f047e031c97b834f0f56012c03785030d86177c097847920e2422c2328029206e2ce41ce844718363c5c60f439d88de1eac298839d088a1acc2f745318fc21ca4268954b0921140e0408465047e031c36192f7069e177c09787ab08f2056c845819f00521ba44208f49049a18c419793f105b240dc9d981b71c9e3e3c0b489f488f3434c5488dea876b103c7ff43a581f2036a1cec26704fe2f840374353a3821d62130c4cb01b5086e46a81ba841b19bc24a40818102091c9ef87010b3a56bc36192f70dd6020412395db069e40d406392f727be1a94380859d2b5e113c0bf806f04ce088c154820d0bda121c2398260841b19bc5ff930b0362162a0edc8411ffd049eb5f891481034424b098081123a020436180290dd205fc09381db09d2210410688bb164a30340a189dc83b71c5401481db119622ec10d412782fe02041a781272095076e37489b3103e268c2c283ef1c19049e23a84e90cc2123a040d61306a6049c2e58081148a00a45af8b690dda212c4148c6d10aa1f5442487bf043e32ec65a8b531756282c6338f6729ca0fbc86281430c9a25340ed90a315360df209ac5931e2e1434393408181024bdc1e186e10269020637480811499049e093938106a6049a1b7d63125ee20e21a9c34d0dc6440a093c127049b1ba45264135920600dc23c836e824f049c1269381069a1b8c1d8826d026a0e92126c34d0dc60ec413683a50752591c0aa85311e3a034c41c41418b1a103a093c14107864bdc521890306a609340468133024d09361e180290dd209347ff435388de169c01a86e1073a53ec28195b109ae56020a0c141011a04cc1e396110d720d4c79884750739050601486e901022ce40a089a3043e2d5c5868a332a1e2d420a0c1411306087c5428a81110e29020a0c029076a27bc10f86ed196e2ea442a831102810ed601483b5043e1bb442a87d50b32529c443859b87d2233a2cccbaf062222546454081869e4bdc23a8081048a423c44781a9212625b21dac6e913661ffc40f439d8dc2280cb91424da5ee103c23a86e12bd20dba106c34f1ffe3d2444c932f2c5904b617a8290810311d437095e90cad012e1338ba4805301fc10685f900962c9c0408029073a04b41268aef00fe07b496f819f0d1104b610685f9009601fc59383b500fe04b4106804b16422ca454989a102522cbcacb863b068259544e043b58102012c126802900fe1ba458b89a2825b01fc025820d0bf22c9c96f807f0102012c12683b50b3a091c1a8812d2b5e111c1b9812516721bc442587f90a3613ec58f43b58dd204b44d1439d80fe012c591424d809608342fd839c8097093410685fb184e012c34f824d0d9a08342fc85fb005202042a2859b076a) (ReplayFast.packedGroup 6 0x70409391a5078e064a0cec12702fd05de95683c1254a0ba439141278032399403340818a8a2ac2033c08100ce151456040818d9a00a4377884b0f6e429c28a80678032049c0bb8067010205e6ae6925880cf05dc00c81ed024e1b3403380290dde212c3db8161214e04940ce9259045a0c144438a670d9a1bbc42487bf06860e0c42a87d510a21cb442587a125ea5054b038311204603bc31f863d02f21caa182d3d1184108b636686ef10961edc853812510aa1f54424902f05623e440cf822d110e47aa116c22d189903560cf8c2d18520354a868efc82ef05dc0338c2d110e30c206acc2901aa30b20bbc1771589098e121862f0bc65a8a0bbc12700524484112969124b2306440396852bb21adcb5f88fc824f0064014812702ee098c2a28ad484c71b349cb41778d9a1bbc42587b702ee429ca7a8125033a021a093c12704ae006455795cd0101049e12b86cd00521bbc42587b7214e0494093801903da4f4460d4257984e00a40938ac482f70324068833e80cf00645bd8067033a2d8a033c12502661b3401486ef10961edc8538aa08033019c00c817b0a9626a20bdc01902f61b3401489bd0dde21543ea8849205e22144448a1907de534ca4084c3218a4af407682e30392438a00cc01902f6268200cc17b0032095c0bf8ec713b1095e0bd806704a315144eb42159d8e2de20bbc6cd0dde212c3db8257214d0066366802902ee09443778849205e05ec00c8319060a274451c89d480330dcc0bb801904c6093200cc37302f61b3401486ef109240bc033817710be006410a8a0a80331b34377884b10520d7c2c992ad1e2e410402684490a16210c1a5834900310dce0bd89da86330c1492c41778d9a019c01482510dde2124817817b0632265c0bb899f2902534c2af86370c8e2fbc4cd43198052019c36686ef10961edc14bc515214d095e28b8f1684a305ec03386e9136626dc76389b482f7152c033417987da438a09ec907315a5cd206bc807035a5692033c0d71652035c0338029073a012c128813d02f633244258851109220a4396902f1d8e05e45178b4304ae581a0bdc13d00ce0e74128804b01ae05ec0148cc916b63b1c5a18b3d21b22d1209ec39d04a2098c06b813d06a1098e36193f084af2d0c31c8b3e84a3035c591422f8c765444a539595219219fa107c4290f2504f612396850b4218bcab3905304a25b1406340d781ae0e7481b8c1e81af035c366806700521bb4428872d041e0e74025817b027a221c0bf8ec714ee0dfc649413d80ce035c09e820f073a012c0bd817f1d8e326c4f88c8e845b52047b389f129ca4314326864f0392248c4b48262841f00a436686ed109240bc425882901ae019c1ce804b02f605fc0bcc34f1d8e2e5c9948b9c827b035c317839d048e5a1435c864b21aa11e206bc6cd00520e7402580d70dda212c4248829205e05e45d38bc9175d035e10f839d0096035c09e8179987627c461940d7827a019c014837900960de409386cd2ad640fc2c9902710a20ac428e8179065e18c406b96dd178a191c5de417982f2310c4438c3e82f3409c428872d10361b344f88c4d009a18e471990d10baa080c12b8e6a824f409c42486cd024d04f609e817900962e9c01486cd0dda21248178baf0c8e166c6fc417980521b34376884b0f6e26e4b138aa6827b0e74025802916c61b3409e80d78dda40fc06b956a827b2e0c2058b7e824f0d0c09a40d7909620a4428823f065e5fdc318829520425b74952828b051a18dc215947709163f0cb72901480cf035c0338b2881af019c608839d01ae00a427d824725ee031c2ef8125025e57f432940d780ce035c093821f18c9049e03380d70a06087c50440d780ce304403389e100ce0e7402580290ebe1bb427d88490ffa050c293855f10d6307a033c31901ae019c1ce804b024e05e492c813c82f3049c014839d00961d7c376884b1052019c06b8633156e2c5458c80d52b660c1c14a97be824f0e74025806701ae093455b821f1625019e06b8319024e0e740258179204e2144396802900ce2f041bf8bbc80cf293c4bf8a4900ce29420bcc39d02f2091c0258127204e214440d884b0ff21b3406b8633041e170c35c85a110d24bca0bdc24702f5083e123802906ea4bec092844717ee233c500417ba6d618cc3ce85c282f3049c06b824c824f035c92c8127073a012c81380d7109240bc4258829069e087c48a84bc824f0e7402597f7052a18c4813884b1052192c61485950c16191c61840d7824e0c641ce804b02f6035c09ec0290ebe1bb4428872d165628ac1bf8b2681af0e7409383190052012c0bd83050ebe1bb4428872d1036212c1af822d09f623245959391164a2c9c06b8e3321a2210cab584490896118410793b50a32268442a87d510a61d9c84a813d02f108b63af86ed10a21cb440d884b052e2cc2093c02902f60e74025822d024e0d42116c75f06be0ac411f832f2fee40847cf8fc31fbe080416f825b0f161e0c117822d089655aa179c2f304e50d4610f8b24852f20a481f85932ad6112c6098c0f06fe38cc31c937704061754b7c8257845a1e1c3f24251a5ee2f642e3417b82f60e72093c62f048e1924b4284510d6e049c48c417b82f6012c813884b109240bc4148c0f069e4ca460b41d985b202b406d417b86320e74025850302f613ec813884b0ff2)))) (q (q (ReplayFast.packedGroup 6 0x3bfa222c10524c657fc19f443d87de32f21f6cf3905190e8e13387f486f34bdc2d2823f28461fe49594375851a03042f642578a160e8c6fb4217820e0f2425e415b8b5a21b410b809f06fd041e1e186c310f2041c38f93f1113e574c971834f20e20c9c066823711960dd42f84107869e4c4c8388107078621e437e8019046e04b63f48c22820f0d3c36192f7120621e40ad86fd020e04b437391c1274649841e190712cf231cc122931304ae0f7c15588bf091d095e9a391bb21ee189a096d071048e21e40ad86fd0786041c1a7823713f659e498a91b318e64c4c97b89032c9611b43a7930b036a221c37e8225025a022c14180db05560f7c1f482570fca1e74331936484af42047ff8f8502d63caa096c885055604b41ef415b820e0d3c8389679262a46cc1e1887918e6091c989815b113e03341ba8b010106182c230415b869e59e498a91b3078621e463992f7120621d40ad837907da1c4412b85bb268e3c14279857a82b759e40979071048a4bdc4368903020e0d3c1e1887918e6091c1f483df06f20fb438894df0c2a056c99684830b15056e229871102b50fb61a7931520e2091c08383ec86f341c408383c310f2091c1128f630ba9095e1ba83792d9a28a20add3610889041e43c83c31106095c97b834f20e259e44819313262a4ae40ad8c73020e006444f80cd04d610f42f6846f1082325c10f8381141910f606c8f1d2a59041e43c825725ee240c08388751845041e97b8903078621e41a7967920e24ae498a82571106041c21e879908de1fea3cccc730bda09e40ad963d0b7510f6083834f25724c5497b89032cf221e412b888307861b0c3cc843d24cd1e660ad87fb0cca199c46a963d0b76022c7de45bb87c206d44444107869e4ae443c825707861fec1a783e907be0aacb3c83e103620f0c98a887904ae220c3cc8b3925ee240c43a815b20e2089495c846f117e041c2f6827904ea1244223889b0b76278c2fd8e8d137116ee376884b102216ec60d4107a5ee0d3c1f483e107be0aac43c88bf120659e40d881b507864c5412b88830f322ce443a92b90c6e3ef40458107060e228437888510e5a278ca608c1a914359e40ad889b8c1630842fd8c1a911338dc7bd8f232e563a6a443c0191845221645f849484af1c4412b48838d864bdc1a790712cf2240c122812f216521e697b834f12064c4c0bf8c1910eb06b428384a30ab5189e313886987b606f23b3cf7729721d9c656485381fe13d240cc4d70af118660208f348c2303340678670842f19a443686190c22034410b478785ee0cfa2eac7870ba91ff6188971c8ff30cb47de42f385260bcc14747e59436284c50f8a0c8f3b26244c589872236263a3ccc9b313460fbc40f475f8ebe33123c9c5f514351e2e2d586492c8517c614885f113f51e1e3fd8b7316360fbc60347678c8232923afc9ab0bf217ec65945df8bbe31fa324cfbd0bd90f0e1e18c590c911c8e0ba8f848cc7188c5f6465381b622fc23984948c930f0c32496788c9f4d64786464d80fe30ba10bc5ab06fe085c338464b8a962812324d72925ee091411b864918323a64adf46278b56189a324d729047e4bdc11b806f048a1e340bf8c190946402a31fc08b052118f64fe913513fd188e2fd85f91909182e71e8f8502d23caa2f1c4f51375177e63e85f518f50dd664b808f00a20dd22eac24d18062fe4603911b17e1166e2d586b7138e21b2293ce610e7a1ec418e8e791c31146e26484f28a173adc0b781691d89137e2d284de8a0718a434e44dfa96a42cc01c4379af720de225ec24d17850e8e7108e10864745941d1429786460a5a23ccfb502da3c1a230c24d13a5102e20585cf0ba23fda205cfaf0b9a3eea1f6c8411df50f2e0188620840b22bc102439d86fe415401885ab042d0dfe3108623014221b21bcc18b06e90dce16383e486a30384870434b9f263a3c15b8fa085830b04acf4323a8860c8a1a4c4c90b110c8ea5d8c04863321142c54305820613d2174cff71f7617448024297a882300212bc6db07921be210ac6e502a63b2a0bcc8190ddd03560d6900b1e863a64033c8d50f21006600c8067165100660338257003205e406a8b2103da15ac93a8f8b25ba1624afb87010b8105e606a825700ce00640148b091642201c10a8179163e2cac51585450622544459742158c663e942e38b10833b18ec0ce959481ab006412b82151cca035210ac21500ce2c9210ac06704ae08547638b20842b095c033801900520a5c10a884b10224e142898350852f164c0f68b1f16421b2c27d86ef1622212c42895cd108606b4595834107ca06f459782c91135095e0338b22842b1bbc365891d1529019e0338019042a1b3401486ef10961edc12b83cb1f21098e0d6844284af049409988a0842b019c61541d9813e026c16b40d583da04cc0e080c700b243dc06693472239019e0ec80d500ce1b3401482150dde21248178ec7184a582c610421581aa085403341d981aa1c5403380190d9a00a40f685890abe15ac0ec86ef109240bca408c24845b18c404f809b2d0e0b520ecc1ed0e2a403a0cec55f146219fa06ac17f0032399406a80290d9a1bbc42587b7052e2b1206ac17f003239945628257033a00a489082250c6603520cec6e90cc6098a0c9d22f06460762093c54514d5019e033819d003207b409981bb265e) (q (ReplayFast.packedGroup 6 0x4ca45df42ed835a110c1f282ed054617248558e98848b0dd41dc945300da08645e786ef10a21cb41d8842500960d5412285dc8763174cb4582972c0e4dfa122c355100e4fb40d687e907fe48c401095d12956424c8e98139077a07b41224219884a1b94036945307720dd41aa934b043218cc2cd8297076a0bb435b85a10a86271c1d883a91bbe02bca4f958a876b18cc036945307720dd436086e92382495cb6280af05b20ed418389cf0762551c1d4459b9d8e086421286e527960ee403683750de621543ea94530c6629b421283550cd21b048e092572d8a02bc85582d705b207041ed830703ae1604806969884333b1c1dc842506aa01b4a2983750b36177410c85430b89177661286f3109240bc4258829183a4ca460f459b80da514c763842506aa1b941dc83750d82470492b96c500b607040eb81ed0b3608664e7821907620ea4af893948b371bcc425884910aa20a481787d518422de460e8c25282a4ca4530406da8a618bc036925886930d242c6450b8b3e18ac3128ad314ad13fe1de8ffe87730ee421284ff06565b547ee823b07f210fa27fc42507f2514c21283b70ec1105694d88bf0db9055637281548773166c28592590a36514c21283750dd22f945f18be7178e2fa427f83b903d609f4b2b84152e11146e36e851b1cd9142e2cd842506ea1ba42858be707f25c32285cff31cda142c1f4855f27ea0ea22cdd25928a6166c183842506ea2ec42ee45e383e649222eecc2d18565444618451b820a146a2eac35507f24c8c84981548b93156cada85568b770d5c641459ba8a6172492c859b06ea16ec21683e9185a30aca538c308b7716ec2e4c3b7084916ee14996a300aa17222cdc425076e079a2bdcc21184a530c60e454382a61cba285c3b91fe113fe5f38bc703d60ee427f42518a96094221fc451089e2482212c43f1832142ca298019087e18cca5881ad084a110c17690ab08aa10dc2a1450b887e1196a29817e887f10fc31986c12716391c00c443fa8a600640f9871907120dd421f8c21184a5c2460f443fa8a610fc00c4461a71606b443a90ab151910fe0bf81f3035a06f43c880b10db9109640396b1035a110c1768451089e23f41e4c7712eb10f1eb848abe878b1b844bb43c3a7fe309427d938d182d0ed638281c103da1c6a1d8c54b13a10ea62a589d486eb514c014436d815a53321a6c5a511690c8e3c791d2826704cc0f583c525e2109491a81c0832718c40c942378d6e187a096c48f0926131442941079caa00a2025c375020e012c1ba834f262641c411b812d06ea012c2858c22848f31d465f4245837a46941668288820f1bec08340c78f2e1a4a025c04b08ca031a060c0390f1a044429e404b8096091c867804b048e0f0ca29801880970dd41b680c10096041c0edc6e304da5c5a060c1db018e0dd4060836d0dca3d6c1ff834d2ba605fc38a85970b19076e06080c7069a0dd48389679211e044c112836d00fe1ba49c095d302fe0f2438a83ff0b2e05045e786ed10962124414902f078e1bb44258811207e4c6c61e415586460f82060c375018e11841da81552c2601fc37481db06ea031c23083b502aa59e4b09836d0c5201fc37483b1046e18a414180c10eb2466c71585ab0c3e19743468cbe81830a0c31483c30926125c8ef90c1087e030430f4155848a08dc1a686c30dca193c1d485ab02aa4bdc47f43b588c209d406382692c26091411b836d0c5201fc1a683750dd21b0c97b9679076a193c436811307ca425c34b825f0b350ed60ed83b1a3260ed21bfc4f70c410dbe1bf809f10da409401c436d818e0d341ba86c306da1b8c136804b0b4a38c49c0836f21e10db606383c306ea0ec4b09857b0b760d341b682250c7a376c60d9135183915ee86d857a8ba715145e645bb8762031c1a6837507861b0c97b9071044a08dc12296130af6193c2d589028af71ba440f89e9136629a45b487fd0d11142e97b88751205137e2a28b9288c3433c06343c9869a1f141349170878f27b461d43b1818e0dd403f8ffe87471904b03437996a617e45a743758762031a1b4c16b0811085e32d82058b4a577a063c3c3069e592c1e180c700320da2063c3c30d86031c31492e7124d031e06383c3042d031e2e983c3020e0f24063834f0032592c61140c7878640dc06383c304090da608383c91845031e063836907860de41ba8c2486f3188c64785f719110dd65ad86ef10aa1f54424902f18422c845bc90c527fa0c4452f4369869e0f0c11fc23f054e508c18f955a818f0f0c06382178032081608383c9206e308a09bc5930e11031e1bc8137018e0914083821725ee24dc14289bb040a199c28542058d860f0c0838217026e4bdc0638237048a0a144dd83c7069e137c10282770bda0da423784730bc64d1c490436989c6031c97b85a50bda11bc47f8bd11c960aac45f4137842e04dcbec810706d20dac230806f08de0dd4045827f0c910dd610b81372fb2041c1b4836b08c201bc23786c30c5a16942498437086a187c33285dd07d904de09b810706d20dac10b92f7074601bc43a837504fe09ac4dd850b917e30621bac21725ee041c1b58369074601bc23781370d86169486983c3079217bc359857b0a160dd22bdc46f0b4a17bc35983a321a626ec285c08b0f150e8e2d283a2897b09ac45f448396d22e42230c5a504ce) (ReplayFast.packedGroup 6 0x15521acc6e506b1193e36788268c93132c42c463d8c564e2a319c25f0b5518c636f86f90e024dec9ef859d0d7e09b49e38e310866329a1ced67f073916ae31484f70d250dfe1aa832f0c623e3496c82a7015a16ac1bf462786aa4ac496c83ff0b560aa419686828b5716ac0d4886d1de602bc30b45d5aa5e1b942ea435986b25ada255d3a30955184e58185f515f9178e1aa92b08b531bec617457b958a08a452d45718c221e1a29bc0372d4d14c602e82528a371b1ca8344f1854a0e0a26fc3f928b511de00f81ab0256474a06bc04b01ad0e0ea8183b881af137c06b84770b5e137c0f9871925be093473686dd099213ac482838289bf035c01492df09be13c4b6d85a909ed137e06b80290bee4b7c278871723ae18a419c92eb0b36140c32f89ff04be137a278c0d70bf630b226fca4f162a54e455c43b1835204ac0dd438392ea108a199c1112b4908be2a589da83ef0f342b840d781ae30c419981f701ae0ec4117884d10960cac2d7854b13b60f340f5857b044a093497281250c250bb67de96ea845f0ec4199832b01ae07dc42688490f7e40bc42588110d8e0ac42018b2306860e0c616822f0c5a5f7c17682a709be0f4611283e907a216da117c84d109240bc428872d123608bc61544df909a212c408862d05da0a9cb6b82252bea520c7de8c288763035c562433381ae0cca00dc1ad259e1e4400d4333958a5d6c52d42658a6224820d2ced12af6453206bc1f7034a0cac7f983e915fe07cc1fd8e6d0abe4fd413280d71849099694d862d2bf20a9c35595f50551088e8a794250375078627986dc834b07841e181f92536099411183e71fe60a1c19b83250bc606b40d488bf09be4ba426984912d260692111d29b07d20fec11193f483c307dc28d8ff307d2078413241f789e216bc1d8822d0c620ccc38b85372db618dc313884d0e6221441f481f72dba5c1c4b2896b13021bd46464627965e1b3462496dd2eb916a631882a72be913c62d783b1045a0ccc38b85a909e2140cb6d86370cbe19241f48731186113c631883330e2e0a9cafa84f08b53475c31883330e2e07cc7f993f10d5639c42d494b1015a5a522d4c5a901b50ec61d8863d15a2299c319936d0c4d18f61d8864f16de1974591863d158919765658a8914f5193e1d8817f0762475c32783a9043d193e19c8fc0876318a438b833907624bac34e86370cbe19241f4873104cb09945684649ab52097a1d8d1d70672166c5ad83b10c9218a438b81f7183119267f9887b0c910ec61d883a92931192631492e70d563fcc310889907b6178a2e4c2250b9114c615685308c7b1b3471685191e2d18cebad8a8a8c4f5d6c51b46239236245c3ab460b854e5bac333955a8be34c6c75c880e8bbb18a4a9245d3893205da2e4d2b1216e508a2ddc3e9060e1caa2d4c62905f60dfa1bcc07f06f1166e31490308af719ac5dc454384da593a0fcc1f9079a023491144778e320ce4014850309ce18a4975865f25be11da22ac30108a9096636b8258829f1c540a745058b5216ea26fc40d1e4d12ee0e784ba88ab135477442ef85de2732222c0ef2af10f0e94d8c0a87734d8c43943b5819e3bd21d9c3571d110ec655f865914a90c860848de285db18b4a1186172962026c05782ed120a3f4c35c886d03524b62097c035025e0eca176c88b2dae134419042a98c5a0a9c9598fbd07950996bad8a66844722fc4464219af9a118a0fbc1ad2a321c142af86af25a64fd2044c4eb011207da0d2ce6d2d3a29e4937414f89d25eda036c06d033e049e212806d0dc6576c2ce83b928a6049caf0826d2b1e17bc99a84890f0e0a32093d453084a01b437195db077209b4af0958f0342397499a84550f0e0692036c06d029e0ee437481270e3629b2093c06d024e514c0a7922f15f6093a0a7c06d08c9049e1dc86e900da496438d945314da05fa091c393052501b6025812300da4d240a7821928a610941aa82ed13ce4d24b6a86330d821c14228824f006606a428296592d7a10fc3e584710f661604a4e406d82465b540369453084a08647d281ed06ea11441118ddf100e2af424692dd0abe049a111d7550245049e6128c1d298e3082091c06d28a6053c10c83b9084a0dd4374934b0246049c13283550d821b942e286b71e9606a46ef8085092e1e9c22282690519049e0f69529024e2f3c2af86ef25ba214426c84e30e5a55746128c1d1842190433f412380da514c0a783b906ea1ba4091822304cb27bc5b489b314d257c440f4223843211441dc934b084a0d54a2986c10dca088c35b8ddf03523d2a111c4250dca048c10c8451089e0ee49a5835500961b044bb96592d26568c2e382650e02088c15483db222e3b34a1583ac8247086422883b9269601b40a7842506ea07b40918ddf2a52049c2af8f150b11049e5e786ef109621248178127184a3074a5f8c20824f1e841aa93ed035a0fa41f281bd27ea0a5405184df024e0af4626414f8432514c1dc842500960dd41d896d500da514c212835507724d2c1ba804b04320ec4176824f006610fc1f4857a82470d540d4812b029e40e409143b1a6960d5436085dd100e4fb40d687e907d20ffc22183e5004222fc49b812502724b7479e855f295652b422383c2848b03948224219a8a60914212835507724d2c176837504322f3c3778849205e212c4148c1d184a))) (q (ReplayFast.packedGroup 6 0x96461793110c5605fa12ccc2704b24c446174259985e04dc1148c19048218a461681ad0e2a0fa4618911b26de30a2120cb33026f04dc52d8c3104825f14616872518561c4c5368c270b264dbc44783cf065630a41f485f50be2193c1128255051509066178c192f3e035c5918c2700da012c7238225158a00a48904137826e296c1208c2f183209641508849205e4fb41278c3107d230ac36393f5261a157c61692cf28de21ac3d342a1985e21346184259983204dc6178a5b0032093e0d690a8848330bc120868d184d090601492df0bee17ec6148c2d1772196cb44832f054212b211ac07f27e904de52d8c190fc630b411a8c2b026e30a42ca86fb1646012c56283431862201c3b396b11772093c61387e50bea157c1208815103620b439690cd280209643048a3b21a21a042598e6f0fda03c42b1862284831b4c35384f9259d04de0cf82350df604dc12044438bd617bc26a9490826f06b447b82950abe30ac6138c2d164604dc61842418db608d437d81ad28da0f8c2218f050af256c4a7c90ca846b1bec3168e4704821b6c2d28f69046a0a9c31086252376509c1f14235ad6208d479c84f08483012c3fa87f909e208d61208235070513c631682d923ba02bc27847f9ad62012c18387f909f2309c6168b23158a30c461486d3068619042c885f524411fe62aa84a11e711fd62af87e5984e30b45918ac5186230a436983430b2217d4a5f88611022210c28690068fc75f1452d47cb844a0dd2285c3112aad0eae48083aa86e7142c72a412f84960d3c0d4968306e604ba3e2c701015a5e14bfd47a7b06251b231ec6c10c791e761db9318879719a4180902107951b5e36b86cf16c1184ea5e8abe8a07147c281458b82ae1fba2a6c05b013641242468b050256114c6ef97568a0739643f188010a9913d6215849b2c4a029a267c4c901b510863098af683d71ba403f80d707a902d61e68337067202d426481eb07ce13d20f5c8c52536140a05ac0b50b1607ac1e68337064a0ce470e8f81011a2f047c2867708423e1a05ac58b079a02d426787c51c71133e05a84cf013207ac1e68337064a0ce4046827d05062f043ce931f0b96052c3d38fe31fde3ebc7cd81c7096203bcbe4414ba872052a3cec3cd0f3a1f162698fd112e91e9e26983e715591e767f78ff50cee3fda05ac4cf0b160f3419b8325067210c421080b508be1e7413e828308163e747dc96e520091e7671f85cd1c7902d62678161080658e43f1877d016910860f58421118e026c0a54421a63e07ac2108bff0e021e369148fbc899f1e3426783cd1fda134c3ccd2df12e91e36267840302c202d43bf87f7079a169c7fc458b83d60f340b084030b16457c39d877d016a0f340f584cf1efe05841e681eb0b16457c39b87431d661e343cc84d712ea026c743479983d60f347c3478d82c20f340f5858b22be1cdc3a18eb30f1a3df474384d3013625d23c6c16122be1cd43ee81eb079a10c49998f848e4719dc26e458b81ce03ac7c044cf8142133c4ba457580ea05fa281c0d309e90e9e0d184d70b1508be21d8e450b0901d61fc83b707ce54540d4979f06aa211c1dd870d076e3c6c0259323055a5e541fc822f0842446420e8701060e1e343cc879d00ea2f3c2ba8fe9200631fc56e8c7b18a65d6c28140758e1a5e541aa9323055a3c6c1db951503520fe41179119083a1084380840307761e3496d83a702aa566c13a8e3d1fd23e147ce8041038e1c8c03a479d8b8e2f4a3ccc3bb2f3e3202391c7231ffd1e363c68e5521011e3603f926f0382017c5e18ad7210108bebcf83bb190207ac1db807f045e3ffa3c5cc41189652fc62741ef83de036a26fc01f2d0905561fc835502aa137a065c10b01951c561f183e10c2a5f7237cc6db0df117c632385f08e0f089489046938c7e4482346c24300d91a2e03f8a888d071b8c360835524ad18fe112806c8b5700a4aa345038e0e29fa1c3c38707a913be377884d0d922fea276c2df2805139e0e081bd022644321eecab526f5016606b801880a7320406b8c7a803f01643c5805300c2007cb9080590a050e5e27285aa818f012c56240598d8218bc973801f0426027c0bf8e5500b213b427288e7087d016600f817f1caa084c04f843f02fe007c317809f0426395447e82fb07b6016472a88fd0b3e18bc3609309258e0c8c345962f237613dc0ee839f0c7d016634986970e2e48d419181bd025620d200fc01f07ba1c54660878b0046017402c839725de07c406392ef0e2a33040258bdb00522abc7978c1a818f1c5404f86290e3e031c27b92b487bb496428142af8f1e1e2a063c6290c36031a00fd58d0d7e1e2c00f802300a6017402c9531055e4bbc28184ef09ce5a740e0933d037e075c0f688e708fa057c1ee86832b72560c590937107de3c2c34689c48a071e2c02c805d25de3062157c70f04260abc281828123451e2e109804b04a51e1e114804b15391d8623a86e110651d5e01486ee859f4454167857c8e9f5a84603472f807e45e2384c0f1234e431a37ad2010645184630881fc8dcf37d475886e71c2605c46fe46e79d6237946f446dfa7465402346ce411be205cc0b38e088d0722ecb258bd4851314c4144467182522b62335c4cb0ce119361db8c59076e0eec207864d1ffd198e42285f2897f3ebc25f8fb68cbf01fc398465d8942) (q (ReplayFast.packedGroup 6 0x476c0e181f486a302247b7821920e61cec8b042198a3a086400040898a3a000406780cd11b23a3c731873521ea0224783821987ae07d61ec8f52811300041cd811b229a07d49a3407d8a3a085c7d980cf019a03247d5807d1d1e02247b780fb11e238a47d382e11f6a08640e681d11ea63c1c2998faf0642398c39a87dd06ca5be421381211f610c860b981b11dad0866714803d012603748b640899f56075c1508e2901fa015420e8fb5054238a407e8fa7080a0b840e3807d1d1e024c28e8001042e3ecc064808902c205c40b58ed71e0e14cc8d98faf120201a421382188113024c1a888eb11be022443842a1838e01f4747803d1f6a09069f080b78e761df48c3407d842e3ecc07980f701ea38a47d38f6f080a071c03e8fb48003000403bc3211d1d000605b8e291f6a000410b8fb300ee3eb4120816108f205cca0f8ed724ca3eba120c0771f5a032406780cd04823dbc4788fa7016e38a410b8fb31cc6213c39a873f05620ae415a87d70fee3e4c7d091bd255e3eec302861b30863ec203bc0c9019e03341208f6f11e23e9c05b8e29042e3ecc03b8e63109e1cfc15882b9056a1fdc7c98fa1237a4abc7dd861b054212c47d840778192033c00080cd04823dbc47880b71c523ed410b8fb31ad2058423c81731dae00ac08885350a5a47046f78076848302dc714803d1f6a4f8439b874304810cbe10b94871f6502de0798e8f042e3ecc1978fad01fa3e9c06e94870e961fdc05b84e0865f0cbc7d780fd1f4e000410b8fb3019e35a421984892cde11f42958fb924ce19f434b8bc0865f085c7d984b301f63dbc0798e8f1f6a169c3f987f122261d0ca088ed704b20024231851d0a463c1c0c0802a84b303cc747824181ba029a03bcfa71f2601dc0cdd145236102ae25b872280033edc0008faf06423a3c0558f6f001703ec00540ab812601a410b8fb3096a03740e480ab088a1d440cd8e2901fa3e9c05bc67d1f7102ae05b82171f6612d41208e2901fa3e9c16e8fa104b21fc43f5874301563ec4218849a81570374066861b23623e4c95782b10155090610b8fb3096a0374a0e819b807a1ce412040b79f760cbc7d380fd1c5204047b78069042e3ecc05b83bf10b61fcc3f78739072a200c73186510ad205843d7816f0a3a066a1dfc32f1f4e04047b781c901fa38a410b8fb3096a190c3228395100a159a1cad1130e7211a473d8e630a3a3c1c0b0816f033502de714803d1ede024c10b8fb3016e1cd4120432f812601a410b8fb301ba0b8c33d8e73088a1fc47b7874301f63acc714432181ee03cc14840779c5261447c940019f6e01dc00042a184b21fcc39c8e60826f5bdc7da4077842e3ecc25a80770fe61fc439c8743026e3e9c07b810101fa3a3c7b78e29007a09069f08fb4826f085c7d98d6905c20b8c16e8fab1f763e841208e8f23623e4c10994871f5a01847308e2901f60a8409b8f6e8543033c0648433091200e423f90790bb658ba120cfa1042e3ecc6b480f301ea38a47b78e7530a23cfc0b087af1f263b5c163839480ef085c7d980dd09b5000610b8fb31f6e12d40008e8f01e603dc07a8fa7048238a47b782171f6603740d580630fe61fbc39c80b7000601da12cc21704823eca000c2171f663edc25a80dd01260004783806503a620bc8ea42458a423ed2000c2171f663edc25a80dd019e033406480011ede03ecc328e291f4e00f403c873f0fee0906c1e8fb8801738a401e82171f6612d49da40018126085c7d98fb7096a0334120851d04b21f5c05b80630002002c71480fd1f4e0a847d88245093a0ac415c82b50c0a3e4c9578fa08543018c714808b20d9096610b8fb301ba4752120cfb70392024c10b8fb3096a0374abb81d7042e018c714808b0b0e23e210bc0ff020a0a420d5c1751f69066e0158ed6826f504476b41279a361c12063c0c716f604dc0258ac503362c8c0938c2d062206ac120804b042d049e09b82b102fe066c591804b158a031c5bd8629024e30bc3878c31042e555c742855c842f04dc15882250af6514c6134127824e012c562819b164604dcbad9121184e0894a29412780962b140cd8b23026e0ac40938c270af6090412c8c2d054230bc89a953918522ee410b8af08543090412c8c2d0c524c0a12cc19b1646012c5628137018e2dec0938c27056215ec18881abaaae30c2093d2df00962b140638b7b03362c8c1a18137056209640d58311061e30b43179567054230bc01481271caa0894618925911fa54dc771962106421ee2150c137018e2dec12c81ab062230b483d8137018e2dec0cd8b2304b206ac1888c2d0c5e0c1c38786950c6e012c56282250aba30c212cd2df183204dc15883e902fe06b443a94530f1e09920d5c04b158a031c5bd819b164604dc1588ef9044a11920cdc19b00fe16a20cdc04b158a031c5bd8c19026e066c6179531185a0c440d58c270cb21f448798406835704dc0638b7b00962b140cd8c2f2a6230b418883bf18320ac47ec96b1186218c461485712055066e0638b7b183204dc15886e92eb60a84613884b10aa049c3db87d5044a2722063c137056215d40258ac5018e306409b82b104b2035c5918c27024e08e4124822522424b7c014819b1caa3a64315838317725d442e38477035615e43b095a2818f096409b8ba3184e035c03f975b018d096606381370562) (ReplayFast.packedGroup 6 0x7e00b80771ede06dc76b801f00be3c1c0b38fb4803f005c02780771ede007c6b4807d059a106a03ecfb91ede3ebc25980691f4e06cc7a98095036e19f403e84171f560734170870880fb0a2c6b486f480bf005c03b8f6f1cbe1bf402581b71dae06cc7da805f261e04a42a58ae680bf058403b8f6f1cbe05740ac8035002e058403b8f6f276606dc7da86fd00963b5c00f8faf09b23ee4247807f00be16047db851f0ce1017e3308b36803f005c03b8f6f02c2007c9d984891f5a3ed40db80558a2e3b5a00fc01700ee3dbc00581b71dad005e02a8f07003e005c7d68e8f00ee3dbc02f8fb508f2059c7148ed703163ee4244807d1f560bd4209840080fb3ebc29192df01ea0194072809303a201f47db893d1f76102cb46911308d101f67d780e5012601f43cf978b1f6101f67dd840b0cee0bba02fc0771ede0ddc7838fb508f2059c7148ed7031606c42448f531f5e148c8aa405580aa058403b8f6f22ca4e840df405580aa007c03b8f6f02c206948a6802d08263c1446d40558a3a007c00b8fad1d1e01dc7b781610dca0d6402f8ed7008a3ee496f807f00aa236c9368f63016e3ebc03e95e91e7631047d884d1081502de7b1856f1f72136426a84711f76536433b8c0280ab4b7c74780171f5a007c02f8ed7008a0d6428e816112a20d5c03e843307563ed402a81731c5101f67dc92df00023ebc79d8fb112120154714838508160bdc26886908017002c714405f802e3eb41ac801f00ee3dbc0b08d6925be017c21b843918e25a4a02fc05f06b21b9401c83ab05ea104c02581b1022e3d44918401f9f4e0584000829104420a2c03e8f0700ee3dbc00b8fad1f6a059c76b84891f5e12cc034800102c23ee433e804b1d1e35a40d88f5303960e447d094e3166e012c08b85bf0b7a5d5c382801f016e1bf42c09459090502de0fe977720ca32ba03ec0171f5a0a44000816104420a2c02a804b00fa02dc2df85bd04725d5c56b811923a50376bbb8cae816f058400b8fad00960a4403e80b72336056205bce8f002e3eb40008161052208842448faf1dae0114145851d1e763ec421a97ea80fb01540888138802f3a3c00b8e29037201f439b4017802e014476b80ab8a2e3ed200bce8f01ca3ee405b82831f2616cc00b8fbb0cee02ac3f988210c06152c7da401780ee3dbc7dc92df02c2000404780b71d1e0a0c7c980dd0b66012c02484d91ad224f407b87850fb650a4c458427002e10a47d8823104663ebc1a58129285a3b5c934838e81ef1d14a4340f5896e12d47dd893d1f6d037603b8f6f1f7216cc02494870e8a1e143ed81b128523b5c00b8129046502de7dc8e8f01ca3e9c33e80dd1ea603d405b84dc81eb12cc25884b51f5e3ec49cf8fb681bb19f496f80e5000202dc7b68e7309ba3ec47dd84af096a38147db8fab08760bf470b8fa0816f1fc403ec743290d01de10780771dae05c47da4077835638a40b0811100964432013c04b0271002e0b98fb4800300047b780771d1e009c0058fb68003085c7d980271f6e12d400080dd039202dc7d5807d1e0e03d42b2880b0efe077c0b58fb481eb009c1228fb6816f009c7db82171f6602dc2cc84051f4e03f409b8e28816f009c7db82171f6612d406e98ad0efd01de10b8fb3004e3edc25a800101ba03cc07b80f51c523e9c7b7806300ee01f47d5841d080a0b842cc877702ae161c476407d823607243f0839b0a3a45342b2816110161dfc0ef407781ea3dbc07980dd1e0e1ebc409877b0e720222023c10f1e0d009e10b8fb3004e38a40fa924500ed009e0138fad000201f410c8f6f022a085c7d980dd01fa03cc7d38e8f290e1d1c3a5877d0fee39cc7dd814b1f5610140f140279f6a009c05b8e29000201f410c8f6f022a085c7d991db0efe1fdc0e380470866169c7d741c7842e3ecc01382191ede000403e811523b61de43a180b704b238a208ac1c7038a3eac3f08f06808f03cc74780010d6a1aec0648d69008e01147c98ed7022a38d2013c2191ede01f400086b90d6a35a40b0816b004e3c1a05bc2191ede01cc0fa82a11e0e071405b8fb48543000403e87e11f5608641508f6e8433033c06688d91d1e03ec71482171f66491407d81f59c5201f400086b90d6a35a40b0802708f1030e1908fb480fb085c7d9851d00fa3eb406181f51c525e0c39a873b0fba43d43be8e6b1f5e14cc7da8f0704320f5c7d58f532f0e074476b918703623dba0fac0c300fa3eb406e80f301f607d47478f6f1f5e14cc783832f0e8e1df440940c3818603ec7b781f51f5e14cc107cfb502d63c1a0fac07d1f5a03cc7478049042e3ecc28e8e6b0fbe1d0c12c40c38a3a01f47d682171f6638a40618faf0086083a061c53308f101f628e82171f6601f406280c309663ebc2998fb51e0e0d44714847903e90d462198001019201543b841f59f72000435c86b50d76085c7d980dd019e03340648d691c5207d47b788d911e23a3c7d3803d0cfa1d6c726810f056a3d4c8508fa083eb38a405bc0b701134584714407d9f6a01f400081f51c5202240ba847902e63dbc1cd90df1dad07d600086b50d76032402a81f50a7e10cc3b841f581e63a3c02a851d00021ad435d82171f6603241cd811b0a6642e47d781811dae011479d8fb1086a1dc2044c07d0a3a000410b8fb31c5202247b783511e0e14cc7d793c50efa))))) (q (q (q (ReplayFast.packedGroup 6 0x3954be0859f0d820d5478683891782111c3418bb500ea01fc36586ef10aa1f54424902f10a21cb40ab815916da50542a284fb27fe075c09293d117ad0566a5f864129420454ac485612c0e0b8418984db11c2237c2c54157949e52848798a4a827b2dd408d8a5481df03bc09e415586ea1caa0a4c23b0291053603f884c8293167c0f297c31c5504de364945c82371bbc42588510f421cb408cd01f05ca581a08bc32b2a2a0fe41db842d083a06cca5441158c8217e4ac540f780fe01dc07b8c40821f037c8ad8f948213329c03640f78252007a05bc0b7146903d6890899481cb01d406b40e3acf6170a02ac3771c7a3a7c7e480550001038636786d518f1033601981ae81871c1435783de816f1e1c5aa40ab835a18ec3d483c1052a1264a34408f83aa0fd2044cb5d0bea2d5203ec6c113f100be36481790bad0076017809f003a0284129862d0c4901de579842080e303a414c8041238901a61f793d480bf103c6ea40559e823982023c4d50996123a013c6c90dad005e06682f72f4d005696f80da801700fc12040019f6a000428a8ed6800b62b439f4001801600547d680011f66001474781b71ede06d47a981c301de077c3bd87392f0638a43bc876d246e01da000c0151f5a001474781b71ede06d47a981c30016000471480e703be1dec39c9158800300147478057018e00046b48017098e122c87b93f109e5005e7d780151f5a10a47da8069000a3a3c0db8f6f036a3d4c0e1809500ae031c0008d6921ee005c92a82cb058615f47c98fa11f6e01341018e590fbe1c840128046802f0ac40058d691f4e03b40ef877b22261e1472c8fb7059e15f47c982c9009a3e847dc820323e900560028e8f036e3dbc0da8f530386015c0638001002a005c013854d1c51009e00580e703be1dec3be8739004e45747c94027960a35a4bfe82c7059e3e9c7d084bf1ced00560028e8f036e3dbc0da8f530386002c7d980ef03be1dec39c80891f66009c7d784b3000a3a3c0db8f6f001603bc00a8fb4804f001474781b700ae026c06380010866009c71484890b1a161c04787012cde04ac62e8458804f001474781b71ede06d47a981c300163ecc07791fc802f121c263845724b213ca002c0051c5200f40058026800b01547d680c700163ed403880051f66005c7b781b103163d4c2448fb91f5e4b7c25980251e0e148c0e5810f032e41dc82b82db1e76102c02f88d4802f00147d980c700aa3eb40388fb50016005c7d784b3002b005403bc0251e0d00560e288130a4600543bb401789120532002c0551f5a1234002814d1f5d001602a8fad002e3c1c00580c700e212340c58f6f10261dec3ae8777038a01940008c591f6a024c2918147000a487415896c508a610d41c48fb109e612e406c84cb105e0cfc7dd82e31f4d01c607280e11f663dbc0f6904880ab028c063800b0002015407280df01c603847d98e291f4e3dbc0f6857f03163ed41418fb709c6122c7dc8f9311ea3ebc96f85b30696140c79c807f084a261a02ac0551e0e01240058027004a38a202ac049001601540d88f6f1026379c3bc40559ea6043c0e58049014e01c43a040279cc6037c92040158fba43d42318015028d009608880510302009a00fc01f2ef6283200fc5f70f25005e0c09048801700040b080771ede007c7148fb508f205cc76b90df004a002c0fe83bb17cd002e02580771ede005c7d9801f1c5211e47da81731dae4e840b0811103624c3c2bf8fb700163a3c01e80df29c65a4c7d684f50f2e3ec2012c0771ede007c7148fb502e63b5c0d880251f4e01dc7b7801f1c5211e400b8fb300aa138c000807d11ce3e8416e857f1f6e3ed40b98ed72742147486f800b1d1e037c03181611ad23d4c98784bb1f621eac3cb407d802e3ecc03b8f6f00aa15fc7db80251f4e007c71484791f6a05cc76b93a10a3a437c0058e8f01be018c7d596452c9a0b8405540559ad200040b080771ede005c7d9800b1d1e007c71484791f6a05cc76b80251f4e01f49d090df0dca015403b8f6f003e38a47da81731dae00040b08479036207f49d090df0dca04440058e8f007a037c00b8fb31ad20ff41cd96f51c8a5a047d8904f1f6e13d47d6969306a616fc927407d81be19d427484e503fa100c38b8705083e1a1c4738526804b005c7d98d690d1e01dc7b780171f660584000807d09c623d405b802511b502de00b8fb300ee3dbc2bf8fb7003e38a423c8fb502e63b5c9d0851d21be002c74780df00c63eacb22964d05ce02ae06185570a823d4c25d8fb080fb01dc7b7801f1c5211e47da81731dae4e8486f86e5002e3ecc0b0926d00ab59143758304803f3ed400b8fb302c241247d68055002e3ecc03b8f6f003e15fc7db8fb502c241247d696cd0362122c0258f531f5e073c72c87df0292443200fcfb5002e3ecc0b090491f5a002c74780771ede007c76b96cd0916012c7dc8faf25be10a40d88f53221a04240888f070396148c03e9503034e20e4466876f0ee6100c19291130f623e9c2338e7908160bf47d0407d802e3ecc8268fb91f6a01dc7b781610a76104483090650e1e418c63e86110815007e0b0812500ee3dbc7da81671e0e397c00581bf02aa3b42005c0771ede06dc76b800b00ee3dbc0db8ed7002e3ecc0b0904901563eb200bc01700ee3dbc0db8ed7003e002a02fc4d11f61) (q (ReplayFast.packedGroup 6 0x67c0a78157038e225a0a7c0e5000604ec37785f91246081401486c10b4a02442e3814f0dc211d437b414f826e24d409d80e500061514378413b80061b1c36688dd00061b244918f1b11c904de00188e5045e035c0a780e5026e258446b86c10d9a04ec102c0030c561d5a09dd38b12b104de00180e5027604dc491413b80060254472822f01ae053c072809104b21404370813b033e01b42ce82491e1221d436c413b800623444b386cd0686213401485a5049a46aca9582052bae04ec2af863704aa569a12cc00311ca08bc06b814f01ca096449c902d110209340fc895484b3239411780e500061b04063938b167218ac01481330dd9071e0e387a3057d053e0a7870d11c9053e4728ba30006239406b8bbb11ca0964063814f0d36193212cc0e511ca000c06b8ba311a21b3412c80290bba255212cc6ef00050396472884b1052096414180e50516247c001979f01ad0a2e00189450e1a035a072c00312c2039463642838096212c41487b705062e8c00188bd0532235a141c0750e1a22f44b78241044a026404b94ed06c10966472822f10960a0c145800301ae2124817829711a225744b386cd054e0a841f4825912a90a8638594a10c6e5d8449142998c7e547214bc0030d1a0a0a145c00301ae20a404c80970c1a259c536871912b50a0e44e884b0f42025c04982bf044a000c06b806d123d09060368002845f23940b3cbb1018d056e0018099012e52540a6410d8096224a059c093012e571a04ac04b116500de3d2951c8023012c4614003925a000c063400b815a02bc12781a9054e508c176803702b60e72001c0bb012a026404b871100065f14a6f8011059202cc7af81b503663b6c7ba82411f9a16340058e2f091a0a5a059d2fd0e220a0c97e94f929be0b2404a8097100e02cc2a9856b102e3bc47ae8097012a3d84291890c81671c4497e80b303660a62059c7110b11004697e80111ca206b474987110505004611780990126537c1628e970e220ac40488ea500223a9c2c485852e62259475581671d46147c0598e9105f222fc47940b38132024c75180b3017e02ec05e92870219059e059800f0132024c2638e5702cd00460498099045e1ffca6f82c51d2e0ac4059800f07b63a840088ea309a61a7c74581f11e26395c75581679d2247e475440118ffe024c04c8ea500223a4417c81a905161ffc05980bf017602f40488099012606c4a1580071cfe059c54c40118132024c008828b8d3e3a2a008c011001e026404981f11e264f74755422f851608bc0de42998b0a1ca4a8085070aad08be0f88711053e08ba145d2fd0e2206b4141c4a92aa5000e141804b0005090638881b325c20d248e54121836e3022001c711012a024c04b88f329be000c97088ab0b0a04840d881b71d021ffc30a94e32bf5048697081f10e2216141208999012606cc0038121273e123a090c09901260482120c0990126568c93793e5000e048628a8ea48007537c47984e90006075c145400389d61c442c492490242044c0da800300a241840c781388007000c9cf93e50925000e00180bb0132024c7528e8b04823782090c0910e2216242759249117e13a404c809703822c1488a80b1211a008c31a812105563b6c7e682978a2e3f2a145c093012e239444e8929057a58cca0a4283a62e24b212cd5f90d5e4ac2122c0990126482c748423f869e08fa11dc77107c908ce68b8d0f0cf6347204fc09f0142034406997d4806f00dc31685ad054a0862110c3c90071086631084a50c490076be0801c842f1224b89420f9a221c12023c04710ad082e43482d0833b1b8c1a64133805204cc0ce854518225184606419d8a8a305a099c0c704a207b40998029138601b4112819d15b6448459781ad06aa06f41f282c7211d06760368225018e09444e1838903da04cc014884d10961edc107819d04162b32107cacb041722c41b3419d818e00a44268849205e2144396819d04a107f69f680188267031c01481fd08d6279c377884b0f6e04cc4f39381183601b456182250a2a0d9a099c02900321c640998c1b00da2c843838ac283fb07f42a28c5483fb00a4289846b1e2d07ee5ac85fb06f1050e0a185fb03f62d620a1c1fd06f2050c63141fd8bee17e41bc81fb82862fd20fac1e5009604a403b41e5803e28448428a0683c70d8c56541df80960f520e7c6a1039b01fc37741cb8d9a071e19e880d2a3a1f2c37741b9ac160d0c36988610f6e210c097c50f214d00b6016812e835f18142d541ab87ba4f7a0d3c0750ba906962fd867e832f0ef42a1418180ea54ba070c6c901c103be48580ee82f31c640fd41718a9632820adc5a502b505663d08a57052a407a0aac6cd2aae0fbc112815482af2c445dd813d8df604f45e1835500da1a340ab411f97762c4409e8355023e1714bab815784721fa45db411f8df6168c92c811f00da2f0a08fc59d027a19a414b85a10d621bec1aa86c10486092408f8157200a3f6c96f807f04ea00e4620835919e20ba20abc3b7050209dc7f092df00fe00e46038b7318821b3c7d493d51c1e120208fc669052e2f040ac83b7050a09dc0ab807f09de404c7298fc51096010c94782df0f6e1cd4105811e82b34014a97807f02af2dcc1888a52827b1bec0638bc307122f04be080750b3e0d54360807f00da0894121824904723c345da86cb027a) (ReplayFast.packedGroup 6 0x1fc02a8acd157e529c398885d159618dc2af819d0e0221ba02ac45300fe0ddcbad811e803b00741aa86c10dc609b4b549261278d00760cf80550b3a18ac07186e303563da472a97c1011e212c3db806d044a028c1b0834106ce0074360807f047209b41de8f0f278e094409d80a680ab028c047884b0f6e01b41128367003a16bc371807f026601541368aed050a4f1c05390171c9e404424b8f4d01623ab2053d6f1202e393c80c803f2f11028e06383890146012c0538081159a0fa403f81531596529c56841538b3a1b04371862b1caa038c0d0839924ad029e051804b07d21674371807f003a0e342f586370e622b42051c04b27da2b0a047c07f109a023c0e686cb182d023e0e686c900fe213404780a31951023e03f884d014e01fc379884d17d2023c32540a7984a01fc379884d042a2dc41d440a3839a1b2403f86f3109a285410a8c24811f054c81e91aa808b01fc11281cf0f4620ec08c82b10472092403a8045052a0aec15f80a30cf6023c5c394a30abe0ee45bc408f80ea089403f8af50a361bbc42587b706ce049404740a380ea092411c862b044a073c41d807f0cfe18dc051836f16f1028e051807f15ea146c377884b0f6e0d9c09294ea811f06a4191404580fe08940e787a31076046403a97c106ee295c90986370d020c2c1898245194e2bd428d86ef10961edc1b08367068a023c15f8045014e1d14894825b1f9209dc7d1408f844a01fc0e787a3107604649098a570c6e0914340830b0562023a122c62b2995023e03a82492f82181411281cf10c601fc1bb8ca715ea146c377884b0f6e0d841b38345024a0a743cd87c9048a0ca404794a2848b24dc61241cf867a20340e783608007000c41e42418006438a11ec0032aed08ee0018780845f000c8b642058006389a0e3c0032bdd0666001928082b7000ca0c414f80063b3a0a4c0030e39047600187548133000c863406b8132369a02ac59d29f254ea00ec59d0d821b8c96f801d04da38c49e3846f194d007600e807f25be167436086e32d0a0524af0837128a6113c6ff953d091201ac47e826f0886141200ec59d2a76563c2ce86c10dc611bc2f28e31003a18acbe08c5c803b1b8c2ce86c12b1e1794718846f003a0474244828f2fc248d41608054823b16742e095e10e02329c37c892e80d70474b1783f70332279200ec01d2bda01aa00ec59d00da1b04371953d08de11d42f28e310096329c7ff801d026501ae2ce806d0dc617aca1f806b04f2053c7ff86c10266125c31597c125ae11441d98f0f0a81053e2438fff1caa04ca0a6d67f1319052637c870127bd051e5728a752eb6322209dd3ab1ca904de91d95c2821b0c442358c5281cb17ec27e40bf80da308a05ec04b158502ee5a580c6816702cc15b82b91af102ce6a682b51a9d026628a8d10812f1bfc21191e0812b44546804093a2d60dac8f940919e7e1cdc3a19410806f079406e977902e217d4620401180223f6c33e8ffa802319dc33c8fd4801f27a4634400d8c5e0e240d6817f10ea167c07184df0475000e0018095109602640068011001e024472388ac801b000c07288c9012a212c36686ef00220dd4112800f001a218404883ef29a618dc33c8f2d1df20432008c00f001a000c07288c9012a212c36686ef0bf2248c2fd886101222294b75952112cd003e006800301ca232404a884b0d9a1bbc2fd87d1062243144b3800301ca02543e888c9001a0c448628093012e0af43d181cb00210036464809510c2212c3e080910006039420186e9001a02fc05d86cd204e1bbc01b83ef29a6520431b800f0b96173c059837d14ae1484810800103be05840a3876310161592007c0951096039400190270fa21f040488605001e003405f80bb017a1954418875d22521d4c1be852106d2051a059c003012a212c36686ef0f8253fc2e795c3029d00de0018095109602cc49194ff12ce000c04a884b0d9a1bbc0488375020e052400888ad0006025442586cd0dde0dd41128036816725e404885a50aa25a2445680110166137c4b34095812a02440728403049e244a04ac0950482089402587b7049222cc48985e706cd025648f87a10126025c44e945f0129024649280c7000600a404892ad105603942018019101a1bcc099814d1bb6253a048c09112ba04dc4b7838912ad04de001809112ba01b40728403003225c40a6884b0f42024c04b82bd0486229a048c00301ca100c00c80911056203404cc14d1265024600180e50806006409b89230122056c19a8cc712cd024609b89231252247c00180e50806006437180290132024c04b86c10b3a576c1388355012212ac7e78ea9058e4aba048c62f0b3a038cab295db0d82000c072840300321b8c01480910132025c1aa933723823c3c11e886504263f3a09bc099012e165430740e591ca03940e381370515039609d800301ca23940e3896101ae05344bc41c78276071c00180e5040a21344bc4205809622f4001807f06ea235c1128243006e22a20e3c13711ca000c22e8a5d0d1a09040e3802900fe041c2cd904720a22c1449195350489071e472845d00061a341208a5d0132024c04b91151d2a37b4754414f809622e209dc00311ca039409d81cd01ae04dc0a78944806f024c04b8036829f239400180e50276073406b86ef0bf2248c02588b30052024c04b9453044a))) (q (ReplayFast.packedGroup 6 0x235202fc6bf00be3104029827b0832077c1bb8287050202e40cf81a9034605ec66c85d10b9e05dc6778ec320a9068e6a585d10b9e355c0d18d6282f703acc2887350e7e43ac3fb817a835335c42e885cf1b7637440d1c2f709aa19ca0cfc4e309d23ce40ed417b89b612bc06284b71d864154a018d768173055c67681cf008219d4761832704be12bc6e780eb0171017e00a817b0d561c0cb3f801500a61afc20c81df00fe017c08086ff033b235406782a9067d017e35f805e83031aac38197a2819f033c1cb41058d5a1972029c015011a014c08280c682f704cc0148dd4820b033c06c84e30ca6091c82f4053818e257cbb280531e721abc93181b880a725d41928053117e219a029c3cd0656023435481811b520cdc19583250672005436086ad00a606740828e45118205ea0cec6c10d5a4304269817b8aaa177a082c491235a1b0436194fd05e5014e35586a90d5a11cc2f7954d09ae11042aa86c10d7e014a05bc1cd1a51005600a80b7020a0c9419b817b033a09d413d8d5119ba010496f917f0b96147435586a90e0611ec7b48da129f60e143378da4833b02dc35586a903ee0054357884712e905ee00a80b70d561aa413e85ef08f61e62082c339002b02dc3558105064e0cecb568014820b067405b817b002e416c082819e802f1aac3548016820b05ec35586a9020a068cb33833e833b06a40ce831f080106a605b819d063e1aac35786ff0e06080430580c3042a06a4aef84750419085635586a904fa110a103c6c10d7e10f45d642018d5e4ac400c419d816e1aac354819d01a2005e06c8016833b067405b86af0d8609b42bb95e726923b0a0cec0b70d561aa435786c3033a040413695e72692036c0fbc47b0bdd067605b826d2a1206740cfd7bd018d0676082819d01a613ca0cec6ab0d52068c331414d8d5e1d3205bc13d016e053419292df033d02de0a6819d0d821bfc35f87030d8636a420684191b62352419583b702ae09ec14383cd016e35d467689e506f605bc697812702223b44ad241cf8d7e19a44c68dd8839b33740b48d3e829b031c09e92df0d821afc0a680830ebe07340e781db065a0c7c70041db8d821afc04181db05e255820edc6ff20b6445a0e7c19d027a4b7c35586a90d7e1c0c35681df00d620cc238897b20aa59fc4f98daa839b1afc09e86c1029a020c357808d2a525d94bb98eb5037323d41ef414d8a3a1bfc3818da902ae09ec6ba8201029a05841de8dd51d6a14546d881270742060c697414d9b520a1c676828104f6067409e92df0d561afc38189e503723754bb9817520aa0fb46a48dd9029a416a0dcc19d035106ae28a8dd483531afc5e1419f8d821afc0cf8082833b1aac0ce87032cfe4b7c0c9419f92f6031a0cec13d005219a46ec8307033a30f462181af187d06760ce86470c7231320cecc450c8231220c9c0c712f602aa0bbcce309aa33ba0abcd61050236a209ed2df0156257c063413ba5be257c05541359dba1022055c1350156537c063413580962abc09a8b63178a1c0409d8bbb14da02acac68bc10c562efc52383112a86055a09dcbc5026a2d8c055813d178218a45df813b0c8e46dc5de413b815604f45e0813b148e08a42ae8890827b04ec52382290a161c040559389162104ee063813b155602aa09dc0ab2f8a2f04316813516222f145df8b630b2606e209ad317015503be05680af0bc60d543d992d91fa606a443640ab809602ac55740e38266087a055cbc301c6031c0778bbb178a00a427e975b148e2eec02c8029177e023c4258811270a1b1c11582252eb620a4424813508922edc1a0834711de05dc24c9641035a02ac1ff8f4303262f02077cbc301c6031c07785af00521a4c0ab40ef80962b2c1c48bc1005203bc38c81f3078d03be025868d14422b2c1c48bc1153e0c440d78abe81c7031c5e180e301de09345d880e301de2f045e1824d06aa023c42a87d5177601fc025813b1d8e093cb2080550b1e2f141f494c3177904ee5598b671e3213f42e48a4a81df038c5dd8bc30c5203bc0cb86af01ae412a077cbc301c603bc0258a47045a0dfa077c08f109601fc0258bbb0cb22aba071c13d24b206745e0819f06222f0c0258b110d9a18ac2cf97c10d8203bc1ba852901c6089411c81ab0de204ec77c8aae82770fbc5fd874f0dc204ec61241ab8806212c42a87b70faa547430995a081df0c4436686ef18a6382c42a84b70faa5054ad090c507d603ba0d0d3fd0199067e5e1804b033a2c445e0806d044a090c5108a552242157433c9556833b031c31e8b62833320ac4318a8e832f4b9c0634153849201b20a7c78f04a505261ad90ae827721d43b88f0e825b3e949a4411f810229c208ed47b0a62001a05ac0b503ed0456a7c812c80f74b24217804300f61cd40a482072a6d042626f8372819b534ca4084c307de0d0c3ea87bd043a101c204951d212203b40e48198814f5964a228108814703c425a811c805f19042fa859106ee023c01794c9022a44d432f885109da206c39691292802562425980f1029d0156b20979f0dc60ffc02a81ad269648c4156826d2e32629c332887701aa15e202ac055035a1fa484780cd004224dc0cb8138810f2ebca538ba8810309b4a9391652ec5015602a81db04c614dc3f44055803a01fc02a808126fe5d6c0434055948e4fb41f4801d04da) (q (ReplayFast.packedGroup 6 0x24404a4035a3be00d40af40b18d56575c1de8aba81271454674405d802601746b685171ae50176009805d0a3236b202ec013024a010c96f86ab0d5201742a485ea80bb004c02180a90156049496f86ab0d7e1c0c2498195098e040c70288e70c4200a462085cf1bae145c6db401380261afc05486c12101004e021816101524b7c055803b000a1b0435586a90dfe1afc05b847504ee17ac0498183031a004c66d8d971a4e34f46b380e72826363402e858901b23662009c043007602ac05480b704ee024c0c681830d561aa42f584750b96058496f86c10dfe1afc0098ce919a602c402e858919d603667cc80150a4217ec62f40b199aa336466980050d521abc37f86bf075a337c2118a7d06f63afc2a28b0e80bb1bfc18191171031004e021803b015602dc2378277012606340c1805d0d561aa42f585cb02c24b7c0748e750e6a1cec39e90eb0efa1ec405880d90026084c0958038819f1bfc067401381d2001438182d51b0635946928d3b01f25e34a0981c5002635f43ad88c70a42361206cc2b125be001437f8703052a0b7487c82d5062e34e407c84051ad6231c067c589018d02c6074818d030601740b086c10d86094c0ff978d1a46204c69c40938b96058400286c10d8633446878d131a164a4416f87350e6e43ac3a190f90ea634340ff80930d4a0472049c0051a1e0ac41639271000d010e02180ce80f7174462040499a2a17446854043809202a4055803b000a1b0435f8ce91b2e36cc074804325221cdc39e87430f6201ec68c827722d6024c6b9811105620b7c6968317014a100c68081df036e0ddc41f8d4680f7010c03186c10d7e1b0c0fa85cb08ea02c46968165021627944ca807f03d6144403d89a4816300146cb827702ba35cc1bb80b0809302a4055803b0926131c07a80d919c2012428a8cd08093001466d86c10d521abc35f870304ee45ac0498cd90222044c15882df19a60db40b58cd5036e333c16a8049220e239c20183ad03bd036607a80050d8205b407e827722d6024c08882b11a4e348c16f80d881fb03d40b985131a2503d636086bf0d8607944f2847503d627a206cc0d90f5a1ce473a929102da34aa06cc0e925be1aa435786bf062e0c6c201867903be01fc1d689e502da05d46988ec91a3d02a6055803b044a001437f86bf0e061b0c0678db519da366c6ea80430356049c94787350e6e43d43a180a922d604440898d2f1a6a05b487780f513c902a61e690f501b200146cd81831a5e09dc6ba818d1a9220fc1bb80e902c2504c6d881c505be018c07e83d71a6a06d41ed8d030152361a07ec51d218237248dd92a11bb103660028d9b030634bc13b8d75031a352441f837701d20584a098db10d561aa42f583cd2375033e24980aa816f1aac3549608807700ec00286c10e061b0c66e8d9f00c202dc1088da929fa02e46d080cf0b9617346d584cb060219b406c97e928920b5206ccda7056233740028d8b01d21aac3818da30c4a0b1c67c803d0ae6151c42740cf9b3e018405c8da1000a362c07486c10dfe1c0c36197eb086a368c3979639041e1f9ca71873f02c239d205cc6c108ad02de002829081630b7c93c928e80bf1aac35f8703204218844c6403b8076001436086ff0e061b0c6c58cdd1b560b8c02182911b52084433c8e4d056214c410785171b4d00ee002829100be132c36086ab0e061b0c1088301007651ec16380b10c4a02dc33640b1888e124cbce403b8602084402f80050d821b0c05880b904a637b4298803b1b16337467c8d7b056a043a05cc0050e06396c16a40b1816209cc05bc5cb000a362c66e8da11b46010c70d40b18d821afc13690811b51017e0028291060217943354005800a02aa029c0430082355200bc04f01610016bb88004802b53d4650400580a6001400b828700be005405c8cd5016e459406740b7802e0a1c05c800519aa014c02f8015037602dc067ccd302d633a205cc053000a005c02f80150172033c05b8d1f02da351a067cd07037605948b28d1e8173014c002801700be00540b4816f017206ec8b28d048173014c002801700be05d40b480151a5a02de36191650665017e143801500be055c6a48ced008247ec9f58d2f0386459469a405f8d7e279413d86c10d561aa4381807f0052478419c833703ca1e342f540178d7e014c6d48005002a005c02f802b01fa09f400080b71882053408240b7802a014c0028da9002e017c01586c10d561bfc381807f00520574b3f8d2930d2033c0a1405f80a61b0437f86bf13ca07940148327067618ca00bc0050d7e014c69f8da9002a005c66e802b01ce27948af807f0e7605743be88131a51005e00b86ab0d5209f4b1f9868805734fc37f870319ba02dc0b7802b041d001635586a90202017c08280050b9611cc6d085ef2a9a09d413e84cb09a2354466e8da50c32368a002c10100be014c35f8da9017200a408284af01b231040a6800104ea09f46a88cdd02ee097c6d2985101d600120bbc0150d821bfc35f870303ea083c0db81b1274233e46998d291cc21cd43b58dfa829b17442e78da109aa36aa082c14d01b502e635587032cfe1afc029805f1b52040400a86c10d521bfc06d80cf1ed2060408281f503ca083c9d08d290286308a02fc10100a61aac37f8703083220d402f967f0339017e13d86ab0d52017c00b85ef08e6) (ReplayFast.packedGroup 6 0x4c133826d04d61b0c56680052f521b0400f803500760a4c0158821104a1eb439f831b308a3984158803f023900ae96f85cb00261aa437f86bf0e0618040148193018e3da446a85b91d8234fc01581410abe0a6ca568a1c80770014bd486bf007600f630085fd0dfe1b0c06385b903d500ee41088250f5a1cfc18e8e75080605840ef40359ab609dc6d2401f80824a3c726873d0452269a00ac0ab0026339c33e8ce925be004c35f84952bd611cc2418f992eca09ac06d4013800a1b0435f8013007602ac00f8493002a336c67480a9051a00d4b87847519de19e45748cb8806b004c002803b003e005466d80a9051a1b0435f805d197219e40488cee802b00ec055801f0926004c00286c10d7e00d46cb8d4f1b1e16cc149828d007a017465c801508da031c35f805d18820014360875f08aa19046ce4015800a353c2d984c70d821afc38190c1090a00546c9802309d63d3467b804d05a643da01ec49325be1b0435f847504d622fc00a403580260014146803d0156004c00f803501d200ec03c873d1046124c96f86c10d561bfc35f870300a6172cb87847500b619e46b18db70b6617fc00a802913d2188417c81ed222d016e23a85cb25be180425e902880a700f4009801f006a00ec36086bf0d8601dc02e80530cf20b8c65c8e4d0452016a029c03b00ba014c02fc6bf18950176355870300fe00a41e58f9680a700ec00986bf007a007c843805300b7144c6aa40538076004c0028293007a02ac00f8493009a144c6db8d7f011239a2026c6bf0d824b7c00282f9204201fc3e6803701ea25ec2a38c68807b02ac009801f006a03a401d80790e7a208c3d884931aba36cc2d9803d1b8e0134029805b0cf2375c73494490c0a01c46c1405b8d821afc65c85e100fe40846c140538b965c3c2fe86791bad00f60098d5d0076007c6d985b3006a03a403c87370fb210ac226401f815600ec0098487009a017c00f8053007a371a029d7e9016100f6055801f19d200146cb80131aba010494787350fba121c6de804d007610c470d93330b9602446eb401f8156121c002809500b646b400f80b301ce017469e401f802600f401d80ab090e1b048cd91ad00b60254026805f25be03a40298041251e007c39d877d1b8603e40db8d432dee133c6df405381d203e4243805f25be1b0c6ab801f007e3424b4981b702c234dc73a873b0efa133cb7b8d5e807b46b402d8095002600ec0558487009a017c02980b3016e355c679803d003d02de02991ad00be010494787370e86007c8d88cfa803f001436086bf1c3615cc2e582730a8e1f3400f40b3802600ec026805f000a36446a780410ae645e429185cb1a4e048c139405b812a004c01d80ab090e013402f92df000a1b0405980f92fd2016c6dc8d591b26116c020928f084e1cd43ee933304c2372a059c095002600ec0558487009a017c0298005016235646c98cfd033649aa058c6c1086a02c204ac013007602ac243804d00be1b0404a8ce5086a5fa4058d7930eb242ac4a081c080bf1aac35483010bd2017a04ac0ab090e025496f83a5235a02ac2438ce30026335c0028cdb009a1afc38182d9199e0ae48d88745222658e4b7c85cb0a3a09cc3e68a688153335c2d98ce0813b00140598cf719e60acc67a4093931a024a02fc6bf0d820014355870305f209a4169862100522a0c02f80939b3a358c1598d8881230c04335404d8026013201dc03b0156138c063403b99da02ac01d8013013a02a40028d9b1ac2124c6e080e9008201e439a87370fba1d0cb1c8dc92bee024c04840a9813a33b4055803b002600142438d9b1ac200d407480790e6a1cdc87587432f1e35d40498d8700e218147348beb1bb2181c6e440939ac200146cd88e701f2024a04ec0ab00260274243803519da00146cd80e900f21cd489685cb007635840028d9b030a0a3481087491b0e07fcc00409d8156004c2e5803b092600140c2828d235a1d2204acce319d21aac35486bf0e061ab426284cb0992187c67585390aaa04cc28f8c568077004c6768dd51ac201040028d9b01d201e439b87431ac201040028d9b1b621bfc3818515024e02540db803b1a9102566b080051b36024e8d88d028123361c044c60500e1017600280e900a606dc28a8d0e80a7001407480df19ed0136002828c807705d493e403580a633840268cd680271aac35486bf0e0600ec009806101725e4c13b85ef006a310402184cb10b2004c03080b9007609dc35f86a90d5617bc01a8c410cd2010e6b797ec806b00ec00982770d521aac03080b90bde5e4c0028035005219a46e08dc919da366c6ba8dd92f2212e40749470806b1aac38186490c3d004e01d86c10d561aa43578703015602a40218013024a00d41f4805d077a0224014809103f6575c2f58f690cce024c1f0409181520224014804300760ef402e8013024a4b7c05582250d561aa424984c70122575c2f586670126086c0634093a65e02740ca40918d7e1b0436180770a2a54da044c0ab0152124c263804300760ef41e6805d006a0fa4009812525be1abc35f80911882590404482070d7e17d464c40898d821afc044409187d21aac35486af0dfe1c0caeb85eb01860f8417e932f03d2065202ec277007500d601d82770026010c96f80ab007601740c38493012602c41de803508da054428a8ef31a8e)))) (q (q (ReplayFast.packedGroup 6 0x1aa435786bf0182231c78983ad013a47847f98984800f1c0c002800f05b2004c055802b0002002436086ab0dfe1afc0938007130a29a413f91932bae2a0a007c6bf0056004c4f280ab0002002400286c10d561c0c13f8031006a00f400f8d091a1e16cc0b885472326003c65c95d70cfa011c68b82d3002d007e004804f01361aa437f86bf0d86538c0db910d004a00cc00f80c10b12103a01ec0090dfe1c0c09381b7004a35240b58d2e8063002405586a90dfe1afc38186c3209200c409381b7221a009410b8140806b002468981b7004a35040b58d2a80630024000827f015600ac00286c10d561aa437f86bf0e064124244869d0bde00dc620858d036e0122003c0051a12343c15c80068057000400480050dfe1c0c361802b03ae06441428035007e00f4020818b27660b646818d9b1ac2049c15c8030807b002403986c10d8601fc0f5803d141e2be45ab812902fa1da4abf4041801200040158191007e00d40208dd50dfe1614325404180121aa4356848b1baa14e440f403f807e3754000803f0c6e2704004802b032203ec36086bf0e064b7c014807f23c2010402681b71a3213dc3c681f4809b100c0028d972e923402020c009050a357201fc0350002002401581910c6e00f442688510e5a031c05580090d821aa435f86ad20be1364274848b0a72120c0d289e8807b002436086a90d861ab403f81eb23c227f44f492e921ae02aa01ac001001200ac0c880fb0c6e001436086ff0d7e1c0c2af80350e66528c06380290afe1a743c68657010500d6002870300020024015828501f63c4c16981910d821b0c01a8b4903d601042a5898e806b00143818001001200ac14280fb1e260b4c0c886c10d86365c6ae8d8305662a140f58dd48063263c0948a26805700ac01881aa8027004c05540318156033c0008009000a4b7c03f808b118e023404b402b81560004004802b0312063ca49402b819e00240a58001000a1bfc381801f012e01fc0128126803f000400480050d521abc0a582eb012d00560c78d18800300040634013811a0022000c00125be002437f87030b1a161407d8f13118e030a000c13b00121aac35486bf0996004c2458da91b4e368400a80010bde174462096c70cad005600992df060222fa009c4cb001203fc09d84f280130024055801300120014bda401389d2031a004c00500120a3400980ab0d82125c24a80611e4900260048013000a1b0435f86c3003e36546e7807700ba00ac01a801504520acc65c8d81062240841db8bac802b001400980152f52002436086bf003e373c015803524d61cf43d882771b2a1c0c361804d05b20b4c8108185077a03dc6d78d17220a06dc6a2402b8026369400fc005002a002435786ff0e06007c01e803f056200ac8108377076e06141de839307c200c46cd8d611b6234bc15c81d11a0606d40d9812704ae032a018c0050d821afc361805d01ee07940188d271a1e05a40d88d3c80631b0435f86c30cfa32e45d9932b1aa6342420281b11a6d00ae04e804100ba00c402983bd0055014e36086bf0d8607940fa8d09036e015c09c8d37022205a4690403180ba1b0c36086bf00ee00143558703045232e433e867700623672020c0051b3635841598d86807f00f400f800500260054bd480090e0600fc20183b720420b4c0268d9b1ac2361c02082dd04061e54bcd86050f5a1e1411880d7039d00fe01e801f000a005400486c10d7e1c0c361803f204206141de839300a6017402680f703ca0b6402f867d00b62ecc6848d53080a06dc69b405f800a343c69381b702d234f202dd8510e7e1fdc020867d1c9a0314c1e4053800a004cbd480631b3635846d88d2f00820b840e882051bb251246e484b1045d00fe00280090e06007c169804d007e0052026c6c10d7e0174541403f800a1aac3818d9b1ac200fc6ec8031860200c201ec01f000a0a4a015d021000a1aac35f870307961884049401f8012001413b8d8b04ee36a402e867d00bd005600a827719b900560048ced00ba1afc360800519b6004c673867d197225cc361807701e21c0c1498cd701524cac11482d905a65fa48108ce5030a0e4c2588cdf19a60b840e880988013002467680050026007c00a80090b961c0c6e7804d1bb217946e0803b1b5209dc015401f802a0024009803d003e17946e78dd9009b00fc6b082771b5100fe020928f0e7e1fdc739401f800a004c01e97a904ce005400485cb0d821b0c6e78dc12a9a00ec2598637088e53f47df8d6100824a3c39a87370fba1e0cb1c8dc92fd2007c6c3813f00e24c14118403d801233b201dc491015500ae16c8d612fd201049478dc9232245d200ac009000a366a004c015000a002413b8d8a802b0054002800919b6004c6ca85cb1a9e614439e8293104600f200ac0050012336c0098d95015603ac2e587030cee36742f28d910922005413b8d4f30a2010439b91790e86364cbf48cf705b2007c04e80a4803f186c8494015800a362c004c5cb0026005400486790cfa37442f280131b7602ac24880052f5200d4020926b22f21cdc6e287432fd246c467f4009802a172c009801f05c600ac13b803d000a5ea42e5881d104a1f7439f807924d6002401a8d63106e17946ab402b803e0b8c2e58015002609ac6d2802b1b56207441285e50fba1cfc6d09845001220da00fc5cb002a) (q (ReplayFast.packedGroup 6 0x9439881a5294653041f483f107e603c425a83e1047a1474040400b802618b40ec8627000e308c61280130c5a07643638015284616ec0054017800e308c612884d109240bc002804b002a2a9400b802b152e501c9fe8637003d00ae0038005184a005c02588b70c4d009613686372e31005e000801500962a94611884d10aa1f54428872d0d8e289418883a32b92581c8628ae107d218dc54b85a504da0d5437186bd0be646341d6852f1c3d00166128005128e001c611884d1092215481780250c4e005a012cc23109a21543ea88510e5a00545ca8a6f062204341d190c50c6e3214b8d8b3c800f308c002804b002a01fc2fd85f9172a2cf456f8c25190a1b341a183ef0b4a001c53783112b4204dc03487d30f9e095431b880d0f8640bc9a686f104ba3142003c001184601fc00285fb167a012c56f8015172a309436683ef000e429c09285f9190a4b7c00983d30f8a0bb2009c225000a012c6118c250026009456184fd1835009661186c700fe17ec59e8adf07de001ca8e4013984600140258015172a03945524005802a2de461080bf047208946118025005618acbe08015184a1b1c00280450236041c05585c7002610fc1ae82ab268e3c1447140058002308c2cf81532f821a3451783551e1a0074538800507d202ac132844f1ca900ae346804b152e2894047807f109621443d0872d0c7e0462012cc2518461a3402583ef004a25245728a75039605543e98863061e1024a6994810392130c0e3877d0c7e3b8ca9b816b102500961f78c230d9a1a34025802502aa2894ad0806900da1f4431b822502b10096611868d00960c4451281cb00da218c11294d30cf2448200fd6eb15c1005e59e8015172a309411f93fd019a2b7a00acc23184a00ac00a8017005221344258811003e035c08b8225267e307a00ac015002f01d40124015802a012c6118c250052005c426834106aa212c06b87b7167a2b7c6428c87025e4f8a015cf1b004b308c06b801f802a306a00bc01518463094014817f1396213438c884b10922e6c414902f01ae32149948c86802b005431e80c6802b005c6118029009600541c4871903e62b945cd86931685005e0638c230052309438c81f32e12012c565802917361a4c5a0401598461a340bf40138b3e18ac9098245043100462cf8108801f0fbc3da87b7205e1f4409a948080170064153862d07c6002c30b400986c6001e3da87b7205e1f4487f870a800b17e45ee40018d5a1c0c35f86ff0d520024000800701560234008848b2a9a003c055800900220004245954d000a1c0c37f8695011a001c35f84830d12010c13f8dab1b1619e46d44011815600240468011000e000435586ff0d7e1b0c9a4848f0026577c23980170282235420740138156002400080050dfe1c0c34c808d0022001c36086bf002636746db8dd11bb236ac33e8657050a32e42d98d62802702ac0048001000a1bfc3818699011a001c36086bf0026037401b80148027001c35480ab0012004c01286ad003e14f4008848f011a000400286ff0e061a6435586bf0ad6150430f898d0cae152c6cd910b1b9d007e008800701560024009848f011a1b0ca7186bf081e493482f40159b3619ec6e74013801200440038001000a1bfc381851500d634746898233050a09fc6848d0b0716049a008c00901560004244954d000e1aa437f86bf0e061ab40468011001f14fc28a80251a3a34540938657001d004600480ab011a0004244954d000a1c0c37f8695091a001c35f84830d12010c13f80111b51001e00080050e061bfc34a80070002002436086ab0d521afc0098dd5011a00946d38d1904fe17ac0fa40138002002436086ab0d521afc00940078002002436086ab0d521afc003813d0027375404185eb04fe369a003c001000a1bfc38186951a5a00146cb80011bae002436086a90d7e1ab46ea8679000e36f429f954d0b9a3104046814317d9001e00380131a8e002407d86bf0d8600046eb80051b2e375433c8acd25be01cc360848909a6122c06d8017011a07d40f28da702fa0a143b28769002a3af49a8401780021aac35496ca802700046eb80051b2e34b4032800901da0714009848b04763732009cdd5000a365c0008dd70d7e36f4aa684c10b9a5cfc620805d1ae5003e2e68c40800f003c004801301fe1aa43568d2d0a7a374c003848b11a5001e6ea80011bae36f4aa68006801f369c00080050e061bfc34a8013001205840c8818f001e375c6cb8d2d1ba6351c2c4810b05c6130c821815b0a4a370a009c0130002001437f87030d321aa400486ad1bae365c696853d0b0a374c6e68dbd05c6130c03281d3014619ec4048c7f0aaa430483685cb0912195430281148027000422f941b2a9a375c6968dd31baa001e29285cd181d00060048001050a001c28a8dd5005600040048017003e09fc009401f8a2a001a00bc007015600ac004848b0912145400ac0050dfe1c0c34e86c10d7e365c00a8d5c800f02ac01580010012001436086ff0d7e1c0c003827f1b2e35746ea80130916122434e80159b9a36cc33e85b31971004e6b98dd50d561aa435f8dbd0bde01ea007c0150011001e0558009000a1afc38186c30026003c16c800709ce022c00b840f14d202744b28f1320bd005e05580090d86022c000827f221a0444019934929c60144381800505b2) (ReplayFast.packedGroup 6 0x1b41128239000a0d841a087e88023000c03680030022004c597800506aa08e43f44013800600440148693001d0046001806d044a003c00180112a6e0e240368c4d165e011453340118a8a305c00180ab1caa0e2403682250c56559c22797c10b8e167c0a9800f15ea00dc02686c5188631342fc86ef10961edca8e8b2e80130edc02b4003801e002c06380110156000c0f983c303f227a40048013002a2692009d0b110961edc00990a68013003c0058a0f16ae08246354003801630ec06380110032012c096800303da0ec402a4003801e002c00880c7164a0d0c3ba8019007e000c55489b9141614540044011801e031c0088129024a023c42a87d500fe012c5d8801b03da17643e3800480370044009c12500250046047884b0f6e003c41480c70096002c1b18341000a5f3cbcf9641002206b400d83ff24620a5400f8c332b8a30d2007c04b15a20014063804f0096003c56680590abe15aca6480511596017c00e8ac880bf013cbe0862b00923952028c6050c76014202cc04b159a017c56580590266152c7368501132a4b4400c405f82a60e0c11c806c80b342c4424902f0d8e18140d7930d060e0fa47f981fc809f012c0058ac6801f002c0638389001d007e61d800b8016007c02c80c7008618b404f805e8017002c027405f80a60012027c04b000a023c425881100fe013c02f85b50a1a1464063801f0b6e1124225884910521edc09680610d8e1c9c1a0801f011e21543ea884b105206b49f683e507d20ffc14a82a3046a03542af8499028a4a943c894e1170101861588c4912622b441aa81ad27da0d8c1f283ff068e0a8c2e980d480bf023c42a87d510961edc35185931702307c3e3804b024a078a005c01f2f9e023c424902f1096204403f800b00a6309202ec5550009015e1fc8583034d007e00f804f82ce035a00fc0c7003e00ae7638004803f4d2c071802b0b5e001400dc355035a4fb400d8875135a05241f283ff11aa086c06a8791037a01bc2a7861d1d5e469400f8041073e0a22015d34b01c600ac0558005035a006c43a930b06ba1dc40278085215620e424b402b80ae006410f802b0265015e06381ed07624d2c02ac005009f06b443a814900ad00461aa8ec700a900360068010803706b44d6946d00360aac46a40098d8e002485d4017802e4d72015c01726ba02aa00bc1ed018d001e03e8aff03e60cac7f987190096001c027802b041602b40f081f30e320d22003ce6d0abe0cac7f983e903e61c643ce804b15fe001c00b802927ea035c5ab8a0f15f208240028fe518d5005e0f9871915fe012c195801700563fcc10580070b62088c1e789e500ba201ca3386e680bb16c41e78c22802f39b42d8827f050a217c57f81f306563fcc11183cf0e321e74003855f2e8a1c640f9942f07d2012c94d86dd069205e4245963b002e44344038004802f07cc02e89e5187231044c68017210e312a00bc0171ee2058c7a7405d80524fd406b8017075e283a02dc1ad13d5015e3c8803880a706b4153824f07c642fc1da890480a300a4a51402b80565a52000c0010dbd013e0008a62809b00041e2404980021182023c0012715010e00093f080830004543403f80021c7a01ec0012ae100de0008976806b0004198403380024b9a018c0012c5d00be0008f4a80570004900402580021c1200fc0010d79005e7728ed91dce3b543428eee80274f44002400f80962b1a001c017003e0ac4009800f10aa1f5442487bf205e269443e8aa9137252040d095c3218a0b7c001401f802e003c42a87d5109240bc00989a510fa2aa44c389b92902101c4e08e0303920c3c18484c30481005e5ab8775141d005606b8013801e212c3db96271649003e8588f00800f0004afc4005800a4c5c0038b78801718b415385e301de0f4416b400780962b0c00380bb0009001e06380071642001438889d9184a003cb1340078df600166128001000a308c00a800700160062003cc23000e004c34580bc8027004c00382b10c0a00140bf83891835001e0038a588027307c0008005001718a40cb4007800200149f880c6800b308c003868d017a30840028c1f002a00146118019011e203461286c7001600a4aa383151836001c611800500523094aa386c7002a00640478849205e4c34428872d2baa56540ea84b50562212c41484fd044e1ea4487915280172e545cc863b06aa0662003cc23000a00a40038013002e002c5398c25003e551a005cc23002a3c645ca800b190d005e00b8c25000a001c611802b00520094aa3402b9846005400c808f10aa1f5442587a1173229ccad0901f06aa4c9a012cc230d8e00540028019011e212c3db8013000e21248178829003e0c445cc8361261a0d5435183e9216a0f7a00fcc230d8e005400c808f109240bc428872d109620a40148a3f114629cc1868315261a5754aca835507d20fcc25a823d26520f8428e811e802f18fc6114013800e308c00a800500962a945658a2500170c440d78c24800f001c0258ae4800f308c002802906be051c31f80151846001464a8019011e2124817884b10521edc1b08341000e323c9948c24800f00046118015000a0064047884b0f6e0d841a0802906be051c4a5859d014e0072002cc21002a2de46118005000e005cbad8c25109a212481788510e5a21540d0800b145e228c0178a7106aa))) (q (ReplayFast.packedGroup 5 0x13441f083e52616423caba83e9052a00f42e1800280230094000817f00360044032800500d2135c11b401bae020f941f186b92f750046000817f0016052400881bd03761e44490877100720f9402a81110762239c034804d01e6187401881dd070100460f7871b002244fc002401183de036c0808103000205fc00d80112461006e1f180118c361a5a005c05700c601a2000c0590001001e1c3891080070064001804900520384a5280148003031c003934b004e00440de81bf03da006c002800b001e5a4c8b4910d0d661aec30b800129f200ea00dc0c7000e4d2c00881bd005a07c400d402d87c60f8414f86bb11aa017c0074011818e001c9a580af015a00b402f8011018e001c9a580af005a02b400d402d8016003c02b82208037031c00390a900be239c00d8014804f0d3ca27824b005a0f94110829f00ae01a403088d5293a238a00dc3e9003201641f286bb0d6a1ae41aa8069093253e400991bb28f20bfc2f9804880270f9499283e2800b01640024009a0d200241fd8415015500267f993170012012c00d4009a62e39b4004804d00d6009c1a190a70f6a40bc3df855f25360f9c1f48975215a428c2b78012804f01b400f4009801209ec20c9233064a1c644ba80510bda134c18c4009809e4c5c025806f003601241958009004e007c024862b0032165419c802900d6429c1a187bb0f6a1c9c416902f09f2182424c805d0abe0ce4022406fa62e0cac19c804b00060124841806b0036000c00e8591269d01ae736806b00db1c6405a929b076e079c4ba856f0c9901ae38c80b5024a07cc0dd80072d3a3b4498b804d234a1b9a002c559000901a62ad800480cb1284002406389460012030c49f0009017e2b6800480b715ac0024059835a001202bc50700090156284800480a71404002405181a60e9a027c047018d000e0018c38809b000c4f2404980063102022c0030f15010e0018c4a806f000c60a40298006263200fc003165900760018a648037000c56740198006311a00bc003170900560018c4e8027000c63c4011ab3a036a007c5570009002ea8180048007002c34680028017004400589dd001630ec00780050a9604a406380130022000c025800b025a010c02981ad005200649dd83e9295a157c02d81d71da6021c5d54013818e001c001401180061a34008801300fe13fa009c003001615140558017026624ec00940118006012c00580110032031c09680531835004e1bf86268023000c57f80c68007031c001863f00060044009884d10961edc0a9800f06ce049449b80048027000c00997c10c5601fc08380490009004e0088029109a212c3db8003001e) (q (ReplayFast.packedGroup 4 0xe00480c680030054009801705620004002831100060d540038019006e18ec36893d500b24b4a000c001008500160008043002a000c00c8013002e2cec00f4001800200143808cc0800f000c015817e80070014315800280030004008800d000b031c00d800100b2000c0058149000e211c1f083e505f61854157800500d22c7402f80550436235401c81312b49001e02c81490016000c01f80010d760d3c1ae800f00d2053c02f80a10c2a00e41f187910f1207cc0f688d5112a001a00dc00100b2000c380863500361aec1a7800f00d257ec01191d302423d94a71401b80b2211c1f083e52aea0bec01091d3024206f446a859700be1612009c001003900360068034800701640014011a696011c733809f02fd000e00180a101920344069934b000a011c5564003804a0044023801b0006052400580130d7601541f083e500720bec03340138026002c0a48001001e16040de81bb0f22469487b892100724d1c08883b100820e0402640138d6e1ae443f80688007000400186b70d721ac4017400380220004009800500d21aec1f083e5211e0004849829507d21acc02d80330b86110c00140138022011c0128001004e003c2c081bd0f2251f4a198012804f004400d8057094d006e02380330002017c00780050d6e1aec0298065099a) (ReplayFast.packedGroup 1 0x31c002800700b2000c35a80008007000c9854001a13a0002003c7110001001637d80018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40526 : (runProg 6 (evenMask 217) (s40526,get4 s40526 0) p40526).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h42 h46 h64 h78 h79 h84 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s40526 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,(R (R Z7765 u28 28) u108 108),(R u1 Z3 1)⟩,⟨(R u1 Z814 1),(R Z4886 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1604 u79 79) u127 127),(R (R Z5704 u36 36) u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6751,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u84 Z181 84),Z4027,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1007 84),Z5299,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1815,(R (R Z5821 u45 45) u48 48),Z1815,Z1815⟩,⟨(R (R Z2900 u54 54) u64 64),Z6920,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4498 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),Z5412,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R Z6086 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3201 126),Z7204,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z574,(R (R Z4773 u38 38) u102 102),Z574,Z574⟩,⟨(R Z1364 u28 28),(R (R Z5604 u38 38) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2490,Z6474,Z2490,Z2490⟩,⟨Z3488,(R Z7448 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R Z5196 u36 36),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1655 u94 94),(R (R (R Z5729 u38 38) u45 45) u102 102),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2767 u125 125),(R Z6791 u116 116),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4218,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1053,(R (R Z5341 u38 38) u102 102),Z1053,Z1053⟩,⟨Z1911,(R Z5841 u48 48),Z1911,Z1911⟩,⟨(R u57 Z2941 57),Z7003,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4534 u38 38) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1210,Z1210⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨Z3319,Z7247,Z3319,Z3319⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z4802 u38 38) u102 102),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1386,(R Z5633 u48 48),Z1386,Z1386⟩,⟨(R u121 Z2541 121),(R Z6542 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3528,(R Z7568 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z902 84),Z5241,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R (R Z5745 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2830,(R Z6852 u108 108),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R Z4310 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1103,(R (R Z5364 u38 38) u102 102),Z1103,Z1103⟩,⟨(R u7 Z1996 7),Z5866,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7047,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z500,Z4614,Z500,Z500⟩,⟨Z1235,(R Z5484 u45 45),Z1235,Z1235⟩,⟨(R Z2240 u108 108),Z6318,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3372,(R Z7279 u108 108),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4836,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1430,(R (R (R Z5660 u36 36) u38 38) u102 102),Z1430,Z1430⟩,⟨(R Z2607 u116 116),(R Z6646 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3574,(R Z7627 u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z942 u20 20),(R (R Z5264 u38 38) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1782,(R (R Z5801 u48 48) u127 127),Z1782,Z1782⟩,⟨Z2857,Z6890,Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),(R Z4423 u36 36),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R Z5392 u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2056 u36 36) u38 38) u48 48),Z5998,(R (R (R Z2056 u36 36) u38 38) u48 48),(R (R (R Z2056 u36 36) u38 38) u48 48)⟩,⟨(R u121 Z3058 121),(R (R Z7133 u28 28) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z546,Z4683,Z546,Z546⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5508 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2418,(R Z6394 u116 116),Z2418,Z2418⟩,⟨Z3428,(R Z7339 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z781 u14 14) u48 48),(R (R Z4855 u38 38) u102 102),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5688 u36 36) u48 48),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2656,Z6725,Z2656,Z2656⟩,⟨Z3645,(R Z7732 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3756,Z7781,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z4890,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5717 u38 38) u45 45) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6755,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z185,Z4035,Z185,Z185⟩,⟨(R u84 Z1017 84),Z5307,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1848,(R Z5825 u45 45),Z1848,Z1848⟩,⟨Z2908,Z6939,Z2908,Z2908⟩⟩,⟨⟨Z387,(R (R Z4510 u36 36) u127 127),Z387,Z387⟩,⟨Z1184,(R (R Z5432 u38 38) u102 102),Z1184,Z1184⟩,⟨(R u121 Z2128 121),Z6114,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7218,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z580,Z4779,Z580,Z580⟩,⟨Z1369,(R Z5618 u48 48),Z1369,Z1369⟩,⟨(R (R Z2503 u108 108) u110 110),Z6490,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3498,(R Z7472 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z882,(R Z5210 u36 36),Z882,Z882⟩,⟨(R u1 Z1663 1),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2800 126),(R Z6808 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R Z270 u38 38),Z4243,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u93 Z1060 93),Z5347,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1921 u102 102),(R (R Z5846 u48 48) u127 127),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2949 121),(R Z7025 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u42 Z456 42),(R (R Z4543 u38 38) u102 102),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1217,(R (R Z5460 u38 38) u102 102),Z1217,Z1217⟩,⟨Z2213,(R Z6194 u28 28),Z2213,Z2213⟩,⟨Z3326,(R Z7254 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4809,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1391,Z5639,Z1391,Z1391⟩,⟨(R u121 Z2548 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3545,Z7587,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),(R Z5249 u36 36),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u42 Z1720 42),(R (R (R Z5749 u38 38) u102 102) u127 127),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2837,(R Z6867 u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4327 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,(R (R Z5368 u38 38) u102 102),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z5870 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z517,(R Z4637 u45 45),Z517,Z517⟩,⟨(R u57 Z1250 57),(R Z5489 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2252,(R Z6342 u116 116),Z2252,Z2252⟩,⟨Z3378,(R (R Z7288 u108 108) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4842 u36 36) u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1435 84),(R Z5674 u36 36),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2612 u116 116),(R Z6666 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3610,(R (R Z7650 u28 28) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3886,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z948 84),Z5283,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1790 u36 36),Z5805,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2872 u127 127),Z6894,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4436,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R (R Z5396 u45 45) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2073,(R Z6014 u108 108),Z2073,Z2073⟩,⟨Z3071,(R Z7159 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z551,Z4697,Z551,Z551⟩,⟨Z1317,(R (R Z5591 u36 36) u48 48),Z1317,Z1317⟩,⟨(R Z2426 u48 48),(R Z6410 u28 28),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3439,Z7399,Z3439,Z3439⟩⟩,⟨⟨(R u78 Z795 78),(R Z4869 u48 48),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1553,(R (R (R Z5692 u36 36) u48 48) u127 127),Z1553,Z1553⟩,⟨(R Z2660 u116 116),Z6733,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3661,(R (R Z7739 u28 28) u116 116),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R (R Z7813 u108 108) u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z840 65),Z4895,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1639,(R (R Z5721 u38 38) u102 102),Z1639,Z1639⟩,⟨Z2746,(R Z6762 u116 116),Z2746,Z2746⟩⟩,⟨⟨Z194,Z4190,Z194,Z194⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5315 u36 36),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1867 u116 116),(R Z5830 u45 45),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2924,Z6965,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4522 u38 38) u45 45) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R (R (R Z5443 u36 36) u38 38) u102 102),Z1197,Z1197⟩,⟨(R u42 Z2145 42),(R Z6130 u28 28),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u126 Z3302 126),(R Z7225 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z589,Z4786,Z589,Z589⟩,⟨Z1374,Z5623,Z1374,Z1374⟩,⟨(R u57 Z2509 57),Z6506,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3505,(R Z7488 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3821,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z5215 u48 48),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R Z6825 u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4270 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1076,(R Z5354 u36 36),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5851 u48 48) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7038,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z477 78),(R (R (R Z4549 u38 38) u102 102) u127 127),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1222,Z5475,Z1222,Z1222⟩,⟨Z2232,Z6230,Z2232,Z2232⟩,⟨Z3339,(R Z7261 u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4827 u38 38) u102 102),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1422 84),(R Z5649 u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2564,(R Z6594 u116 116),Z2564,Z2564⟩,⟨Z3550,(R Z7591 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R Z5255 u36 36),Z910,Z910⟩,⟨Z1754,(R Z5790 u45 45),Z1754,Z1754⟩,⟨Z2843,(R Z6880 u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z325 71),Z4347,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5372 u38 38) u102 102) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5958,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),(R Z7078 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z523,(R (R Z4648 u45 45) u127 127),Z523,Z523⟩,⟨(R u121 Z1270 121),Z5495,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2334,(R Z6362 u28 28),Z2334,Z2334⟩,⟨Z3385,Z7321,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z722 7),(R Z4846 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1439,(R (R Z5679 u36 36) u127 127),Z1439,Z1439⟩,⟨Z2623,Z6686,Z2623,Z2623⟩,⟨Z3615,(R Z7687 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z961,(R Z5287 u45 45),Z961,Z961⟩,⟨Z1796,(R Z5810 u127 127),Z1796,Z1796⟩,⟨(R Z2876 u127 127),Z6898,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4470 u36 36) u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R (R Z5402 u48 48) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u102 102),Z6030,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7176,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z559,(R Z4719 u127 127),Z559,Z559⟩,⟨Z1338,(R Z5595 u36 36),Z1338,Z1338⟩,⟨Z2438,Z6430,Z2438,Z2438⟩,⟨Z3446,(R Z7421 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z799 78),Z4873,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1562,(R Z5696 u36 36),Z1562,Z1562⟩,⟨(R Z2664 u116 116),Z6739,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3690,(R (R Z7750 u28 28) u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3784,(R (R Z7844 u108 108) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R Z4900 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1649,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1649,Z1649⟩,⟨Z2758,(R Z6775 u108 108),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4209 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,(R Z5320 u48 48),Z1046,Z1046⟩,⟨Z1871,(R Z5835 u45 45),Z1871,Z1871⟩,⟨Z2928,(R Z6990 u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4526 u38 38) u48 48) u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1204 u20 20),(R Z5451 u36 36),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R Z6154 u108 108),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u126 Z3306 126),Z7240,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4792 u48 48),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1378,(R Z5628 u45 45),Z1378,Z1378⟩,⟨(R u57 Z2524 57),Z6522,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3521,(R Z7520 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z894 84),(R Z5235 u36 36),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),(R (R Z5741 u38 38) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2826,(R Z6841 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),Z4291,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5358 u36 36),Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5860,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z7042,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4599,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1226 84),(R Z5480 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2236 u108 108),Z6298,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3353,(R Z7274 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4832,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1426,(R (R (R (R Z5656 u36 36) u38 38) u48 48) u102 102),Z1426,Z1426⟩,⟨(R (R Z2585 u54 54) u58 58),Z6630,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3566,(R (R Z7595 u28 28) u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z935,(R (R (R Z5260 u38 38) u45 45) u102 102),Z935,Z935⟩,⟨(R Z1762 u106 106),(R (R Z5795 u45 45) u127 127),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2850,Z6886,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z332 71),Z4362,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),Z5388,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2030,Z5978,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R Z7105 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4663 u48 48),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u121 Z1277 121),Z5500,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6378,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3422,Z7332,Z3422,Z3422⟩⟩,⟨⟨Z764,(R (R (R Z4851 u38 38) u45 45) u102 102),Z764,Z764⟩,⟨(R u93 Z1485 93),(R (R Z5684 u36 36) u45 45),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2637,(R Z6710 u116 116),Z2637,Z2637⟩,⟨Z3633,(R (R Z7695 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4008 u38 38) u102 102),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z5293 u48 48),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1805,(R Z5816 u127 127),Z1805,Z1805⟩,⟨Z2885,Z6904,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4485 u36 36) u48 48),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5407 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z6062 u28 28),Z2083,Z2083⟩,⟨(R Z3120 u108 108),Z7199,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4727 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1355,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1355,Z1355⟩,⟨(R (R Z2452 u79 79) u127 127),Z6450,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3470,Z7443,Z3470,Z3470⟩⟩,⟨⟨Z803,(R Z4880 u45 45),Z803,Z803⟩,⟨(R u93 Z1580 93),(R Z5700 u36 36),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2671,Z6747,Z2671,Z2671⟩,⟨Z3708,(R Z7754 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R (R Z7766 u28 28) u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4887 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,(R Z5705 u36 36),Z1606,Z1606⟩,⟨(R (R Z2692 u20 20) u36 36),Z6752,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨Z182,Z4032,Z182,Z182⟩,⟨(R u84 Z1008 84),Z5301,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1816,(R (R (R Z5822 u45 45) u48 48) u127 127),Z1816,Z1816⟩,⟨(R (R Z2902 u54 54) u64 64),Z6926,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4502 u36 36),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),Z5415,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z6094 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3204 126),Z7215,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z575,Z4775,Z575,Z575⟩,⟨(R Z1365 u28 28),(R (R Z5605 u38 38) u102 102),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2500,(R Z6478 u108 108),Z2500,Z2500⟩,⟨Z3489,(R (R Z7449 u28 28) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R (R Z5197 u38 38) u102 102),Z859,Z859⟩,⟨(R Z1656 u94 94),(R (R (R Z5730 u38 38) u45 45) u102 102),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2769 u125 125),Z6793,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z247,(R Z4221 u45 45),Z247,Z247⟩,⟨(R u93 Z1054 93),Z5343,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1914,(R (R Z5842 u48 48) u127 127),Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z7016,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z436,(R (R Z4535 u38 38) u102 102),Z436,Z436⟩,⟨Z1212,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1212,Z1212⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),Z4804,(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1388,(R Z5635 u48 48),Z1388,Z1388⟩,⟨(R u121 Z2542 121),(R Z6546 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3530,(R Z7576 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z903 84),Z5243,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R (R (R Z5746 u38 38) u102 102) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2832,(R Z6854 u116 116),Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),(R Z4311 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1105,(R (R (R Z5365 u38 38) u45 45) u102 102),Z1105,Z1105⟩,⟨(R u7 Z1997 7),(R Z5867 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7049 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z503,(R Z4618 u127 127),Z503,Z503⟩,⟨(R u57 Z1239 57),(R Z5485 u45 45),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2241,Z6322,Z2241,Z2241⟩,⟨Z3373,Z7284,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4838 u36 36) u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1431 84),(R (R (R Z5661 u36 36) u38 38) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2608 u116 116),Z6650,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3575,(R (R Z7628 u108 108) u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R (R Z5265 u38 38) u102 102),Z943,Z943⟩,⟨(R Z1787 u36 36),Z5802,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2858,(R Z6891 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4426 u38 38) u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R Z5393 u45 45),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,Z6002,Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R Z7141 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z547,Z4686,Z547,Z547⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5587 u36 36) u38 38) u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2420,Z6398,Z2420,Z2420⟩,⟨Z3430,Z7345,Z3430,Z3430⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z4856 u38 38) u102 102),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5689 u36 36) u48 48),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2657,(R Z6727 u108 108),Z2657,Z2657⟩,⟨Z3647,(R Z7734 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3757,(R Z7791 u108 108),(R u1 Z11 1)⟩,⟨(R u1 Z825 1),Z4891,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5718 u38 38) u48 48) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6758,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z186 84),Z4038,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5309 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1851,(R (R Z5827 u45 45) u127 127),Z1851,Z1851⟩,⟨Z2913,Z6940,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4511 u36 36) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1186,Z5434,Z1186,Z1186⟩,⟨(R u42 Z2138 42),Z6118,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7220,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z583,Z4781,Z583,Z583⟩,⟨Z1370,Z5619,Z1370,Z1370⟩,⟨(R Z2504 u110 110),(R Z6494 u28 28),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3500,Z7482,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z884,(R (R Z5211 u38 38) u102 102),Z884,Z884⟩,⟨(R u1 Z1666 1),(R (R (R Z5734 u38 38) u48 48) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2803 126),(R Z6814 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),(R Z4250 u127 127),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R u93 Z1064 93),Z5348,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1922 u102 102),(R Z5847 u48 48),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2951 121),Z7026,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z467 78),(R (R Z4546 u38 38) u102 102),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1219 84),(R (R Z5461 u38 38) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2226,Z6202,Z2226,Z2226⟩,⟨Z3333,(R (R Z7255 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u78 Z632 78),Z4810,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1392,Z5640,Z1392,Z1392⟩,⟨(R u121 Z2550 121),(R Z6566 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3546,(R Z7588 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z907,(R (R Z5250 u36 36) u45 45),Z907,Z907⟩,⟨(R u42 Z1732 42),(R (R Z5750 u38 38) u102 102),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2838,(R Z6870 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z319 71),Z4334,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R (R Z5369 u38 38) u102 102),Z1114,Z1114⟩,⟨(R u71 Z2013 71),(R Z5871 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7055,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z518,(R Z4640 u45 45),Z518,Z518⟩,⟨(R u57 Z1251 57),(R Z5491 u48 48),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u42 Z2258 42),Z6350,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3380,(R Z7289 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z716 7),(R Z4843 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1436,(R Z5676 u36 36),Z1436,Z1436⟩,⟨Z2613,Z6670,Z2613,Z2613⟩,⟨Z3611,Z7661,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3982,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),(R Z5284 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1791,(R Z5806 u127 127),Z1791,Z1791⟩,⟨(R Z2873 u127 127),Z6895,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4441 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5397 u48 48),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,Z6018,Z2074,Z2074⟩,⟨Z3079,(R Z7163 u108 108),Z3079,Z3079⟩⟩,⟨⟨Z553,Z4702,Z553,Z553⟩,⟨Z1328,(R Z5592 u36 36),Z1328,Z1328⟩,⟨Z2428,Z6414,Z2428,Z2428⟩,⟨Z3441,Z7400,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z796 78),Z4870,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1558,(R Z5693 u36 36),Z1558,Z1558⟩,⟨(R Z2661 u116 116),Z6736,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3663,(R Z7740 u28 28),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3778,(R Z7817 u116 116),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),Z4896,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1640,(R (R Z5722 u38 38) u102 102),Z1640,Z1640⟩,⟨Z2748,Z6763,Z2748,Z2748⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4191,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5316 u38 38) u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5831 u45 45) u127 127),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R Z2925 u116 116),Z6976,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4523 u38 38) u45 45) u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1198,(R Z5448 u36 36),Z1198,Z1198⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6138,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u126 Z3303 126),Z7227,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z593,(R Z4787 u36 36),Z593,Z593⟩,⟨Z1375,(R Z5624 u127 127),Z1375,Z1375⟩,⟨(R u57 Z2512 57),Z6510,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3506,(R Z7491 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z888 u20 20),Z5216,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1689 65),(R (R Z5738 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2816 126),Z6831,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4271 u38 38) u102 102),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1077,(R (R Z5355 u36 36) u45 45),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5856 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7039,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z478 78),(R (R (R Z4551 u38 38) u102 102) u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1223,Z5476,Z1223,Z1223⟩,⟨Z2233,(R Z6254 u28 28),Z2233,Z2233⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z680 78),Z4829,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1423,Z5650,Z1423,Z1423⟩,⟨Z2576,(R Z6614 u108 108),Z2576,Z2576⟩,⟨Z3551,(R Z7592 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R Z5256 u36 36),Z915,Z915⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5791 u45 45),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2847,(R Z6883 u116 116),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z326 71),Z4350,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1124 u94 94),(R Z5383 u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5962,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z7080 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z529,(R Z4649 u48 48),Z529,Z529⟩,⟨(R u121 Z1271 121),Z5496,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2336,Z6366,Z2336,Z2336⟩,⟨Z3386,(R Z7322 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z723 7),(R Z4847 u36 36),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1440 84),(R (R (R Z5680 u36 36) u45 45) u48 48),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2632,(R Z6690 u108 108),Z2632,Z2632⟩,⟨Z3616,(R Z7688 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,(R Z4002 u36 36),Z141,Z141⟩,⟨Z969,(R Z5288 u45 45),Z969,Z969⟩,⟨Z1797,(R Z5813 u127 127),Z1797,Z1797⟩,⟨(R Z2877 u127 127),(R Z6899 u116 116),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4471 u36 36) u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),Z5403,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u102 102),Z6046,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7192 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z561,Z4721,Z561,Z561⟩,⟨(R Z1339 u94 94),(R Z5596 u36 36),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2449 u79 79),(R Z6434 u108 108),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3447,Z7423,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z800 78),(R Z4875 u127 127),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1563,(R (R Z5697 u36 36) u127 127),Z1563,Z1563⟩,⟨Z2665,Z6742,Z2665,Z2665⟩,⟨Z3691,(R Z7751 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R (R Z7849 u108 108) u116 116),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4901,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1652,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1652,Z1652⟩,⟨Z2761,Z6781,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4210 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1048 u29 29),Z5324,(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5836 u45 45) u127 127),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2929 u116 116),(R Z6992 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4527 u38 38) u48 48) u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R Z5452 u36 36),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z6162 u116 116),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨(R Z3315 u127 127),Z7243,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4794,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1379,(R Z5629 u45 45),Z1379,Z1379⟩,⟨(R u57 Z2525 57),(R Z6526 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3522,(R Z7524 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3828,Z35,Z35⟩,⟨Z897,(R (R Z5236 u38 38) u102 102),Z897,Z897⟩,⟨(R u65 Z1698 65),(R (R (R Z5742 u38 38) u102 102) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2827,(R (R Z6844 u28 28) u108 108),Z2827,Z2827⟩⟩,⟨⟨(R u7 Z308 7),Z4302,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5360 u36 36),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R Z5861 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),(R Z7043 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z493,Z4600,Z493,Z493⟩,⟨(R u84 Z1227 84),(R (R Z5481 u45 45) u48 48),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2237 u108 108),Z6302,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3355,Z7275,Z3355,Z3355⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4833,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1427,(R (R (R Z5657 u36 36) u38 38) u102 102),Z1427,Z1427⟩,⟨(R (R Z2586 u54 54) u58 58),Z6634,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3568,(R Z7596 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5261 u38 38) u48 48) u102 102),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5796 u48 48),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2852,Z6887,Z2852,Z2852⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4366 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1129,(R Z5389 u127 127),Z1129,Z1129⟩,⟨(R (R (R Z2052 u36 36) u38 38) u48 48),Z5986,(R (R (R Z2052 u36 36) u38 38) u48 48),(R (R (R Z2052 u36 36) u38 38) u48 48)⟩,⟨(R u121 Z3046 121),Z7112,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z543,(R (R Z4671 u48 48) u127 127),Z543,Z543⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5502 u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6382,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3424,Z7335,Z3424,Z3424⟩⟩,⟨⟨Z775,(R (R (R Z4852 u38 38) u48 48) u102 102),Z775,Z775⟩,⟨(R u93 Z1487 93),(R (R Z5685 u36 36) u45 45),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2651,Z6713,Z2651,Z2651⟩,⟨Z3635,(R Z7696 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4014,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z1001 84),(R Z5294 u48 48),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1808,(R (R Z5817 u45 45) u48 48),Z1808,Z1808⟩,⟨Z2888,Z6905,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4486 u36 36) u48 48),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),Z5409,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6074,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7200 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4730 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1358,(R (R (R Z5601 u38 38) u48 48) u102 102),Z1358,Z1358⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6454 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3471,(R Z7444 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z804,(R (R Z4882 u45 45) u127 127),Z804,Z804⟩,⟨(R u93 Z1581 93),(R (R Z5701 u36 36) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2677,Z6748,Z2677,Z2677⟩,⟨Z3713,(R Z7762 u28 28),Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R (R Z7768 u28 28) u116 116),(R u1 Z5 1)⟩,⟨(R u1 Z819 1),(R (R Z4888 u48 48) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1614,(R (R Z5706 u36 36) u127 127),Z1614,Z1614⟩,⟨Z2719,Z6753,Z2719,Z2719⟩⟩,⟨⟨(R u84 Z183 84),Z4033,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1010 84),(R Z5302 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1817,(R Z5823 u45 45),Z1817,Z1817⟩,⟨(R (R Z2904 u54 54) u64 64),Z6934,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4506 u36 36),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,(R Z5416 u127 127),Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z6102,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7216,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z577,(R Z4777 u48 48),Z577,Z577⟩,⟨(R Z1366 u28 28),(R (R Z5606 u38 38) u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2501 u108 108) u110 110),Z6482,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3491,(R (R Z7451 u28 28) u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3800,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,(R Z5200 u45 45),Z864,Z864⟩,⟨(R Z1658 u94 94),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2770 u125 125),Z6794,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z268 u14 14),Z4231,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1056,(R Z5344 u45 45),Z1056,Z1056⟩,⟨(R Z1919 u102 102),(R Z5843 u48 48),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2947 57),(R Z7023 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z440,(R (R Z4539 u38 38) u102 102),Z440,Z440⟩,⟨(R u84 Z1213 84),(R (R Z5458 u38 38) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,Z6186,Z2207,Z2207⟩,⟨Z3322,(R Z7251 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z624 u14 14) u29 29) u45 45),Z4807,(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R Z624 u14 14) u29 29) u45 45)⟩,⟨Z1389,(R (R Z5637 u48 48) u127 127),Z1389,Z1389⟩,⟨(R u121 Z2544 121),(R Z6550 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3531,Z7577,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3839,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z904 84),(R Z5246 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,(R (R Z5747 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2834,(R Z6865 u108 108),Z2834,Z2834⟩⟩,⟨⟨(R u7 Z316 7),(R Z4322 u36 36),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1106,(R (R (R Z5366 u38 38) u48 48) u102 102),Z1106,Z1106⟩,⟨(R u71 Z2007 71),(R Z5868 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,(R Z7051 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z514,(R Z4627 u45 45),Z514,Z514⟩,⟨(R u57 Z1244 57),(R (R Z5487 u45 45) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u42 Z2245 42),Z6330,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3375,(R Z7285 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),(R Z4840 u36 36),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1432,(R (R (R (R Z5662 u36 36) u38 38) u102 102) u127 127),Z1432,Z1432⟩,⟨(R Z2610 u116 116),Z6654,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3579,(R Z7632 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5266 u38 38) u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1788 u36 36),Z5803,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2863,Z6892,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4427 u38 38) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R Z5394 u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2062,Z6006,Z2062,Z2062⟩,⟨(R u121 Z3060 121),(R Z7150 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z548,(R Z4690 u127 127),Z548,Z548⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5589 u36 36),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6402,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3433,Z7347,Z3433,Z3433⟩⟩,⟨⟨(R Z783 u48 48),(R (R Z4857 u38 38) u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5690 u36 36) u48 48),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2658,Z6731,Z2658,Z2658⟩,⟨Z3649,(R Z7736 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R (R Z7792 u108 108) u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z827 1),Z4892,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1637,(R (R Z5719 u38 38) u102 102),Z1637,Z1637⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6760 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u84 Z187 84),Z4042,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5310,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1857,(R Z5828 u45 45),Z1857,Z1857⟩,⟨Z2914,(R Z6957 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4519 u38 38) u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1191,Z5437,Z1191,Z1191⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6122,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7223 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z584,Z4782,Z584,Z584⟩,⟨Z1372,Z5620,Z1372,Z1372⟩,⟨(R (R Z2506 u108 108) u110 110),Z6498,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3501,(R Z7483 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),Z5213,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1668 1),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u126 Z2807 126),Z6818,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u78 Z287 78),(R Z4251 u127 127),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u93 Z1067 93),(R Z5351 u127 127),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1923,(R (R Z5849 u48 48) u127 127),Z1923,Z1923⟩,⟨(R u121 Z2952 121),(R (R Z7032 u108 108) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z469,(R (R Z4547 u38 38) u102 102),Z469,Z469⟩,⟨(R u84 Z1220 84),(R (R Z5462 u38 38) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2228,(R Z6218 u108 108),Z2228,Z2228⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),Z4811,(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨Z1393,Z5641,Z1393,Z1393⟩,⟨(R u121 Z2551 121),Z6570,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3547,(R Z7589 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R (R Z5251 u36 36) u48 48),Z908,Z908⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z5751 u38 38) u102 102) u127 127),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2839,(R Z6878 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R Z4338 u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R (R Z5370 u38 38) u102 102),Z1118,Z1118⟩,⟨(R u71 Z2016 71),(R Z5872 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7056,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z519,(R (R Z4646 u45 45) u127 127),Z519,Z519⟩,⟨(R u121 Z1265 121),(R (R Z5493 u48 48) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2267 u36 36) u48 48),Z6354,(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨Z3382,(R Z7290 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z719 7),(R Z4844 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1437 84),(R Z5677 u36 36),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2619,(R Z6674 u108 108),Z2619,Z2619⟩,⟨Z3613,(R Z7674 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3986,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5285 u45 45) u48 48),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1793,Z5808,Z1793,Z1793⟩,⟨Z2874,Z6896,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z342 7),(R Z4443 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5398 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2075,(R Z6022 u116 116),Z2075,Z2075⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7169 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z555,(R Z4706 u127 127),Z555,Z555⟩,⟨(R Z1336 u94 94),(R Z5593 u36 36),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2429,Z6418,Z2429,Z2429⟩,⟨Z3443,Z7411,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z797 78),Z4871,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1559,(R Z5694 u36 36),Z1559,Z1559⟩,⟨(R Z2662 u116 116),Z6737,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3670,(R Z7748 u28 28),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3780,(R (R Z7828 u108 108) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R Z4897 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1641,(R (R Z5723 u38 38) u102 102),Z1641,Z1641⟩,⟨Z2755,Z6768,Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4206 u36 36),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,Z5318,Z1023,Z1023⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5832 u45 45),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R Z2926 u116 116),(R Z6980 u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4524 u38 38) u45 45) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1202,(R Z5449 u36 36),Z1202,Z1202⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6142,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u126 Z3304 126),(R Z7228 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4788 u38 38) u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1376,(R Z5626 u45 45),Z1376,Z1376⟩,⟨(R u57 Z2518 57),Z6514,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3517,(R Z7508 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3824,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),Z5220,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),(R (R Z5739 u38 38) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2821 u102 102),(R Z6835 u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 Z304 7),Z4278,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1079,(R (R Z5356 u36 36) u48 48),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z5857,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7040,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z480,(R Z4591 u45 45),Z480,Z480⟩,⟨Z1224,Z5478,Z1224,Z1224⟩,⟨Z2234,(R Z6286 u116 116),Z2234,Z2234⟩,⟨Z3351,(R Z7263 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z683 78),(R Z4830 u45 45),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1424,(R (R (R Z5654 u36 36) u38 38) u102 102),Z1424,Z1424⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z6622 u116 116),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3563,(R (R Z7593 u28 28) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5257 u36 36) u127 127),Z917,Z917⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5792 u45 45),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2848,Z6884,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),Z4358,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),Z5384,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5970,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),(R Z7093 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z535,(R Z4651 u48 48),Z535,Z535⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5497,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6370,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3388,Z7324,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4848 u36 36) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1443,(R (R Z5681 u36 36) u45 45),Z1443,Z1443⟩,⟨Z2634,(R (R Z6694 u108 108) u116 116),Z2634,Z2634⟩,⟨Z3619,(R Z7692 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4005 u38 38) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z997 84),(R Z5289 u45 45),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1799,Z5814,Z1799,Z1799⟩,⟨Z2878,Z6900,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z362 71),(R Z4478 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),Z5405,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u102 102),Z6054,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7193,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z564,Z4722,Z564,Z564⟩,⟨(R Z1340 u94 94),(R (R Z5597 u36 36) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z6442 u116 116),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3449,Z7428,Z3449,Z3449⟩⟩,⟨⟨Z801,(R (R Z4876 u45 45) u48 48),Z801,Z801⟩,⟨(R Z1574 u29 29),(R Z5698 u36 36),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2667,(R Z6744 u108 108),Z2667,Z2667⟩,⟨Z3694,(R (R Z7752 u28 28) u116 116),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,(R (R Z7851 u108 108) u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z4902 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1653 u94 94),(R (R (R Z5727 u38 38) u45 45) u102 102),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2764,(R Z6783 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4211 u38 38) u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1049 u29 29),Z5325,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1897 u45 45),(R (R Z5837 u45 45) u127 127),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R Z2930 u116 116),(R (R Z6997 u28 28) u108 108),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4529 u38 38) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R (R Z5453 u36 36) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2189,Z6166,Z2189,Z2189⟩,⟨Z3317,(R Z7244 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z598 u108 108),Z4796,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1384,(R (R Z5631 u45 45) u127 127),Z1384,Z1384⟩,⟨(R u121 Z2535 121),Z6530,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3524,(R (R Z7529 u28 28) u116 116),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z899,Z5238,Z899,Z899⟩,⟨(R u65 Z1700 65),(R (R Z5743 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2828,(R (R Z6846 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z309 7),Z4303,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5361 u36 36),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z5862 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7044,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z497,Z4602,Z497,Z497⟩,⟨Z1228,(R Z5482 u45 45),Z1228,Z1228⟩,⟨(R Z2238 u108 108),Z6306,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R Z7276 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4834,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u84 Z1428 84),(R (R (R Z5658 u36 36) u38 38) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2596,(R Z6638 u108 108),Z2596,Z2596⟩,⟨Z3570,Z7604,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),(R (R Z5262 u38 38) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5799 u48 48),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2854,Z6888,Z2854,Z2854⟩⟩,⟨⟨Z334,(R Z4367 u127 127),Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5390 u45 45) u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5990 u28 28),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u121 Z3047 121),(R Z7114 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4679,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5506,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2347 u125 125),(R Z6386 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3425,Z7336,Z3425,Z3425⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4853 u38 38) u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u93 Z1490 93),(R (R (R Z5686 u36 36) u45 45) u127 127),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2652,Z6716,Z2652,Z2652⟩,⟨Z3642,Z7717,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4025,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5296 u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1813,(R (R Z5818 u45 45) u48 48),Z1813,Z1813⟩,⟨Z2897,Z6906,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z366 71),(R Z4490 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),Z5410,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z6078,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3123 u108 108) u116 116),Z7202,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R Z572 u28 28),Z4771,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1362 u28 28),(R (R Z5602 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2488,Z6458,Z2488,Z2488⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z809 u79 79),(R Z4883 u48 48),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1584,(R Z5702 u36 36),Z1584,Z1584⟩,⟨(R (R Z2689 u20 20) u36 36),Z6749,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,⟨Z3716,(R (R Z7763 u28 28) u108 108),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,Z7779,(R u1 Z6 1)⟩,⟨(R u1 Z821 1),Z4889,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5707 u36 36) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z6754 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u84 Z184 84),Z4034,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),Z5305,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1845,(R Z5824 u45 45),Z1845,Z1845⟩,⟨Z2907,(R Z6936 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z386,(R (R Z4509 u36 36) u127 127),Z386,Z386⟩,⟨Z1182,(R Z5431 u36 36),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z6110,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3231,(R Z7217 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z578,Z4778,Z578,Z578⟩,⟨Z1368,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1368,Z1368⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6486 u116 116),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3495,(R Z7452 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,(R Z5207 u127 127),Z873,Z873⟩,⟨Z1659,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1659,Z1659⟩,⟨(R Z2771 u125 125),Z6795,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4239,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u93 Z1058 93),Z5346,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1920 u102 102),(R Z5844 u48 48),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7024,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4542 u38 38) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u84 Z1215 84),(R (R Z5459 u38 38) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2212,Z6190,Z2212,Z2212⟩,⟨Z3325,(R (R Z7253 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4808,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1390,Z5638,Z1390,Z1390⟩,⟨(R u121 Z2547 121),(R (R Z6554 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3534,(R Z7578 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5247 u36 36) u38 38) u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R (R Z5748 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2836,Z6866,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4326 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1108,(R (R Z5367 u38 38) u102 102),Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z5869,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7052,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z515,(R Z4628 u45 45),Z515,Z515⟩,⟨(R u57 Z1245 57),(R Z5488 u48 48),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2246 42),(R Z6334 u108 108),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3376,(R Z7287 u108 108),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4841 u36 36) u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1434 84),(R (R Z5673 u36 36) u48 48),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2611,(R Z6658 u108 108),Z2611,Z2611⟩,⟨Z3609,(R Z7641 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z947 84),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1789 u36 36),Z5804,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2864,Z6893,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z339 7),Z4434,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5395 u45 45),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z6010,Z2064,Z2064⟩,⟨(R Z3069 u127 127),(R Z7156 u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z550,(R Z4691 u127 127),Z550,Z550⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5590 u36 36) u45 45),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6406,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3437,Z7398,Z3437,Z3437⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4868 u45 45),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5691 u36 36) u48 48),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2659,Z6732,Z2659,Z2659⟩,⟨Z3651,(R (R Z7737 u28 28) u108 108),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3775,(R Z7796 u116 116),(R u1 Z13 1)⟩,⟨(R u1 Z828 1),(R Z4893 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1638,(R (R Z5720 u38 38) u102 102),Z1638,Z1638⟩,⟨(R (R Z2744 u54 54) u61 61),Z6761,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z189,(R Z4046 u127 127),Z189,Z189⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5311 u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5829 u45 45),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2920,(R Z6961 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1196,Z5441,Z1196,Z1196⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6126,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨(R u126 Z3301 126),Z7224,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z586,(R Z4783 u127 127),Z586,Z586⟩,⟨Z1373,Z5622,Z1373,Z1373⟩,⟨Z2507,Z6502,Z2507,Z2507⟩,⟨Z3503,(R (R Z7484 u108 108) u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z886 u20 20),(R Z5214 u45 45),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1669 1),(R (R (R Z5736 u38 38) u48 48) u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2809 126),Z6823,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4266 u36 36),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1072,(R (R (R Z5352 u36 36) u38 38) u102 102),Z1072,Z1072⟩,⟨Z1977,(R Z5850 u48 48),Z1977,Z1977⟩,⟨(R u121 Z2953 121),(R Z7036 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4548 u38 38) u102 102),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1221 84),(R (R (R Z5463 u38 38) u102 102) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2230,(R Z6226 u116 116),Z2230,Z2230⟩,⟨Z3337,Z7258,Z3337,Z3337⟩⟩,⟨⟨(R u93 Z644 93),(R Z4826 u36 36),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1421,(R Z5642 u127 127),Z1421,Z1421⟩,⟨Z2560,Z6582,Z2560,Z2560⟩,⟨Z3548,(R Z7590 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z5253 u36 36),Z909,Z909⟩,⟨Z1741,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1741,Z1741⟩,⟨Z2840,(R (R Z6879 u108 108) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u71 Z322 71),Z4346,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1121,(R (R Z5371 u38 38) u102 102),Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5954,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z7057,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z522,(R (R Z4647 u45 45) u127 127),Z522,Z522⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5494,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2332,Z6358,Z2332,Z2332⟩,⟨Z3384,(R Z7292 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z720 7),(R Z4845 u36 36),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1438 84),(R Z5678 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2620,(R Z6682 u116 116),Z2620,Z2620⟩,⟨Z3614,(R Z7676 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3990,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z958,(R Z5286 u45 45),Z958,Z958⟩,⟨Z1794,Z5809,Z1794,Z1794⟩,⟨(R Z2875 u127 127),(R Z6897 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4469 u36 36) u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5400 u48 48),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2076,Z6026,Z2076,Z2076⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7172 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4711,Z557,Z557⟩,⟨(R Z1337 u94 94),(R Z5594 u36 36),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2432,Z6422,Z2432,Z2432⟩,⟨Z3445,(R Z7413 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z798 78),Z4872,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1560,(R Z5695 u36 36),Z1560,Z1560⟩,⟨(R Z2663 u116 116),(R Z6738 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3689,(R Z7749 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R (R Z7838 u108 108) u116 116),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z4898,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1642,(R (R (R Z5724 u38 38) u102 102) u127 127),Z1642,Z1642⟩,⟨Z2757,Z6771,Z2757,Z2757⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4207 u36 36),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1044 u29 29),(R Z5319 u45 45),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5833 u45 45),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R Z2927 u116 116),Z6986,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4525 u38 38) u48 48) u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5450 u36 36),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u42 Z2151 42),Z6150,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u126 Z3305 126),(R Z7234 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z595 u108 108),Z4790,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1377,(R Z5627 u45 45),Z1377,Z1377⟩,⟨(R u57 Z2521 57),(R Z6518 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3519,(R Z7510 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3825,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z5221 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),(R (R Z5740 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2825,(R Z6839 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R Z4284 u45 45),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1082,(R Z5357 u36 36),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5859 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z7041,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4594 u48 48),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1225 84),Z5479,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2235,Z6294,Z2235,Z2235⟩,⟨Z3352,Z7264,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z689 78),(R Z4831 u48 48),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u84 Z1425 84),(R (R (R (R Z5655 u36 36) u38 38) u45 45) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6626,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3564,(R Z7594 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z932,(R (R Z5259 u38 38) u102 102),Z932,Z932⟩,⟨(R Z1761 u102 102),(R Z5794 u45 45),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2849,Z6885,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z329 71),Z4359,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),Z5387,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5974,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z7097 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4659 u48 48),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 Z1276 121),(R Z5498 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6374,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3390,(R Z7328 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z758,(R (R Z4850 u38 38) u102 102),Z758,Z758⟩,⟨(R u93 Z1484 93),(R (R Z5682 u36 36) u45 45),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2635,(R Z6698 u108 108),Z2635,Z2635⟩,⟨Z3620,(R (R Z7693 u28 28) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4006 u38 38) u102 102),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z998 84),(R (R Z5291 u45 45) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1803,(R Z5815 u127 127),Z1803,Z1803⟩,⟨Z2884,Z6903,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4483 u36 36) u45 45),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),Z5406,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2081,Z6058,Z2081,Z2081⟩,⟨(R Z3119 u116 116),(R Z7198 u108 108),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4726 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1341,(R (R Z5599 u38 38) u102 102),Z1341,Z1341⟩,⟨(R (R Z2451 u79 79) u127 127),Z6446,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3469,Z7439,Z3469,Z3469⟩⟩,⟨⟨Z802,(R Z4877 u45 45),Z802,Z802⟩,⟨(R Z1579 u29 29),(R Z5699 u36 36),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2668,(R Z6746 u116 116),Z2668,Z2668⟩,⟨Z3696,(R Z7753 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R Z4903 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1654 u94 94),(R (R (R Z5728 u38 38) u45 45) u102 102),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2766 u125 125),(R Z6789 u108 108),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4212 u38 38) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1051 93),(R Z5340 u36 36),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1908,(R Z5839 u48 48),Z1908,Z1908⟩,⟨(R u57 Z2939 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4531 u38 38) u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R (R Z5455 u38 38) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2194,Z6174,Z2194,Z2194⟩,⟨Z3318,(R Z7246 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z599,(R Z4798 u127 127),Z599,Z599⟩,⟨Z1385,(R Z5632 u48 48),Z1385,Z1385⟩,⟨(R u121 Z2538 121),(R Z6538 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3527,(R (R Z7562 u108 108) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z901 84),(R Z5239 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),(R (R Z5744 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2829,(R Z6847 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u7 Z310 7),Z4306,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5362 u36 36) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5864,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7045,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z499,Z4610,Z499,Z499⟩,⟨Z1232,(R Z5483 u45 45),Z1232,Z1232⟩,⟨(R Z2239 u108 108),(R Z6310 u28 28),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3359,Z7277,Z3359,Z3359⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4835,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨(R u84 Z1429 84),(R (R (R Z5659 u36 36) u38 38) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2605,Z6642,Z2605,Z2605⟩,⟨Z3572,Z7615,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z941 u20 20),(R (R Z5263 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1765,(R Z5800 u48 48),Z1765,Z1765⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z335 7),(R Z4421 u36 36),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R Z5391 u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2055 u36 36) u48 48),Z5994,(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u121 Z3048 121),(R Z7124 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4682,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1288,(R Z5507 u127 127),Z1288,Z1288⟩,⟨Z2401,Z6390,Z2401,Z2401⟩,⟨Z3427,Z7337,Z3427,Z3427⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4854 u38 38) u102 102),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R Z5687 u36 36) u48 48),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2655,Z6720,Z2655,Z2655⟩,⟨Z3644,(R (R Z7728 u108 108) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4026,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1004 84),(R (R Z5297 u48 48) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1814,(R (R Z5820 u45 45) u48 48),Z1814,Z1814⟩,⟨(R (R Z2899 u54 54) u64 64),Z6911,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4494 u36 36),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R Z5411 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2099 57),Z6082,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3200 126),Z7203,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z573,(R Z4772 u36 36),Z573,Z573⟩,⟨(R Z1363 u28 28),(R (R Z5603 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2489,Z6462,Z2489,Z2489⟩,⟨Z3475,(R Z7447 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z811,(R Z4884 u48 48),Z811,Z811⟩,⟨(R u93 Z1590 93),(R Z5703 u36 36),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6750,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3722,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3722,Z3722⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40526 ok40526)
