import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s26804 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10201653334) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 123155772080156) (lf 12013887651) (lf 12013887651)) (node (lf 15369543813) (lf 126452293746774) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 936849888971980842) (lf 15906676909) (lf 15906676909))) (node (node (lf 1138699) (lf 1008911876090232843) (lf 1138699) (lf 1138699)) (node (lf 26941055131661) (lf 105565196386356) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 7674566185375712411656) (lf 14966989007) (lf 14966989007)) (node (lf 16712130743) (lf 999913472794493008) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 123154363039840) (lf 1204243) (lf 1204243)) (node (lf 3557187603) (lf 100064014549046) (lf 3557187603) (lf 3557187603)) (node (lf 122060489179290) (lf 828759097855049740) (lf 122060489179290) (lf 122060489179290)) (lf 3244321)) (node (node (lf 12684894365) (lf 1245270) (lf 12684894365) (lf 12684894365)) (node (lf 1548461) (lf 981894678385999944) (lf 1548461) (lf 1548461)) (node (lf 195719848542276) (lf 891813891624452122) (lf 195719848542276) (lf 195719848542276)) (lf 3342681))) (node (node (node (lf 1335429) (lf 981870489734168604) (lf 1335429) (lf 1335429)) (node (lf 11611185285) (lf 7379508371979579588652) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 1117012562812010586) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 909823887658270768) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 702640716170477700) (lf 1080973869248479243) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130303739076749) (lf 126455917625396) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573321) (lf 7010555456314998652936) (lf 123709085573321) (lf 123709085573321)) (lf 1720444884563640414)) (node (node (lf 1286297) (lf 10470227996) (lf 1286297) (lf 1286297)) (node (lf 12148170917) (lf 109964048269376) (lf 12148170917) (lf 12148170917)) (node (lf 105785658228184424664121374) (lf 7674755338759085572108) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440941)) (node (node (lf 14966595743) (lf 1008926173499752538) (lf 14966595743) (lf 14966595743)) (node (lf 12953575607) (lf 15435874390) (lf 12953575607) (lf 12953575607)) (node (lf 13208400242012120989734) (lf 936849888300892192) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3457383))) (node (node (node (lf 2483134469) (lf 819754097288069172) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 8633941012189639344172) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614601) (lf 9150666050922397696102) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175194321) (lf 108863999901766) (lf 16175194321) (lf 16175194321))) (node (node (lf 1695889) (lf 15704612970) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 8855473082258443518004) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 7674701293364533772296) (lf 14698569923) (lf 14698569923)) (lf 3482023)) (node (node (lf 6715326495144419672198) (lf 12080840756) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 12885934144) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288977) (lf 828759098526138390) (lf 6510288977) (lf 6510288977)) (lf 3309887)) (node (node (lf 123705863954589) (lf 1053968766843306086) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 136354475212896) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892553) (lf 101166076330020) (lf 1892553) (lf 1892553)) (lf 3252619))) (node (node (node (lf 319495) (lf 900819985864507399) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 1053936877918928940) (lf 1515657) (lf 1515657)) (node (lf 1053962173398212746) (lf 6051207670890045292552) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023603) (lf 8191246185913173721150) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 8456421387) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446929) (lf 8486403093894271664182) (lf 62126769446929) (lf 62126769446929)) (node (lf 53332287348809) (lf 8191291192222633558024) (lf 53332287348809) (lf 53332287348809)) (lf 3260687)) (node (node (lf 120407194837147) (lf 105563317518400) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 119860189937736) (lf 16711688377) (lf 16711688377)) (node (lf 7181475939) (lf 891795195497594902) (lf 7181475939) (lf 7181475939)) (lf 3342663)) (node (node (lf 8265006124671624773776) (lf 8264952078723155656732) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161584323) (lf 16644030584) (lf 14161584323) (lf 14161584323)) (node (lf 131407546245347) (lf 909828290939273254) (lf 131407546245347) (lf 131407546245347)) (lf 3539327)))) (node (node (node (node (lf 548869) (lf 131951596797963) (lf 548869) (lf 548869)) (node (lf 55528894275619) (lf 131951865233436) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687899719) (lf 8412724223781565628506) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574827) (lf 936849889374634032) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 614411) (lf 13422362631) (lf 614411) (lf 614411)) (node (lf 1351106279510458380) (lf 109963242962996) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 16040714443) (lf 7674584199774221926408) (lf 16040714443) (lf 16040714443)) (lf 206716307161176)) (node (node (lf 1269907) (lf 1080989262411497483) (lf 1269907) (lf 1269907)) (node (lf 12148170899) (lf 8486511180285328752694) (lf 12148170899) (lf 12148170899)) (node (lf 794653) (lf 792710506137124876) (lf 794653) (lf 794653)) (lf 3227941)) (node (node (lf 2214846487) (lf 15436284006) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 8486529204579442917448) (lf 12953559197) (lf 12953559197)) (node (lf 195719848296484) (lf 8191210137324945391642) (lf 195719848296484) (lf 195719848296484)) (lf 3318163))) (node (node (node (lf 1335431) (lf 900814488306286599) (lf 1335431) (lf 1335431)) (node (lf 15369281669) (lf 810742499382820908) (lf 15369281669) (lf 15369281669)) (node (lf 48933166964745) (lf 8634112177562782056544) (lf 48933166964745) (lf 48933166964745)) (node (lf 1080995317913796782) (lf 882809992917844030) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 139275) (lf 704523) (lf 139275) (lf 139275)) (node (lf 8707709976289488486540) (lf 12080627764) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132506252353681) (lf 7674638242969750470664) (lf 132506252353681) (lf 132506252353681)) (lf 17249018081)) (node (node (lf 12147990661) (lf 85772108546076) (lf 12147990661) (lf 12147990661)) (node (lf 1499191) (lf 8486403099391829803072) (lf 1499191) (lf 1499191)) (node (lf 1008928926708908190) (lf 936825694213242892) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211569)) (node (node (lf 12819095703) (lf 119856969007194) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 1032278) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 7674728328156437577760) (lf 16040911047) (lf 16040911047)) (lf 3457387))) (node (node (node (lf 1122437) (lf 12080701492) (lf 1122437) (lf 1122437)) (node (lf 11879637157) (lf 8412616112101741101100) (lf 11879637157) (lf 11879637157)) (node (lf 13490495625) (lf 1080992561886003306) (lf 13490495625) (lf 13490495625)) (node (lf 17248952529) (lf 111063023157322) (lf 17248952529) (lf 17248952529))) (node (node (lf 1302663) (lf 16643981323) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 7379562420672666271798) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721043) (lf 7305793433487435923464) (lf 52232775721043) (lf 52232775721043)) (lf 3227913)) (node (node (lf 819742003734659206) (lf 1080962876816883764) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639157) (lf 8412724209487914467392) (lf 12416639157) (lf 12416639157)) (node (lf 12986944728738332016672) (lf 855785094336987158) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3473729)) (node (node (lf 88521223381137) (lf 1080992563630833770) (lf 88521223381137) (lf 88521223381137)) (node (lf 7121298999747529801888) (lf 131956697071716) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1876169) (lf 891802892078989348) (lf 1876169) (lf 1876169)) (lf 3449251))) (node (node (node (lf 1368199) (lf 12214255627) (lf 1368199) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 9150566939844758159404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 7305586267904576503816) (lf 5436465227) (lf 5436465227)) (node (lf 135255098540210) (lf 7674737355146901635140) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5436088337) (lf 1053962168632688730) (lf 5436088337) (lf 5436088337)) (node (lf 106114751783085) (lf 12214517814) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054346977352) (lf 7453160222693544607756) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3211543)) (node (node (lf 14698143899) (lf 1080969473886650432) (lf 14698143899) (lf 14698143899)) (node (lf 12819341467) (lf 128656283091016) (lf 12819341467) (lf 12819341467)) (node (lf 6913024035) (lf 936831191771381782) (lf 6913024035) (lf 6913024035)) (lf 3162443)) (node (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1117012562409111638) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962027) (lf 1071957877524906022) (lf 131407411962027) (lf 131407411962027)) (lf 131950455947275)))) (node (node (node (node (lf 548875) (lf 810733698323546119) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 1026906483659030556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 1008926171754922074) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856897071) (lf 855780692129726512) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1663115) (lf 1008916274136809479) (lf 1663115) (lf 1663115)) (node (lf 130304007577771) (lf 8486403092794760036404) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 6494001586253917896712) (lf 1712209) (lf 1712209)) (lf 16712130745)) (node (node (lf 12013723795) (lf 1117019160485757030) (lf 12013723795) (lf 12013723795)) (node (lf 1466531) (lf 8634103147273783115830) (lf 1466531) (lf 1466531)) (node (lf 69825498701911) (lf 101164465717260) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 4228112411) (lf 1245310) (lf 4228112411) (lf 4228112411)) (node (lf 35738356211743) (lf 8855473093253559795784) (lf 35738356211743) (lf 35738356211743)) (node (lf 15369543845) (lf 1071941381092212762) (lf 15369543845) (lf 15369543845)) (lf 3391845))) (node (node (node (lf 1597579) (lf 1008900883591462956) (lf 1597579) (lf 1597579)) (node (lf 1368103) (lf 8043600165833586163756) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 1080987064327864416) (lf 48933703852041) (lf 48933703852041)) (node (lf 1076488969238724782) (lf 999903583229689918) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 647179) (lf 15033491552) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 1080962874132316212) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 891813890416492552) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 17248821441)) (node (node (lf 810733705035399300) (lf 94568201240620) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 11437512784544503578646) (lf 12885606464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177917086) (lf 8191048005539336503318) (lf 122610177917086) (lf 122610177917086)) (lf 3375413)) (node (node (lf 35736342749213) (lf 1080987066072694880) (lf 35736342749213) (lf 35736342749213)) (node (lf 1581121) (lf 128657491050586) (lf 1581121) (lf 1581121)) (node (lf 135805726941383) (lf 936836689329520672) (lf 135805726941383) (lf 135805726941383)) (lf 3408241))) (node (node (node (lf 11074117765) (lf 981883683873701940) (lf 11074117765) (lf 11074117765)) (node (lf 1515687) (lf 119858310889516) (lf 1515687) (lf 1515687)) (node (lf 12175256455500754599946) (lf 5903588682303826657288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 122058139484248) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1138814) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 8412580088802280210486) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 7453376393276635529224) (lf 52232641470535) (lf 52232641470535)) (lf 3178765)) (node (node (lf 10805780617) (lf 100065759379510) (lf 10805780617) (lf 10805780617)) (node (lf 12416639129) (lf 8634112159970596012096) (lf 12416639129) (lf 12416639129)) (node (lf 141302345375905) (lf 999900282413105174) (lf 141302345375905) (lf 141302345375905)) (lf 3195205)) (node (node (lf 123705863938193) (lf 136349643423864) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933327044768) (lf 131956831289446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2040009) (lf 936838888352776228) (lf 2040009) (lf 2040009)) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 1008906378532012043) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 8855491092258906521644) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 8191029983444245594120) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 909835982286176326) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1026943867054456839) (lf 11879456909) (lf 11879456909)) (node (lf 16174686381) (lf 126456051843126) (lf 16174686381) (lf 16174686381)) (node (lf 52232909840411) (lf 693631314334793740) (lf 52232909840411) (lf 52232909840411)) (lf 3326231)) (node (node (lf 18143888236557) (lf 109961364029512) (lf 18143888236557) (lf 18143888236557)) (node (lf 12013887643) (lf 981894675970048072) (lf 12013887643) (lf 12013887643)) (node (lf 15369789603) (lf 7305649328194964455450) (lf 15369789603) (lf 15369789603)) (lf 3211601)) (node (node (lf 3422871587) (lf 109961632350236) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 1053965465221333078) (lf 1613893) (lf 1613893)) (node (lf 1071986469458493610) (lf 7453376409769309945894) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 94568200896523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212167) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281699) (lf 8486511165991677591580) (lf 15369281699) (lf 15369281699)) (node (lf 1035941177416278150) (lf 8855491117547673960538) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 61030076833871) (lf 7674737344151785357360) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9887652990688889487364) (lf 1035937874518523976) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 12080300084) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396644407632502259728) (lf 7453232278088559411208) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105533)) (node (node (lf 1286291) (lf 128651317035019) (lf 1286291) (lf 1286291)) (node (lf 20669964338) (lf 1035927978309894198) (lf 20669964338) (lf 20669964338)) (node (lf 69825364451359) (lf 7674737324360576057356) (lf 69825364451359) (lf 69825364451359)) (lf 3195179)) (node (node (lf 6375858207) (lf 128653061865558) (lf 6375858207) (lf 6375858207)) (node (lf 69823216672815) (lf 1080973870188331080) (lf 69823216672815) (lf 69823216672815)) (node (lf 61029808136231) (lf 747685504979615776) (lf 61029808136231) (lf 61029808136231)) (lf 3539301))) (node (node (node (lf 7158066364012550996100) (lf 1080958476085461003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 8855256905078282829868) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455614661) (lf 1080989263351119972) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317723713584) (lf 999906881764573252) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187979) (lf 15301640203) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 8412724202890844700724) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 999900281473581064) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 10256777044239291965446) (lf 1116987275789402156) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 135802505322647) (lf 126456722931776) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338081) (lf 828753600967917590) (lf 6510338081) (lf 6510338081)) (lf 3506485)) (node (node (lf 10625756950164884652048) (lf 1053967667331678308) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 175926222913568) (lf 125359358771296) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892581) (lf 7305703376888051138596) (lf 1892581) (lf 1892581)) (lf 3539313))) (node (node (node (lf 13221798021) (lf 1080962874132037643) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 128654404042796) (lf 1515685) (lf 1515685)) (node (lf 129207314800843) (lf 7674476113383164837896) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 882809986475393086) (lf 679987) (lf 679987))) (node (node (lf 1140957193) (lf 126452897726550) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688749) (lf 109963377180726) (lf 62125695688749) (lf 62125695688749)) (node (lf 103367511432038939215151174) (lf 8781541966586139164680) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3326221)) (node (node (lf 10404098780955983101962) (lf 1080963976328511542) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184565) (lf 9150639008433912496192) (lf 136902151184565) (lf 136902151184565)) (node (lf 1153045214564843680) (lf 7305793441184017317910) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3211591)) (node (node (lf 123708011454609) (lf 8486276978811053899804) (lf 123708011454609) (lf 123708011454609)) (node (lf 5033730115) (lf 136355146301546) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 792724799788285990) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707))) (node (node (node (lf 10268844169) (lf 100064014286859) (lf 10268844169) (lf 10268844169)) (node (lf 15771984035) (lf 100067638165556) (lf 15771984035) (lf 15771984035)) (node (lf 7449731143) (lf 7305604282303086018568) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 999907975236354118) (lf 8523800631) (lf 8523800631))) (node (node (lf 14026940553) (lf 1053965465221333003) (lf 14026940553) (lf 14026940553)) (node (lf 8855301943827497320592) (lf 12214845494) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245001371) (lf 828753600296828940) (lf 122610245001371) (lf 122610245001371)) (lf 3326235)) (node (node (lf 10805813403) (lf 1053952274168889416) (lf 10805813403) (lf 10805813403)) (node (lf 103366039781530) (lf 8265123239698251857992) (lf 103366039781530) (lf 103366039781530)) (node (lf 15772442819) (lf 7453250302382673575962) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 11476967587) (lf 8855337961075482624028) (lf 11476967587) (lf 11476967587)) (node (lf 13490495683) (lf 1035953265466703958) (lf 13490495683) (lf 13490495683)) (node (lf 15906726117) (lf 909818390100131878) (lf 15906726117) (lf 15906726117)) (lf 109961364430920))))) (node (node (node (node (node (lf 90117) (lf 119856969080922) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 125354795368476) (lf 15235113123) (lf 15235113123)) (node (lf 1026930679425286276) (lf 128651317035094) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152620) (lf 101166478983210) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 106507) (lf 1080969472745799744) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 8412580087702768582708) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 720650713075810312) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 1071971067906162768) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 123153758814219) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 8634058111277509328950) (lf 12282405043) (lf 12282405043)) (node (lf 120410617757850) (lf 7305703363693911605260) (lf 120410617757850) (lf 120410617757850)) (lf 3277089)) (node (node (lf 12684861581) (lf 14630977626) (lf 12684861581) (lf 12684861581)) (node (lf 1548445) (lf 8486511190180933402696) (lf 1548445) (lf 1548445)) (node (lf 195719848542244) (lf 909828290133966874) (lf 195719848542244) (lf 195719848542244)) (lf 3359067))) (node (node (node (lf 1597573) (lf 1026906486276390940) (lf 1597573) (lf 1597573)) (node (lf 15369347237) (lf 98967589650476) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 8486529217773582450784) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 936845485422542896) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 774698310208405636) (lf 1117002667811340360) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936768500368374268044) (lf 128654940913716) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132506252353743) (lf 7231916385199915925512) (lf 132506252353743) (lf 132506252353743)) (lf 1720444884563640382)) (node (node (lf 12147957893) (lf 1035913686403563548) (lf 12147957893) (lf 12147957893)) (node (lf 12685090997) (lf 900825484362317888) (lf 12685090997) (lf 12685090997)) (node (lf 123710025195727) (lf 909804096448970764) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)) (node (node (lf 10671579287) (lf 1026940572009267290) (lf 10671579287) (lf 10671579287)) (node (lf 12953575599) (lf 15704342614) (lf 12953575599) (lf 12953575599)) (node (lf 16040911075) (lf 101165807894560) (lf 16040911075) (lf 16040911075)) (lf 3359083))) (node (node (node (lf 4630618117) (lf 819754091852234763) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 109962706092076) (lf 15503646887) (lf 15503646887)) (node (lf 13490512009) (lf 1080990362862747750) (lf 13490512009) (lf 13490512009)) (node (lf 141303419363537) (lf 999907981276201030) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1302667) (lf 16107233392) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 8855491096656953032756) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 855758701897170952) (lf 14698569875) (lf 14698569875)) (lf 3383707)) (node (node (lf 711652314142883974) (lf 98966247751732) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 9076653869361651826838) (lf 105561572687936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510288929) (lf 7305703369191469744150) (lf 6510288929) (lf 6510288929)) (lf 3350935)) (node (node (lf 106113677910169) (lf 1080990364607578214) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 15033417824) (lf 141300197744801) (lf 141300197744801)) (node (lf 16712081637) (lf 999900283352629284) (lf 16712081637) (lf 16712081637)) (lf 3375481))) (node (node (node (lf 581639) (lf 900819990092513334) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 94566456410156) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1053962173196812426) (lf 6493929528659879837704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1859795) (lf 909831584239665214) (lf 1859795) (lf 1859795))) (node (node (lf 3288473609) (lf 9329164374) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 8633977046484216512566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769431) (lf 8781587002582412951560) (lf 66526963769431) (lf 66526963769431)) (lf 3293455)) (node (node (lf 10537361555) (lf 1026926278358106176) (lf 10537361555) (lf 10537361555)) (node (lf 136902151184537) (lf 123158724870216) (lf 136902151184537) (lf 136902151184537)) (node (lf 6778806307) (lf 8191246163922941165590) (lf 6778806307) (lf 6778806307)) (lf 3408201)) (node (node (lf 8265006124671624741008) (lf 8412526031313100505116) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 15235326147) (lf 1026940568519524438) (lf 15235326147) (lf 15235326147)) (node (lf 131407546245291) (lf 936849888703545382) (lf 131407546245291) (lf 131407546245291)) (lf 105562176487435)))) (node (node (node (node (lf 548871) (lf 136349643497592) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 136349911810076) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630687883331) (lf 8486511200076538052698) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929871) (lf 101166881636400) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1155211) (lf 13422878792) (lf 1155211) (lf 1155211)) (node (lf 1351104630041640972) (lf 900818887292551220) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14966972615) (lf 738665111585325064) (lf 14966972615) (lf 14966972615)) (lf 25233924214)) (node (node (lf 1466515) (lf 1117018060974129252) (lf 1466515) (lf 1466515)) (node (lf 1499315) (lf 8634085132875273601078) (lf 1499315) (lf 1499315)) (node (lf 1826911) (lf 891813890684928012) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 4228128799) (lf 15704719466) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 8634103157169387765832) (lf 12685058221) (lf 12685058221)) (node (lf 15369789637) (lf 7674737332057157451802) (lf 15369789637) (lf 15369789637)) (lf 3490145))) (node (node (node (lf 1597575) (lf 900814488306286603) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 7379517379178834346028) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 8855473106447699329120) (lf 48933703852101) (lf 48933703852101)) (node (lf 8855513644349823500462) (lf 891817192172601406) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 139271) (lf 14630469643) (lf 139271) (lf 139271)) (node (lf 8707709974640019669132) (lf 981883680853770292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1080987069898670280) (lf 792708307113869320) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 17249018049)) (node (node (lf 1286277) (lf 819749700382408748) (lf 1286277) (lf 1286277)) (node (lf 30239992635415) (lf 8633977051981774651456) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160269373598) (lf 999876089399148556) (lf 123160269373598) (lf 123160269373598)) (lf 3244337)) (node (node (lf 14966579351) (lf 1026943870544150624) (lf 14966579351) (lf 14966579351)) (node (lf 12819292335) (lf 123159932829786) (lf 12819292335) (lf 12819292335)) (node (lf 16577781959) (lf 882793493800976416) (lf 16577781959) (lf 16577781959)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 12080021515) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 8633977040986658373676) (lf 1368229) (lf 1368229)) (node (lf 14027399305) (lf 1117021358905032810) (lf 14027399305) (lf 14027399305)) (node (lf 16174948529) (lf 114361558040656) (lf 16174948529) (lf 16174948529))) (node (node (lf 1433735) (lf 1032199) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 105565330604086) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 7674728314962298044424) (lf 52232775721031) (lf 52232775721031)) (lf 3260681)) (node (node (lf 10805780631) (lf 98966248079412) (lf 10805780631) (lf 10805780631)) (node (lf 12953526455) (lf 8486511185782886891584) (lf 12953526455) (lf 12953526455)) (node (lf 141302345490641) (lf 891813891356016662) (lf 141302345490641) (lf 141302345490641)) (lf 3522881)) (node (node (lf 106113677893785) (lf 1117021360649863274) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545776) (lf 136354743648356) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16712081609) (lf 8191246171619522560036) (lf 16712081609) (lf 16712081609)) (lf 3473785))) (node (node (node (lf 1630343) (lf 12214951990) (lf 1630343) (lf 1630343)) (node (lf 10994736874783047434250) (lf 1008900882987483180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 7453160220494521352200) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 891820484265033796) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 1080983766396960858) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 119858981978166) (lf 12953460911) (lf 12953460911)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (lf 3227927)) (node (node (lf 14698111123) (lf 1116998270905679936) (lf 14698111123) (lf 14698111123)) (node (lf 12819259563) (lf 131954818023496) (lf 12819259563) (lf 12819259563)) (node (lf 15504023779) (lf 8781587010278994346006) (lf 15504023779) (lf 15504023779)) (lf 3195211)) (node (node (lf 2885984291) (lf 8633895967397272535068) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 119855223881814) (lf 14161633475) (lf 14161633475)) (node (lf 131407411765419) (lf 8191210143922015158310) (lf 131407411765419) (lf 131407411765419)) (lf 136348502523915)))) (node (node (node (node (lf 286739) (lf 810733703893778460) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 1035913683047989276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 927851487757353094) (lf 8634103167064992415834) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 69826572574799) (lf 8191210149419573297200) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1155085) (lf 1008916276754251848) (lf 1155085) (lf 1155085)) (node (lf 103915460059301) (lf 8855337974269622157364) (lf 103915460059301) (lf 103915460059301)) (node (lf 62127843434569) (lf 828753600028393480) (lf 62127843434569) (lf 62127843434569)) (lf 17249018041)) (node (node (lf 14161207443) (lf 1080992560946429963) (lf 14161207443) (lf 14161207443)) (node (lf 1466515) (lf 8855464076158700388406) (lf 1466515) (lf 1466515)) (node (lf 69825498701903) (lf 999900281742016524) (lf 69825498701903) (lf 69825498701903)) (lf 3309863)) (node (node (lf 6375596059) (lf 119856968712278) (lf 6375596059) (lf 6375596059)) (node (lf 69823350956087) (lf 1035937873914544200) (lf 69823350956087) (lf 69823350956087)) (node (lf 130307497435301) (lf 738678305724858400) (lf 130307497435301) (lf 130307497435301)) (lf 3424613))) (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 8412535047308448284716) (lf 56628540203047) (lf 56628540203047)) (node (lf 12101460473106039095364) (lf 1117015861346893920) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1974385) (lf 891820490707484740) (lf 1974385) (lf 1974385))) (node (node (lf 385055) (lf 15033171979) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 98964502921268) (lf 3288719399) (lf 3288719399)) (node (lf 8855446076609906933904) (lf 909828288926007304) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1157561459784024256)) (node (node (lf 1237015) (lf 1008900884732313644) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 119859653066816) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843297) (lf 7305631311597431685142) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 35736342732817) (lf 1117015863091724384) (lf 35736342732817) (lf 35736342732817)) (node (lf 35738356162593) (lf 131956025983066) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 828753601907441700) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3441009))) (node (node (node (lf 13221601413) (lf 1008905279020367879) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 123156845821996) (lf 1368201) (lf 1368201)) (node (lf 12175328513094792527882) (lf 7231754255613330292744) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974899) (lf 130854232637528) (lf 974899) (lf 974899))) (node (node (lf 1695919) (lf 119855827861590) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 8486367065097252634678) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 7674737322161552801800) (lf 52232641470487) (lf 52232641470487)) (lf 3195149)) (node (node (lf 12416458905) (lf 1026920780799967286) (lf 12416458905) (lf 12416458905)) (node (lf 16711622839) (lf 8855473088855513284672) (lf 16711622839) (lf 16711622839)) (node (lf 140752589668560) (lf 7305766419586253045782) (lf 140752589668560) (lf 140752589668560)) (lf 3227973)) (node (node (lf 123708011454621) (lf 6641602571436743295004) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 136354877866086) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1117024664420122824) (lf 999889283538681892) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3219847))) (node (node (node (lf 9740205138888510980100) (lf 1026920779659116598) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15772000427) (lf 9150638997438796218412) (lf 15772000427) (lf 15772000427)) (node (lf 6375989323) (lf 6125012661583527231496) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 936857580050448454) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 1026943869403299936) (lf 14026940557) (lf 14026940557)) (node (lf 106114751766673) (lf 128655075131446) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287405265141786) (lf 7453205258689818394636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3162395)) (node (node (lf 1946378253) (lf 1008916277895102536) (lf 1946378253) (lf 1946378253)) (node (lf 104466222563498) (lf 1008916274136924232) (lf 104466222563498) (lf 104466222563498)) (node (lf 15772475619) (lf 738675007189975066) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 6644097059) (lf 8265042150715703230492) (lf 6644097059) (lf 6644097059)) (node (lf 55530236715075) (lf 1080987063388209238) (lf 55530236715075) (lf 55530236715075)) (node (lf 1062978719843958954) (lf 7674737338654227218470) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 100065759780918)))) (node (node (node (node (lf 1106053) (lf 10470088732) (lf 1106053) (lf 1106053)) (node (lf 99517413499043) (lf 1008892086894460956) (lf 99517413499043) (lf 99517413499043)) (node (lf 1035941177349128326) (lf 1053962168028708954) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076833839) (lf 891809489148756016) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9887652997286160605194) (lf 1053952273028038728) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 130303739125901) (lf 119858847760436) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396716465226540187664) (lf 7674593206973476683784) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 1941693)) (node (node (lf 1482899) (lf 1117024658043895920) (lf 1482899) (lf 1482899)) (node (lf 169328347856932) (lf 8855491097756464660534) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364418639) (lf 891789697939456012) (lf 69825364418639) (lf 69825364418639)) (lf 3309867)) (node (node (lf 10805829787) (lf 131951596798038) (lf 10805829787) (lf 10805829787)) (node (lf 69823216672799) (lf 14630469718) (lf 69823216672799) (lf 69823216672799)) (node (lf 13208400242012121219142) (lf 792721501253402656) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359079))) (node (node (node (lf 872488965) (lf 1116987274648551468) (lf 872488965) (lf 872488965)) (node (lf 11745419427) (lf 819749698637578284) (lf 11745419427) (lf 11745419427)) (node (lf 13490512069) (lf 8855491124144743727206) (lf 13490512069) (lf 13490512069)) (node (lf 1657386792661942320) (lf 1071964475802632260) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1187975) (lf 15301959780) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 8486511179185817124916) (lf 4228243499) (lf 4228243499)) (node (lf 1794259) (lf 1071957875511640072) (lf 1794259) (lf 1794259)) (lf 3227907)) (node (node (lf 84023517546408279781031942) (lf 94568201568300) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 128655746220096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018385) (lf 7674593214670058078230) (lf 53332690018385) (lf 53332690018385)) (lf 3522869)) (node (node (lf 87046201075363972919820304) (lf 1080989265095950436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 106115691421881) (lf 126458870415456) (lf 106115691421881) (lf 106115691421881)) (node (lf 16712081639) (lf 792723700276658212) (lf 16712081639) (lf 16712081639)) (lf 3359091))) (node (node (node (lf 1105927) (lf 1116991672695062580) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 131952938975276) (lf 1351817) (lf 1351817)) (node (lf 129207314768067) (lf 630578720528236552) (lf 129207314768067) (lf 129207314768067)) (node (lf 1666396739890462770) (lf 7453376422963449479230) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 131950455947350) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446959) (lf 900819986804178998) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215151126) (lf 7674755336560062316552) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3162383)) (node (node (lf 85232590831888008332066826) (lf 1116992773347541046) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12416622745) (lf 1053947874377547840) (lf 12416622745) (lf 12416622745)) (node (lf 140752589553824) (lf 882787996242837526) (lf 140752589553824) (lf 140752589553824)) (lf 3227975)) (node (node (lf 7084274890716363292816) (lf 7379508363183486566428) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5033746499) (lf 15704506474) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545429098538) (lf 855785095410728998) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408255))) (node (node (node (lf 13490069641) (lf 100064887291958) (lf 13490069641) (lf 13490069641)) (node (lf 8633859947400709554314) (lf 8633895980591412068404) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 7674539163777948139528) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 1071965570348023878) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879587985) (lf 1080987064931844192) (lf 11879587985) (lf 11879587985)) (node (lf 1466419) (lf 1008906378532274230) (lf 1466419) (lf 1466419)) (node (lf 120410684874907) (lf 747674509863337996) (lf 120410684874907) (lf 120410684874907)) (lf 3440925)) (node (node (lf 88521223397517) (lf 1080973871933161544) (lf 88521223397517) (lf 88521223397517)) (node (lf 104465551409306) (lf 8486484168583169130568) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772442787) (lf 7010555466210603302938) (lf 15772442787) (lf 15772442787)) (lf 3424599)) (node (node (lf 12013838499) (lf 900805695837372444) (lf 12013838499) (lf 12013838499)) (node (lf 15369543875) (lf 125352782102614) (lf 15369543875) (lf 15369543875)) (node (lf 15906726061) (lf 936839987864404006) (lf 15906726061) (lf 15906726061)) (lf 1245319))))) (node (node (node (node (node (lf 155653) (lf 123155503964256) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 126454307012636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 131949851967574) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 891806190613872682) (lf 1957999) (lf 1957999))) (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 8633941016587685855284) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 7305649318299359805448) (lf 13893198023) (lf 13893198023)) (lf 136356019617974)) (node (node (lf 3422740499) (lf 1053967664244621323) (lf 3422740499) (lf 3422740499)) (node (lf 1482931) (lf 9150566945342316298294) (lf 1482931) (lf 1482931)) (node (lf 794715) (lf 7453277316283856453644) (lf 794715) (lf 794715)) (lf 3326241)) (node (node (lf 846764701413228684) (lf 15033630816) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12953559221) (lf 8634085142770878251080) (lf 12953559221) (lf 12953559221)) (node (lf 1603336999258325028) (lf 936849887898239002) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3162463))) (node (node (node (lf 1138823) (lf 1116978478555529244) (lf 1138823) (lf 1138823)) (node (lf 12148056197) (lf 8486313016404165951532) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 8855464099248444571744) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994799) (lf 999895880608448560) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907479523466) (lf 109960223506504) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8707709976289488486564) (lf 131953475846196) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353737) (lf 7305703361494888349704) (lf 132506252353737) (lf 132506252353737)) (lf 1720444884563509310)) (node (node (lf 1253509) (lf 1053928084913078300) (lf 1253509) (lf 1253509)) (node (lf 12685058213) (lf 8265042170506912530496) (lf 12685058213) (lf 12685058213)) (node (lf 123710025195679) (lf 8191264172823892541452) (lf 123710025195679) (lf 123710025195679)) (lf 3522861)) (node (node (lf 12819095707) (lf 1053962169773539418) (lf 12819095707) (lf 12819095707)) (node (lf 12953575583) (lf 16107044950) (lf 12953575583) (lf 12953575583)) (node (lf 15504007367) (lf 999900283084193824) (lf 15504007367) (lf 15504007367)) (lf 3391851))) (node (node (node (lf 4630814725) (lf 900818886352863239) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 8043681230626878980140) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1117019159881777254) (lf 14027399365) (lf 14027399365)) (node (lf 16175177937) (lf 1071965575314260038) (lf 16175177937) (lf 16175177937))) (node (node (lf 1433739) (lf 16107044875) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 9150639001836842729524) (lf 12819243183) (lf 12819243183)) (node (lf 1728709) (lf 8191210127429340741640) (lf 1728709) (lf 1728709)) (lf 3178761)) (node (node (lf 819738705199775878) (lf 1008905282778824756) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9076653868811560468630) (lf 8634058116775067467840) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 792716003695263766) (lf 6510223393) (lf 6510223393)) (lf 3408193)) (node (node (lf 123705863954585) (lf 1117019161626607718) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557171361) (lf 126459138850916) (lf 106115557171361) (lf 106115557171361)) (node (lf 1974501) (lf 7453376408669798318116) (lf 1974501) (lf 1974501)) (lf 3408249))) (node (node (node (lf 1122439) (lf 900819985864507403) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 8486484153190006341676) (lf 1400875) (lf 1400875)) (node (lf 8634058124478159274122) (lf 828744803935240200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859763) (lf 936853182003937342) (lf 1859763) (lf 1859763))) (node (node (lf 5435957257) (lf 1026940571136852058) (lf 5435957257) (lf 5435957257)) (node (lf 11216124826914795126800) (lf 8855337975369133785142) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426882121) (lf 999873890375893000) (lf 66526426882121) (lf 66526426882121)) (lf 3326223)) (node (node (lf 120407060603027) (lf 1035933477612863552) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622809) (lf 125357748158536) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 8781541974282720559126) (lf 7181492323) (lf 7181492323)) (lf 3457353)) (node (node (lf 8265006124671490523280) (lf 8486313007608072929308) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 13624729795) (lf 1035947767908483158) (lf 13624729795) (lf 13624729795)) (node (lf 130307900334283) (lf 101166210547750) (lf 130307900334283) (lf 130307900334283)) (lf 9060401163)))) (node (node (node (node (lf 155659) (lf 10201653374) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 10470015004) (lf 55528894275589) (lf 55528894275589)) (node (lf 98530627489893313900199942) (lf 8855446081551400173658) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 999900284157935664) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1269899) (lf 109960223178824) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8043681235024925491252) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 8191093033839028895752) (lf 16040714439) (lf 16040714439)) (lf 206716307161176)) (node (node (lf 1728659) (lf 125353386295396) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 8855446061760190873654) (lf 12282388643) (lf 12282388643)) (node (lf 53332690034775) (lf 909828289194442764) (lf 53332690034775) (lf 53332690034775)) (lf 3211559)) (node (node (lf 6375612447) (lf 16107372656) (lf 6375612447) (lf 6375612447)) (node (lf 12684992669) (lf 8855464086054305038408) (lf 12684992669) (lf 12684992669)) (node (lf 15906676933) (lf 891797394520850458) (lf 15906676933) (lf 15906676933)) (lf 3514795))) (node (node (node (lf 1204363) (lf 11543085063) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 100067101294636) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 1035951068054077536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317913600174) (lf 936853188446388286) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 253963) (lf 14630871130) (lf 253963) (lf 253963)) (node (lf 8707709976289488437388) (lf 1008905279020646452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1008921229322158224) (lf 8781442887394336833544) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17248952545)) (node (node (lf 1482909) (lf 900814493675225132) (lf 1482909) (lf 1482909)) (node (lf 34638307581975) (lf 8855337980866691924032) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926708908190) (lf 1071933684510818316) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260721)) (node (node (lf 14966841503) (lf 1035951069798908000) (lf 14966841503) (lf 14966841503)) (node (lf 12819292319) (lf 125358956118106) (lf 12819292319) (lf 12819292319)) (node (lf 16577781927) (lf 7674737335355692335136) (lf 16577781927) (lf 16577781927)) (lf 3342703))) (node (node (node (lf 13221568645) (lf 98965106901044) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 900814491930394668) (lf 11879637129) (lf 11879637129)) (node (lf 936859236700815496) (lf 1117024657439916144) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 141303419117745) (lf 999913478834339920) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1695879) (lf 1106046) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 864791189785149494) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 882780299661443080) (lf 52232775720983) (lf 52232775720983)) (lf 3293449)) (node (node (lf 10268893321) (lf 864791194214334518) (lf 10268893321) (lf 10268893321)) (node (lf 106115288719513) (lf 8855446067257749012544) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025113761) (lf 936849887629803542) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 123705863938201) (lf 1117024659184746608) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933595545760) (lf 15301853284) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2040049) (lf 8781541981979301953572) (lf 2040049) (lf 2040049)) (lf 3506553))) (node (node (node (lf 1122313) (lf 100064618528822) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 1026915281496997932) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 7674521149379438624776) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 936856480538820676) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731940489) (lf 1117012563415990362) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 123157516910646) (lf 12953460909) (lf 12953460909)) (node (lf 6376087627) (lf 7305604284502109274124) (lf 6376087627) (lf 6376087627)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 105563317846080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259547) (lf 136352864600136) (lf 12819259547) (lf 12819259547)) (node (lf 15772459235) (lf 999881586957287446) (lf 15772459235) (lf 15772459235)) (lf 3244363)) (node (node (lf 3422855203) (lf 105563585773596) (lf 3422855203) (lf 3422855203)) (node (lf 15235375299) (lf 1026943867054456918) (lf 15235375299) (lf 15235375299)) (node (lf 1071986469458690250) (lf 7305793449980110340134) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 9060728843)))) (node (node (node (node (lf 548883) (lf 819740903148535836) (lf 548883) (lf 548883)) (node (lf 11611185315) (lf 85770363387932) (lf 11611185315) (lf 11611185315)) (node (lf 8486430125394151096454) (lf 1026940570264436826) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826572574767) (lf 7305793455477668479024) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 80999653353768227677749252) (lf 1008916277022687304) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9150485879449511854132) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 7231871349203642138632) (lf 62128917192777) (lf 62128917192777)) (lf 140754200477880)) (node (node (lf 14161240211) (lf 1117021359509012586) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1026920779055136822) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 7453340366678639755276) (lf 69825498701855) (lf 69825498701855)) (lf 3326247)) (node (node (lf 4228112407) (lf 123155503644758) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956079) (lf 8855491107652069310536) (lf 69823350956079) (lf 69823350956079)) (node (lf 1062975421309026468) (lf 828753601639006240) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381))) (node (node (node (lf 1597587) (lf 1026915279751708683) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 8486322023603420708908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12101424440460528091144) (lf 1035953267077333092) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 62129856716849) (lf 936856486981271620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 647199) (lf 15033524320) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 8265123228703135580212) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898621072) (lf 936849886690279432) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3162371)) (node (node (lf 10256632915856606773254) (lf 1053936881006100524) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505339063) (lf 123158187999296) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338137) (lf 720658409657204758) (lf 6510338137) (lf 6510338137)) (lf 3424565)) (node (node (lf 53330676293661) (lf 123155503890528) (lf 53330676293661) (lf 53330676293661)) (node (lf 175926223028272) (lf 136354072559706) (lf 175926223028272) (lf 175926223028272)) (node (lf 16175128805) (lf 747687704002871332) (lf 16175128805) (lf 16175128805)) (lf 3457393))) (node (node (node (lf 1351813) (lf 1008905281637974068) (lf 1351813) (lf 1351813)) (node (lf 11879620745) (lf 125355869110316) (lf 11879620745) (lf 11879620745)) (node (lf 120410416439491) (lf 7305541231908302716936) (lf 120410416439491) (lf 120410416439491)) (node (lf 811091) (lf 1071978769453793374) (lf 811091) (lf 811091))) (node (node (lf 7600842271574581133446) (lf 123154362794070) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 8633941017687197483062) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 891787498916200456) (lf 47834326425623) (lf 47834326425623)) (lf 3244301)) (node (node (lf 828750302635278472) (lf 1035927980054724662) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614297241) (lf 1035933475868033088) (lf 136901614297241) (lf 136901614297241)) (node (lf 123709957996704) (lf 855766398478565398) (lf 123709957996704) (lf 123709957996704)) (lf 3342661)) (node (node (lf 106113677861009) (lf 7379472334386467536924) (lf 106113677861009) (lf 106113677861009)) (node (lf 1597507) (lf 15436071014) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 828755801064947750) (lf 1925227) (lf 1925227)) (lf 3416479))) (node (node (node (lf 1188989885118226438) (lf 1080963973643681803) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 129204361715875) (lf 1053936879261270060) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731147) (lf 6493947543058389352456) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 8191291226307494019142) (lf 8523800679) (lf 8523800679))) (node (node (lf 10805715081) (lf 1035951068658057312) (lf 10805715081) (lf 10805715081)) (node (lf 12953460881) (lf 131953610063926) (lf 12953460881) (lf 12953460881)) (node (lf 122610245066955) (lf 7305649320498383061004) (lf 122610245066955) (lf 122610245066955)) (lf 3195163)) (node (node (lf 2214830093) (lf 1026930676404617288) (lf 2214830093) (lf 2214830093)) (node (lf 104466222563482) (lf 1053952271081717832) (lf 104466222563482) (lf 104466222563482)) (node (lf 15504007363) (lf 828753601236353050) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 6644129827) (lf 8486403079600620503068) (lf 6644129827) (lf 6644129827)) (node (lf 1459205866317692932) (lf 1117015860944044118) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1071985919098699946) (lf 891803991590617126) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 100065759117323)))) (node (node (node (node (lf 1138821) (lf 10469212171) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 9150666044325327929434) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 8191246178216592326704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 95118293082253) (lf 1080973869248479239) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 123157382692916) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716473473078771728) (lf 747672310840082440) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 17181802684)) (node (node (lf 10537345157) (lf 131950456062064) (lf 10537345157) (lf 10537345157)) (node (lf 20669964324) (lf 9150639002936354357302) (lf 20669964324) (lf 20669964324)) (node (lf 69825364418591) (lf 8191246158425383026700) (lf 69825364418591) (lf 69825364418591)) (lf 3375405)) (node (node (lf 10805829783) (lf 136349643374678) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 15033172054) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012121219110) (lf 855785095008075808) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408231))) (node (node (node (lf 2483101701) (lf 94567060717612) (lf 2483101701) (lf 2483101701)) (node (lf 12282290339) (lf 7379562415175108132908) (lf 12282290339) (lf 12282290339)) (node (lf 110514274869385) (lf 9150639029324633423974) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723467824) (lf 909835988728627270) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1302673) (lf 15435874315) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 8855446060660679245876) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 7305766411889671651336) (lf 1728707) (lf 1728707)) (lf 3318163)) (node (node (lf 100615582834835) (lf 819754098428919860) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690018337) (lf 747680007421476886) (lf 53332690018337) (lf 53332690018337)) (lf 3359031)) (node (node (lf 10625756967207516225552) (lf 1117018062114979940) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 106115691421857) (lf 128657893703776) (lf 106115691421857) (lf 106115691421857)) (node (lf 1974503) (lf 891813892295540772) (lf 1974503) (lf 1974503)) (lf 3391859))) (node (node (node (lf 73735) (lf 98965107228724) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 136350985551916) (lf 1515697) (lf 1515697)) (node (lf 981897982089117834) (lf 8190984947447971807240) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023651) (lf 7674737351848366751806) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 136348502523990) (lf 3288473613) (lf 3288473613)) (node (lf 62126769446957) (lf 8265042165009354391606) (lf 62126769446957) (lf 62126769446957)) (node (lf 103367511405016791359471638) (lf 909801897425715208) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211535)) (node (node (lf 10404368998033136959498) (lf 100065759707190) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711622837) (lf 1080969472141819968) (lf 16711622837) (lf 16711622837)) (node (lf 1859683) (lf 7453376400973216923670) (lf 1859683) (lf 1859683)) (lf 3260743)) (node (node (lf 8264866511433774596240) (lf 98966515908636) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 13356277955) (lf 136355548954736) (lf 13356277955) (lf 13356277955)) (node (lf 1630363545428901930) (lf 882806693175001126) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441023))) (node (node (node (lf 13490135177) (lf 12886007872) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 8855256909476329340980) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 7231844327605877866504) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 936859779073704010) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027071633) (lf 1080987063388209163) (lf 14027071633) (lf 14027071633)) (node (lf 3691421747) (lf 1026920777310191670) (lf 3691421747) (lf 3691421747)) (node (lf 122060489244874) (lf 7305676342096147333132) (lf 122060489244874) (lf 122060489244874)) (lf 3178785)) (node (node (lf 10537361549) (lf 1117002668952191048) (lf 10537361549) (lf 10537361549)) (node (lf 1581245) (lf 8634058121173113978952) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 7305703371390492999706) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 15235063971) (lf 10469687324) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 1053968763756265558) (lf 15369576645) (lf 15369576645)) (node (lf 16175177957) (lf 999890383050309670) (lf 16175177957) (lf 16175177957)) (lf 1245195))))) (node (node (node (node (node (lf 286725) (lf 126454038847590) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 128653330300956) (lf 1351717) (lf 1351717)) (node (lf 56630151028807) (lf 136347898544214) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929895) (lf 891813893100847152) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 352267) (lf 105562176995392) (lf 352267) (lf 352267)) (node (lf 1351106279510458404) (lf 8855301945472603127860) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14966972619) (lf 7453223270889304653832) (lf 14966972619) (lf 14966972619)) (lf 2039929)) (node (node (lf 1237139) (lf 1080989263955099748) (lf 1237139) (lf 1237139)) (node (lf 12148170915) (lf 8412724203990356328502) (lf 12148170915) (lf 12148170915)) (node (lf 745501) (lf 7674638245168773726220) (lf 745501) (lf 745501)) (lf 3195173)) (node (node (lf 2214846491) (lf 15302066276) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 1008916276150272072) (lf 12953559213) (lf 12953559213)) (node (lf 1603336999258325028) (lf 101165405241370) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3277151))) (node (node (node (lf 1204359) (lf 819749693805658123) (lf 1204359) (lf 1204359)) (node (lf 15369412773) (lf 8633886968994110799916) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 1026943868799320160) (lf 44535120453641) (lf 44535120453641)) (node (lf 1080995317913796814) (lf 1071953475720118320) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 774704907278172292) (lf 1106006) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8707655931444491223180) (lf 136351522422836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 123709085524113) (lf 7453277314084833198088) (lf 123709085524113) (lf 123709085524113)) (lf 17249018097)) (node (node (lf 1482905) (lf 1080949682677350428) (lf 1482905) (lf 1482905)) (node (lf 846777897163571364) (lf 8412616123096857378880) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123160269373646) (lf 8781559983183671934988) (lf 123160269373646) (lf 123160269373646)) (lf 3178801)) (node (node (lf 14966579355) (lf 1080983767537811546) (lf 14966579355) (lf 14966579355)) (node (lf 106115691372719) (lf 16643981398) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577847527) (lf 7305793446681575456800) (lf 16577847527) (lf 16577847527)) (lf 3441003))) (node (node (node (lf 9463472261) (lf 12080021511) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 8265042159511796252716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114912455598217) (lf 9150666053121420951658) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057660081) (lf 936859785516154954) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695883) (lf 16644104312) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 1053941277307781172) (lf 16040468655) (lf 16040468655)) (node (lf 1720516) (lf 8781505937789120135176) (lf 1720516) (lf 1720516)) (lf 3211529)) (node (node (lf 819742003801809030) (lf 1035926880543096884) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106115288719541) (lf 9150566950839874437184) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287299617) (lf 8191147084731138834454) (lf 53332287299617) (lf 53332287299617)) (lf 3440961)) (node (node (lf 123708011454623) (lf 126454038773862) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 128658162139236) (lf 106115557105825) (lf 106115557105825)) (node (lf 2040037) (lf 7674737337554715590692) (lf 2040037) (lf 2040037)) (lf 3424633))) (node (node (node (lf 1237127) (lf 12214919222) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 8634058105779951190060) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 7231799291609604079624) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 999903577189843006) (lf 1728691) (lf 1728691))) (node (node (lf 3288604689) (lf 1035947770123173978) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 900819989488533558) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 1071931485487562760) (lf 66526963769417) (lf 66526963769417)) (lf 3162391)) (node (node (lf 14698127515) (lf 1053947876122378304) (lf 14698127515) (lf 14698127515)) (node (lf 9150449853405433594008) (lf 126457259802696) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 6913024067) (lf 909809594007109654) (lf 6913024067) (lf 6913024067)) (lf 3490121)) (node (node (lf 1335331) (lf 8855247889082935050268) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1080983764853276758) (lf 14161600707) (lf 14161600707)) (node (lf 130307900137643) (lf 999900283486847014) (lf 130307900137643) (lf 130307900137643)) (lf 123154362793995)))) (node (node (node (node (lf 286731) (lf 10201579531) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 981870486714236956) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 9150593986731289870426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 7453340386469849055280) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1400971) (lf 981894678989979720) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 8265042163909842763828) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 8781388844198808289288) (lf 16040845519) (lf 16040845519)) (lf 25233924184)) (node (node (lf 10403111059) (lf 125352782102539) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1008906380545622070) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 936849886958714892) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 2080595991) (lf 16644243576) (lf 2080595991) (lf 2080595991)) (node (lf 1564735) (lf 8634112164368642523208) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 999883785980543002) (lf 15906676901) (lf 15906676901)) (lf 3375461))) (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 819749695953223724) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 8855491120846208843872) (lf 48933166948361) (lf 48933166948361)) (node (lf 1080995317645164718) (lf 104465953390654) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 385035) (lf 15033171975) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1026919677798563892) (lf 1433647) (lf 1433647)) (node (lf 1080978823360086160) (lf 882806691161735176) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 17248952513)) (node (node (lf 1482885) (lf 11543969836) (lf 1482885) (lf 1482885)) (node (lf 11437512784544503578662) (lf 900825487046672448) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269275294) (lf 7010456384819777716246) (lf 123160269275294) (lf 123160269275294)) (lf 3309873)) (node (node (lf 1318945) (lf 1053965468308422752) (lf 1318945) (lf 1318945)) (node (lf 864796144030826654) (lf 126458467762266) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143526599) (lf 891800693055733792) (lf 131407143526599) (lf 131407143526599)) (lf 3375473))) (node (node (node (lf 1155205) (lf 98965375336500) (lf 1155205) (lf 1155205)) (node (lf 1450151) (lf 11543429164) (lf 1450151) (lf 1450151)) (node (lf 1663051) (lf 5682227753418909384712) (lf 1663051) (lf 1663051)) (node (lf 9445818464107209818288) (lf 1071971072872398928) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1433759) (lf 1032203) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 8265006136212335362102) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 8781532959386884407304) (lf 48934106488855) (lf 48934106488855)) (lf 3326217)) (node (node (lf 88520954929289) (lf 12215058486) (lf 88520954929289) (lf 88520954929289)) (node (lf 136902151184567) (lf 1026926276613275712) (lf 136902151184567) (lf 136902151184567)) (node (lf 141302345490593) (lf 101165136805910) (lf 141302345490593) (lf 141302345490593)) (lf 3178821)) (node (node (lf 106113677893777) (lf 131951596912752) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595480224) (lf 128658296356966) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1974473) (lf 909817290588504100) (lf 1974473) (lf 1974473)) (lf 3539321))) (node (node (node (lf 1188959098322862084) (lf 1008906381149601846) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234467) (lf 8634112148975479734316) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 675614716802023432) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 7674755370644922777670) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715085) (lf 119855828156506) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 6107521051) (lf 7453178237092054122508) (lf 6107521051) (lf 6107521051)) (lf 3293463)) (node (node (lf 1286173) (lf 13423018056) (lf 1286173) (lf 1286173)) (node (lf 12819194011) (lf 13422805064) (lf 12819194011) (lf 12819194011)) (node (lf 15369789635) (lf 1071939182068957206) (lf 15369789635) (lf 15369789635)) (lf 3178833)) (node (node (lf 2886000675) (lf 8486367050803601473564) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 1035951066443415638) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071986469458690218) (lf 882796792335859750) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85772108619804)))) (node (node (node (node (lf 548899) (lf 864776899422322716) (lf 548899) (lf 548899)) (node (lf 12148056227) (lf 981870489130188828) (lf 12148056227) (lf 12148056227)) (node (lf 1035937878814244998) (lf 1035947769519194202) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324327) (lf 882802289893998640) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 9887580933094851559428) (lf 1026930675263766600) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125925) (lf 900818889976905780) (lf 130303739125925) (lf 130303739125925)) (node (lf 62127843385361) (lf 7305658325498614562824) (lf 62127843385361) (lf 62127843385361)) (lf 2105581)) (node (node (lf 1253523) (lf 128651921178730) (lf 1253523) (lf 1253523)) (node (lf 169328347856932) (lf 8855473083357955145782) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825364451415) (lf 7453376395475658784780) (lf 69825364451415) (lf 69825364451415)) (lf 3162411)) (node (node (lf 6375596055) (lf 125354526933078) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956063) (lf 1053952272424058952) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 7674593220167616217120) (lf 1892455) (lf 1892455)) (lf 3506533))) (node (node (node (lf 1597603) (lf 1053936877918584843) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 8633895976193365557292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101460473106039078920) (lf 1053967665586847844) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 202317723713616) (lf 107764488273988) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81605370723245044590002182) (lf 15301640199) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 8855419039062914973748) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 101164197281800) (lf 1728595) (lf 1728595)) (lf 3187075)) (node (node (lf 10256777031044682629126) (lf 1080958478770372652) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015642841239) (lf 125357211287616) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338129) (lf 738672808166719510) (lf 6510338129) (lf 6510338129)) (lf 3473717)) (node (node (lf 10625612834976808796176) (lf 1035953268822163556) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926223028256) (lf 14630764634) (lf 175926223028256) (lf 175926223028256)) (node (lf 16711999717) (lf 7305676355290286866468) (lf 16711999717) (lf 16711999717)) (lf 3482023))) (node (node (node (lf 1613957) (lf 1008905279020367883) (lf 1613957) (lf 1613957)) (node (lf 1450149) (lf 126455380754476) (lf 1450149) (lf 1450149)) (node (lf 129206509461699) (lf 7453115184498247565320) (lf 129206509461699) (lf 129206509461699)) (node (lf 811059) (lf 7305793463174249873470) (lf 811059) (lf 811059))) (node (node (lf 1187857) (lf 125353386082390) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 8855301946572114755638) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641372183) (lf 8191246156226359771144) (lf 52232641372183) (lf 52232641372183)) (lf 3260685)) (node (node (lf 1269787) (lf 1053942378564239414) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 8855491103254022799424) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668512) (lf 8191210135125922136086) (lf 140752589668512) (lf 140752589668512)) (lf 3162439)) (node (node (lf 123708011454617) (lf 94568469331996) (lf 123708011454617) (lf 123708011454617)) (node (lf 4765294659) (lf 131957099724906) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 828759099599880230) (lf 61030076604459) (lf 61030076604459)) (lf 3359103))) (node (node (node (lf 10268778629) (lf 1116992772206690358) (lf 10268778629) (lf 10268778629)) (node (lf 15772016811) (lf 7379517383576880857140) (lf 15772016811) (lf 15772016811)) (node (lf 6375989319) (lf 828747002958528520) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 8781587036667273412678) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879456905) (lf 1053965467167572064) (lf 11879456905) (lf 11879456905)) (node (lf 16174817457) (lf 136351656640566) (lf 16174817457) (lf 16174817457)) (node (lf 122610245066907) (lf 738667310608580620) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 1279039888305635340) (lf 1035937875659374664) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 104466222497946) (lf 109959619199048) (lf 104466222497946) (lf 104466222497946)) (node (lf 15504007331) (lf 747682206444732442) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 11208532131) (lf 8633977032190565351452) (lf 11208532131) (lf 11208532131)) (node (lf 11953940559313576148996) (lf 123153758814294) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177963) (lf 8191246172719034187814) (lf 16175177963) (lf 16175177963)) (lf 105563317919808)))) (node (node (node (node (lf 1204357) (lf 85770967367708) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1035913684658733084) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 1080983765792981082) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 8781541988576371720240) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 95118293049477) (lf 1080973870792310856) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304007577741) (lf 125356405981236) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298454544) (lf 8191102041038283653128) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 69826438225983)) (node (node (lf 12147990681) (lf 136348502573176) (lf 12147990681) (lf 12147990681)) (node (lf 12416622771) (lf 1080963974583681078) (lf 12416622771) (lf 12416622771)) (node (lf 105784551419033653416149022) (lf 8781541968785162420236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3391789)) (node (node (lf 12819112095) (lf 10201579606) (lf 12819112095) (lf 12819112095)) (node (lf 11732696719070564040734) (lf 15301640278) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 13208400238163494748198) (lf 891813892027105312) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424615))) (node (node (node (lf 4630585349) (lf 94566456066059) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 105564659515436) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1053968765098475622) (lf 14027399367) (lf 14027399367)) (node (lf 16175194349) (lf 936857586492899398) (lf 16175194349) (lf 16175194349))) (node (node (lf 1433745) (lf 15704342539) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8855464075059188760628) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 7453340364479616499720) (lf 1728659) (lf 1728659)) (lf 3449251)) (node (node (lf 100615985504407) (lf 900818891721736244) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 136352327729216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 8191102048734865047574) (lf 53332689952801) (lf 53332689952801)) (lf 3424567)) (node (node (lf 88521357631641) (lf 125354527146084) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691389089) (lf 131956428636256) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040039) (lf 936849888569327652) (lf 2040039) (lf 2040039)) (lf 3424627))) (node (node (node (lf 188423) (lf 98964502642699) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 11543756844) (lf 1450121) (lf 1450121)) (node (lf 1053955576127045770) (lf 5903633718300100444168) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2023635) (lf 891817185730150462) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 9060728918) (lf 5435957261) (lf 5435957261)) (node (lf 62125695672337) (lf 8412616117599299239990) (lf 62125695672337) (lf 62125695672337)) (node (lf 103367511432038389123694614) (lf 936823495189987336) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244303)) (node (node (lf 10671595675) (lf 12886147136) (lf 10671595675) (lf 10671595675)) (node (lf 12953526425) (lf 13422477384) (lf 12953526425) (lf 12953526425)) (node (lf 6913040483) (lf 7674737329858134196246) (lf 6913040483) (lf 6913040483)) (lf 3293511)) (node (node (lf 8265006124671624773784) (lf 8043591149838238384156) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 13624713411) (lf 16107159664) (lf 13624713411) (lf 13624713411)) (node (lf 1630361895557480490) (lf 891813892429758502) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473791))) (node (node (node (lf 7379382255801213173892) (lf 12885426187) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 7379562419573154644020) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 7305631303900850290696) (lf 14027448519) (lf 14027448519)) (node (lf 16712130791) (lf 999910174259609674) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 1117015861950873696) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 1080963973643943990) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244826) (lf 7453250294686092181516) (lf 122060489244826) (lf 122060489244826)) (lf 3211553)) (node (node (lf 10805813389) (lf 109961364357192) (lf 10805813389) (lf 10805813389)) (node (lf 1548469) (lf 8855419050058031251528) (lf 1548469) (lf 1548469)) (node (lf 55531981545509) (lf 792718202718519322) (lf 55531981545509) (lf 55531981545509)) (lf 3277145)) (node (node (lf 11476983971) (lf 119857237147676) (lf 11476983971) (lf 11476983971)) (node (lf 13490495621) (lf 1080990361923141718) (lf 13490495621) (lf 13490495621)) (node (lf 16175177901) (lf 7305703380186586021930) (lf 16175177901) (lf 16175177901)) (lf 1245323))))))
set_option maxRecDepth 524288 in
private def p26804 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3439d47258e9a1c923c5c78d0f151d9e3c687668f471edc3d447a18f6e1e823b2c7b70ec91e563db87948cb71f6432d479b8fb21e8a3c3c7d90f351d0e3a187ac8f031d0c3c047778e861dda3aac7430ea91dfe3d587868ea31eac3bf47038f561c0a35cc7d30d711c1e3e987508d771f4c383465b8f76196a00cc6bb00311ae635c80189eab038402e8f549e2f040c02f8f168593023c1644ea580d63a9275cc0fd1d711176048845c814f022c053445f8122117a231c09108c5091e034824684f7023c13d441580d610520a0c0670281051e03381468293019c0a4407f80ca01fa052c08b0149051603381448287019c0a14115811a04520b6c08d02d9105e0358416883301ac20c4ebf87ca3afa745c0691d1502860bf80a09eab3d540374f0b833a019c0a58f0a9f0f15e401c472385161cdc3db87229f0b013c78c4f29856a039c1d982e28e2f1c5c13547199e521c627c1c04701da3c62050c08b01de02827c0c5910805106e035841a8f130a14107474181fa12ba1e8c7890e810f261e8869907911bce3e886f29eff020c06e8285008202527bec10900713aa60268ea89ef70b3431846e1850a037477e423780c208da05bc6e1016d3de602380ed1e3d3dde07f848101a927664ec80989eeb0bac06a4f738c6a126a7b8c7570d891d6637a87589edf0d4419e4f6d888a12ba7b5c59b0f7a1e723b5c7d30ed53da604782c301a93d9e07d81dc9e4702dc791813688cb02442324f65885a126209dc191010a04ea230c091090e11827b1c4810a611c4e19687128277040c196813a9ec300ec04c4f5d88d201741ed8f5c9ebf01747aec427081d1b964ec80948db71b9405b4073816e1b6c3e886c500e53d6e02e81369d6714fc7594f598db602da7abceff046d1ef63ea87bd0cb53cbe02e8f2e80eb038402e80749e5f00f40374f0981c20acc389c05d1e5e1e2438982350026001c7844f2f80ba1b343778f2e9e1b02dc78681bc8e371e2438d47538f821d4a3b0c7430ec127664ec80b68dbb1b7405b4f13816e3c4c0ac4eb3816e127c75986da9eab3cfc0db4f538d921b52133c08704cd3d4637587009e9f1ddc3a186d89e9b075c2ad4f4b8f8e1d1a7a4c66d0d153b3e21f84ae8f8f1f243e346e38dc602da38bc7171d9e0b8a7a3c24906793d1677783169e8719dc28886a48faf1f643eb8ef49e23120c06a426984d202dc78887189e831f4438b470f8f821c3a79fc7010d931f04364413b80be02dc791813a9e7b3bbc3454ec780923b1a778cef10d151b4e3e986d28e4f1c9c17240a38116028a361c78f0d861f5c3524f3b9d261e3a79cc3f1098d3cce043806103de3ccc134870d0fa61c62790c1d307a528760458051014703cc05149e5812211824ecc6db0fa21b42385c9d913ca082c50e46bd812211f423046b78e161c4c35b86bd0d8a1d7c79046df8dbe02da790cf2100e51d6e3e0875a9e6f11242634f358e261e243af4f3383de08da798c3db09ae1042797c06f000a04d2796c09505c63cae3698f298fa61ca2793c09108fa0352792cf23016d1bae3e086ea9e471bac3e086de8e5f1af43974f218012103a78fc08b01451b9e3e886e69e3b017c01e80e10f6b01bc05b87b50d891bde3d586f69e3710e42014f1981160282782cf050e153c5e0c781349e2b1f4438546f58fa61bd23abc7d10ead3c4e37a8f118fa61b72787c6fd03713c363da86fc9e17041c0a046ed8dda1eac3884f09826a01bc783c6e71e0b1f443624f038d7a1c4a780c1d30ab11e963ea87a49dff1c4c05b86bd0dc53bf61718727816e1c9c3dac7d10db51b0636087b49df719b477686a29df30ff42634ef7891614c274bc66d1d2d3bb677687d69deb19b43524ef38d1a3bc618c8eef8f8a1cce3ea87328d7f1f1c35f874707693bb636187c30d193bae16a83b49dd319ec20484d8869f1a04355834f0d293b9e336868c9dcb07ec01c4ee38cf21a9239ec7d90e791cd639a83b70d7e1d1a770c2fd06311efe3df865a8f071f643c14edf83a6156a39fc6bf0e7e0cc23bcc7d90ef13b761ba8377062209ea37dc6fb1db71f2439a42c9859209ea35ac3f500321d3c3e886b4896b1a8431b87d70fb21eba255c4ab018212d2197c67907260cba76cc37506f23b5e04781f9059609ea757c3e51d5d3b561ab8ed3870a0c9a768c10702613b3e3e887269d9b0e041bc4ecb891606ac2944ec9870e1a72209c06b08253b1e03280f502a201fa762c7ab0dd9169620a85a50b5619a2761c37f060a0c9a760c0c7019a00e20fdc1fb03fa19a275fc06b090a104a75ec48f01a93aee0d08528893b11a424e47858fa21e120f2c0bb019207820efc1e5017a077a75cc54d090212ca75bc3c71d6b03ec17c4eb38fa21dba758c2c70c5d3abe048848508b915462a8869c9d5b152c34e4ea781220f7c753452b88fe01ac21c83dd0829149e29580d10a4d3aae0d0854d090214b2754c06501f2111c03f4ea788fa1172752c47f0882104a751c38d0d393a861c4869c9d3f1a2c2c18e9d8f8a1e463ea87909d37199c32f81a3034a0cfa74cc4a1094e035274bc68b0d463a563e18e938fb21f5a1aac6a906aa1a5208ac11502d93a46339868c9d1f12f425f80389d1b0b7431e4e8b83fe0b241234e899d122b6c2738afa9d13138c2728adc850f0b741434e87892a2f02742c4090865) (q (ReplayFast.packedGroup 6 0x199c10250c7861643161c08374a1870f5c210840ca18307a485fc2bf046d3d9624c876d9eca1dca023c04701da01fa3a9c46908a20fd43a9876c882b123420a50bd818202fc31850bb87be117285cc3830d390576278815ca16f017c0cb86e2a16b0fb433450b3817602e41ef80570071052e0a58142a16313e475750af9fc21a3a856c143068940ae1be902aa15700ac00d8ffd080542a63e290a78f221602852c37d0d39428e33786889d931ac476450a18d020d4c34a509f8cae0c6a84ec5610b01426e84d87950b06194432b8f450d15426e39b87cb21330c6c329868aa12f181c2b285d8a12b0e4c1db509380a6029a7d2c091011e3e92848c3cb211f0b5431c508d992637742118ddea11737546f085d71bd142263c687b2a00f401c3cc50878116023c300822b0555421610f82a2a1071de426d508181220234280507f8c8212ca83ec65f0d2941ee0eb83d2a0f33a4c35150778bfa1a7283ac5f30bea17dc31750738c0a1a8a838c4b71e7141be3ca8736a0d70e24045808d20d541b62b08582a0d7074c0c2506981220234833c4bb0a05168e2d186688e7f1cfc3ee4f53807601c47a987aaa043072c1e64f07811602340c24203870e408209acf070269080610082030cd1419604382b10dc5418e051838d1e31418623a83db0b32104282fc1031e45417615e81990dbd314606e80e718a1416e0f4820e851f013c078828f1e3d416633a86a2a0af03ec82ac1a101a9414e2468418a0a311fc25747d78fae1f0a827c589209b3a7434545878ac2161a825d03901aa02341bc50499fa6176a823c639208b1b043e550439fc23a42820cfc5081940fe01d8096a07b13c4228426b831e09aa795c0411e5540ee7a98094a073023c16580d49e47017c791503780b200e281ac5750d0619a238cc2b105c61c641334f2b850a026479582e4a067068c0878148a063122c20c500f890a403a792c1891e4a04e2817c5db205b0e3c1328372a0570e841858372a05340a41e9500d83ae4032814c2c50ab5409e2af8582a04b1674811c7870f1d408617683d2a03f087c193501d8d561a7280dc6090d45406616583aea02f148c22f50158976131a809c5f70d394046247862ea01f0f9420a500d8ab6155c1e982c50799402e32f84c6a0131a9c34e50078e760c5a802c6570b01400e182837889e7145c27950018d62154a7ffc6ad0d393ff635684a50ab53fee17e839306613fe61c2869c9fef1e6c38e4ff584e63b322eec6090bb93fce2b685ec9fe3074c1e64fef82ce13fa7f6c6af05ee0f4a7f5c7c50d193fa67f483188adf15c42b780389fd3194c3464fe7897613f27f2c089010e17727f1c3810d393f867a583b69fbf07440e080d49fbb0b741444fdb84e617ba7ecc27306e53f5e0fc827a9fab0224043875e9fa71f1c3d34fd185da0f2a7e7c7c70d193f3624084a901a91d7e2b085de801f01843af875b1e061b7c00782369b13022c07780d49a6303cc697c0531e31341e697818f1a0d34be6988d2f032e3622698c195032206646984f4181fa3d02683c1930322355a663c0e501b2038c6834ca1998e32841608cac9f9715cc2f6439d8dc60f441ce4cc7856e0ad46634fc9807e108c7e3c40f1f8b3dc40384e159c2e386c2178e149c2f108c2148e169f8713dc08a4f9b812a3e6c0dc4fc187ba3e4a7cac5f91f293efe06984ae9f7b014c78f4f87807a01c22d8c57b1f0d16be2d785b10cd10fa61f483e70cd13eee3768134853f0a7c78f4f0583d23cbc78282349f730c0c1934fb78916106a7dac46d0ed13ece0388f53012d3eae1d783831f55193632686470d393ec606c803b00dd3ebe06984ac9e8315340f0426b82060562009c2bb0de63d047d7801304d53ebe0c881589f5b0ebc7d5c30b06f13dde1d280d4858b0b140d68f769f5306b475e4fa78c5e18b47d2c5730be53e8e2a384989f430f5c2064f9f8c3e03527cec10702913e6e36986fe9f33123c1534f9786720cdc3344ebd85a63af27cac56d0be53e4e24584129f2311fc2094f8f862e1ccc3a283b49f1b151c0dc4f8b88fe12b2324c6490c8a1a727c4c03708053d4629e84cd03723d4409b4f0f8ed23c3a7adc1ef1eb507ee0fd822e9ecb1b240384f61891a3d7e1ee84149e3b038c2188f1c9eb73d0413542a785a618ba0a3c1a9028d0a8e153869b05453d663b784989eaf17ec1544717810e09fc0f587169e671d2c1db43e187c60f843344f3180a20a8478f4f2d80de3c1c78b4f1d8c6a11bc24d4f0985a60eba4ecc2b30fab037402082850fa91f6607e84ac8143013c05043438e1e08d219dc33b0cc20d0a38bc2b10e2d1f560418f2c8dc3020c37047d3810627623e8c0611ead169603585a48d6f018c35b47c983123c723e0c0e51ec904ee15e813a8f7f11cc79847bb83123d6a3dbc1891e111eb62358f5e8f57020c7b047a985723cca037c05d00dd01c602e807082b302140ac423580c208d204cc0830131056e042815a82bb02140ae440f80c6103a04ac0830129114e0448452881b018c206441180c6104211cc061047104de02f81368273017c09c413580be04d2228c08908a1025e04180968137020c04d426b810e09aa3cfc7c90f7d1e4e3e4879e8ef71f243bd478d8f921e4a38fc7d50e3d00663e080188e131f0438447698fa23d623a6c7d10ed11d2e3a6874a8e77) (ReplayFast.packedGroup 6 0x1fde4418885110e3d2433686131d2a1a823f4c6a90d5a1ac4035843121e611bc249854f123a220c48d8daf07663a5a30ec8b1083a01ac033806518e2187462987e919aa37cc6698c690856332412c8c8503d2328c35886ad0d52153c12e8c7f194a03a43fb8cdd07661f8c249888299bb019403580cb019232f41a883ae8fd3314c0328c71083a00ac00d8cdd19be107c2358ccd04b2322c64b806900ca32740f4806718de032c064805b0d621ab4354854f04ba320c655818901d20acc3f18cc3075e0ca411a870f0dbe1fac3f687e90c6a3bea3f1c2b30312016c19683b3046a1f8c77f4cdd98a60194638841d019603240348067084a108464d8c6d1996133c65186b10d52153c12e8c8119521fdc7928cdd1c0a2212792c0cb019201944438e0587660d441d78cc099bb039c02d866d1e921f0c74986a10d4a11e41d987e31e491fde3fb880d10160ecc667c7d71e91328e015801b192f156c6338c95a1ea1a72633c153004e006c19181810261314e0358065196232dc2128cb48c3b22c4638806b00ce01942a6861d1962319465b86dd82aa381230ec8b118e20cac30e80bb083a0334257854b00d6019436e8c51223231542108c528dbb187405d841d019a12bc035806900ca00ac00d86dd192e10848848c948dbb187405d841d019a12bc88e86dc8e530b9435d872898a302ec88d4743850a1c9a36ec54d00d6019432586410e861b746648599199d1b76035806508421b7465247438a9a01ac032864b0c821d0c651842119491d0e049808300d6019c032805b0566314436e8cc918ce31f466784cf031211e47918915002a104236ec0650126314403580670842010c6348c7f03121b747cd828504b2321236ec0c900d601940b7817118f23f0c263461d8176107406684af0c6615342a580c900d601a4033806500b600ac66a8c6f193a320c0c4911918b6020c06d911d199a0f5c3258641195643ac67382b308f21b7436d876b0e8618742ea853108be13ac2288cdca23b02ec20e911b819a12bc015801b2211446605d801b20c6028c88bc5ff0d39445633991139e7a3b82638c41d019a02ec035806519ca32e466b842519c231c435684ae98e331c42ab910582a62002881c16706160dd26d4cda7084e36a2458c32b1161276606480bb00d6054c0ee81e302de05fc1d889d91a3543f63e290ef8e663b826f9c06b00d237d48778df2a1d337242188dc6a1bb192425741f183e607c432d4f558cb61f0a702c4cf100124563ae875b1d8a1b7c0068136865714cc19587f321fa441420e806521ba337a30cc7670f990cae88190fd083a186421489150d1e1f343e7878b0e9615242848259019a02ec2568e04842707a4159803d01c21edc037832b0d8a1b1c18c8f150d76084c87c82369c0b038403480671ad237ec6e88189007a07a40378f550d8a0ec478a8e05076a437e15e87129eb709747114e0580d237ec0338d6905661edc11b832921d1245630c8429220643f420e87f3019a02ec0348915096637ec12c8dd1007a07a412e8e2301c60acc405806f1e0a0d7c1a886c521d23c5411b49158c321fcc2de89110812237230cc7f3220a1862412c80b024214244124619a206444c87e841d0fe6033405d806b1ce612cc83f864b1cf6386c88a891104b217146e486191b5e054c86f86488c3300f403580691bea1fac07182bf00ce35843e4880b00de18641ad86c5122a3d6c41d82731c09445603580691bea39cc3258e1b00ce358434787c50f9a1ccc3c585490f6e1424195864906320c8c1c18812a22743f420e87f3019a02ec03591051ce616f425951118d5e4292887c7330639443601d87b4a20743f420e80cd0176443403590fd083a033405d8429220544362568e4aa217107486e5103895a38fa87ed103085a10c487e8495083a01ac735802b0036230c884c5c50805441e33686a09e4b0cb415e8f24a2071fcc881910589ce138446e5103a1fa01940358cd4877f0efc0f1510183d2432a87fc02b003617f420150fd884e109406680c900ca14bc6724fc7819a00ac7e3505f87b61142485c18f20bd0eee06580c907760eba41dc83b10b6082c48550fb8e660c5a87cc55f0b0143de1058588a1eb16342014fc78bee117a383c017000e3f1a1fbc03f00e20fdc38386c691b7173446d50f380d6019467284271cf143c630788a49f1f0bf47c74fc987ae3f22877c06b00d201942128431192d43b68378580a00f401c81350eb80d60194673859919a943a6064806b00ce35a4739832d0b3239947848e828fe743843f950e7871e0d12871c8050ff2138440047f3a1c60d8403490e71bfa019c6b690e30196032487483530fe60cb41d78e66a1cf439c87190eb06ca31c4033806b1ac610a42e887f8a1d7438c1b090e7099e438c874835300d603240348df701961fcc19683af1cc143a61b290e298e301ac033806519ca31c42678cd6a1cf438c1b28800a1c701948708cb921c2438a69fcdfd099e34fa872c6750c1e12d2871c06700d639447218d510852133c2e8888ca1c30334064852ea1bf032405d81e30712077286ec0cd017612b286dce430b32395286cc5051005435e03480670d020c2c1a050d5876a434e3a587e0a1a30dfc34e50cf86fa0f3a83fc0cd017641fa866c6cb0eba109c206800900e1432e15987d08d6f1adc11b50c98cc6))) (q (ReplayFast.packedGroup 6 0xb3406a4e1584160a2a702c7c70d1537ce185833c9bdf059c6514deda0fa131a6d7c37f06e536ae33383409b4f03cc052470789120b342f5862a8d6f1c1c35b4d61a04e160c2b08bce9ab72e3c5c98607172d2e3e3078609171d319e01d8c669ab301940768ebc9a6710c42a3849e8ddb1bb409c4cdd83d20af411a4ca3897613fa64bc5770071220e3368882992b381c7048c7f87ba3e42228c3d908a110562d4841498fb03e4225807e98e307340a142c983fe0b22633c0d9207601ba296c48709f214b2629c38d18a31ab488b462987be131a313c62701a618a24ecc273054924762af90270c1e409246dc6bb0e1922c6026844900fd221e337855f21521a2a442cf550d151c262cc90be84231b54384821091073bb4350452989d614a2405c4f902d91fde133871b20c91fb60cb84d7026d1fae16e83b88fcf065486f47e583620b8a3b1c2b3016d1b9663e8c81083e31fa36dc0830566037436d46dd850a026230cc7cb0d1d152e0f482348867183c2cd43bf8c1e0e4c82c432b8c3210ca192c325196210bc71943258852108465742138ce21a3202dc2130a1601a403380650dba0c942a5805b0ec611dc3728cab19be31bc64e80eb0566135c3f28259216e322c78181e9046a0ca41968cc306561fb42a9432b819202ec1958153077d1b963b1850b083a019421284cb0dca438c46a81530fed1d8e03580650a16019c6698cd518d214ec26688d50dcb44142aa405b8a96142c03580670ec6016c2188d5f099a20041b2815311ba155427388d480b701ac6f9850b00ce39cc70d8d6101ca11b4159819704b243a401e805b13b236bc29f87e70f91016e06480bb00d6016c2a985550d62054c0ed816f02fe346c04182850dc91d8e03480670852109c6fd8d690fd6388a192c213064a1d8c88547ed8196032435883ae8fd711dc02d819709ae1f9407182b30ed23c8c362800500dd0c963f58213083a033405d806b00ce0c94259907f0fda10a46a584cd10151fb6035806900ce39046a78de51ca6135c2cc85bd11b10c963f5806b0dba107403480650056006c1928e41084638dc7c08262864b01ac109841d00d2019c032842f085238cc6a587ed099a200413181550b2215441c083248fd7084c20e80cd017601ac0328883196232dc2658421195e12bc0348065192601ac658802b0036190420187eb1975220e88582130ec7142c3b1869918ce155a3f5c5b50fd5202e20e80cd017612cc46a863309ce236c46e47138d621a741e285568dbb084c36e871304ba152a3fbc53d19011fae2cc88d88e271a64285841d019a032c05d864b0966155c1c08eb68dbb084c20e80cd017601ac033806504ba152c3898cb118ca32dc210864d195e12cc3f685510db91c4e2a5841d019a02ec035806700ca192c25987eb1c82352c21784cd0e2638ca3f5c54b083a019c03284230852353c71b84d70e271fb42a881551001152e0358c530a9610a430ec4271c95152e72083bb886238fa195c06700ca320c66f8c6f0a7e135c46a421391621874109842708520cac1dd825d1c950eee20e84230852152c06580bb00ce0194013801b07761fb434e87eb04ba0554325871305f20e241c281308e27009c00d838b071a04c21ddc25d1c6d0cae30e82130852109c458854b06560eec7258c670ab50eee458861d04260cac214842300d2019c3f5911d1b5638dc6ad8def1c2e03840c487b705661c4c19483bb1cb11fae2a68c671ca10c9600d8029064a08ba3f1c20b063a41bc2c4432b8a960cac3b1c41d019a02ec86e432b8852108c213841d0056006c64a8e6c842722c430e854b083a01ac015801b04260cac21784311cd2325c71f432b80d61074015801b1c8239cc2168c971cd5084e30e806b0fd622c43f1854d1b5e0384720832b042639ac01f806f00ce01ac6b0854d1b5e062407080691bea032c06486cb0e0606f41d8825d1c361edc1d98329075e397a109c06700d61fac6b088b10c3a1f8c2a68daf00d237d4720849107e209642198dc90ec61e44399825d0426386a3f5c61d083a01ac21787eb18a238ca3f6c0cd017643fc25747eb8c3a10bc45887e30a9a1fac3fb87ed0a9a01ac03480671b4e35646f687b7065a192419483bb1cad1fde325806b1c2a1fb62e290aa8fd702ec20e80cd095d1fa601d8f2c8fc7152c20e80cd017601ac73c8e43086239d42ab8c6721b9152e03587e30fd61fa43f6854b04ba38723f6c06b04ba38642188e1a8fd7109c21487eb0a963d6c72547eb9ca2097471247e38d5a107406680bb00d21f8c21384290fd61fb42578e808fdb1ac406580c900ce153c2a58db11ad21edc194832d075e39923f5cdfd0a9637ea3f1c06b00d21fa43f18df70a9637ca3f4ce411c8610c42a58e3e8fc71f8c15987f701c601ac3f482591b911fa621887e9032a1c4a3f4c6a90d62032c064806b11060ebc3f48ccf06a2202a3f4c35110191f8e15987f701c61aa435880cb019201ac3f487e318e210c47828329065a0ebc44147e383d20acc07187b70fc61f243f587ed1e923a5477147f780d6019c6b08d630862152c6af47e98566038c35486ad0d6202d43f48885110e1fda442c6b101960324035891d0e262212638ce790a9e36ba48ec06b00ce34cc2a78d62910f0acc07186b10196032403583b3110b220c1d783291e09220e72e854b1cc1) (q (ReplayFast.packedGroup 6 0x468e28b86a0a2e30e3c8af50fba0560e848b84c19892a19d430785110969304e105866d0401299e60c8b4514ce304c5818f8f85ba082c7c74eef9dde0c72100cf491d3e1f1432b90fa8057468c10084bb005613fa100cdef040245aa8d8c5ff1fc545ae5de913d8a12281a5bac20b226641bc81345bb89c6139c5ba420184021a9c2dd855308fa1af4314c45f097618a22ddc5bb2345172e287913c8b8714145d645bb840216ec10085c30b96113c6f7919f1bde466c8d8850913e227f48b58a04a3632e745dd916b16c546be1c98f42948f142452351ad82fa0dda8d5c27f226546a65828b47072630827d6c6830aee19a25fac5170a1e2fd255ac30b1f5a04241bc49e186f20dd4165827a93bf277c4f085071569277e282850913bd469e5e18505176d080610091a2a34b2cd42828b32a347118c1ef83eb098d468674784c6a333145c5f6470b8cca0dca2a1c4e517d908061008543222217f46f7870b178145ae33b85610c2e458c20487a70f26166a100c2010a85456e1f8904ca23f3a743444201a22217f46f78201232e1c2e8ad904284031abc3858201222217f42ff8def233e466c336856113ae082c74f4201a22217f47e385ff0d5e454c6f7870b0401410e25d84c71c0b0f7c3c6c05708051c2e25d84c707be456422f42018a122f0c8cf850914a6082c227870b1776080457682fd062e1cdc3ca90428e171e348b14543897613fc6f7870b0a8612ec27f8def0056113c8cd85b51c0a447c8b54e058a1238145dd51018cda19bc5ea4543897613fc6f785430e1700ac5e045438a8637bc3859100a25b15948c2470b897613fc015912d233e12ec26383f1110e161c2de870a8b0f45ec2c351558d06090c1a2512da33e1424529820b22f6410a880c4bb09fe37bc0159196a08712ec26383f1213900ae821845f006e00ac0118f7ca0871ab48ac45438bfe45546f785431783282c2848bc08a8746642ff91551bde44b48ce85ff22aa37bc8cd85432085434e0739100a08719b48898aec8a8714244f48539872614e42a18535076e434c771453987263a4482187c30a723a4c771519f97721424501519d966a14244f6512d8bfe45548a98def089e466c8968e050b7a2eea896c30b0bfe0e0425d8091089e142440d8e05225a28128cdcbc30a1228328ccc5ff22aa37bc8cbca9d0a122772896c683224619a422f8577018200e47c280552259465618586810cd11afe35f868aa3270ebc1b94e058cda38148b1504da09a42728c8d15913c9463e17e8aeca31b185c33a86a09fd70bf43de8feaa2bf090c8af518b84f60dca7d6c30b06f245340b64eed82da3eb41bb478d8f4e1e3481342018d0602448b0902b09f63bb410091230071462628886a0a2b71a5c8ad5185881213948c2868ca30f1e1c3e151858f961e842cd51838abe19bc74f518185fa19f432d517f8aca185c8824eeb871e3baa8bec2f7079545ee837831ca2f30c2c8bbc683068145d606781daa2e7082c7a2cf451d2145c61648df29edf090c7b7516f8cde1a2a8b6c051014d45ae5069163140945a60eb8556a2cf082c8994eb787063ada85ac3eb216945961be901ca2c7159430b85d8a2c30df418583a106e9457e3418df290c7016c431515d80a23c628adc4a50aa5456623e85528e6b0e4c39a51578ce22d0a8aac6ad1fc5454e261816b09fd454623e845ea2470c2c81a4ac7a2462b1a799c3e5090a117a3f0cf330fc1453e11182a4a10f0f7c8434fad82da3eb28a6c30b075a0dca8a5cecd06e606940b6514980b6224a7a2c2fd1e8916ce33f85b2972b0e1c5ca5147a21e1a328a2c6570bbd450e0488e8f098e0f7c8a0c11900713bbe777868ea27f03441d74925836a24927bec091098e0f7c7be513d8a222f8a7e7c66d1f9d44ee1a5833aa2730e1c80e5137821204c25f8c4e709ca2fc289ac05b1149410e1c99042a2670bf418d5131835e0eda897c6a90d3944b617882aca25719e41c986a2837f06fc06a48858aca19bc442512996ae42de85b87dca24f183c77d51258346043c0b65123872629ea890cf450d1d1cd639a8ee0a23f19b4702ce050f4d2d5e33a860f0d412d465ab860f16a1447653f839314ed2e4630486171721446e0e183630799443e88787c497df145c5f75119871e333a88bcf9d02a9442e17982aca213033c0f147d78fae1a32882c4090b3543fe3048882a1eb3b9c34490f38ce22aca5cac2ed05592e3e5c78b94a1d73a4c85550e98c123bea871c73b0631437e87e8e90a1bb1cec77050cd8bba18243d187df0d4542fe1168594a16f1f1c7a450ab8c1e4162854c19b01a9421e1118594a0ff19b474f46fb8df60c7283ecfd30bb9419624a863ca0c70b343164f6581ca3d927cdc0db1f353d460c68f509a67039469944338cea10ca82ec0e521991d4e1ec8752a0b7018482e503b81c206e26acc08b1ab127662fd89d88dbb010436e46db80c21b6a0aec19302b9409601e905a9fe7037c04b44f3897213ca3dfc0630f7d114623484508a5b069c2964fc3834e202a0a5c19d02953e061c98ee29eb703cc8314f4183423d0214fc0f3053d1eae06c87aa9b5f0c146d74f558bf23fca796c38b210d3c960d38fc29dff14144554eed8042008c13d80d308bd1ade2cc86b69d7b059c2804eb782ce396627f866706f1395e05f80c104f600dc22f4e17891e) (ReplayFast.packedGroup 6 0x1be43bb849a944f289c518449d825a07dc0148667098e0fc434787c50f2228ba014c02923a2127458e81f70666073458e8587146e300c52c4a378d1e1f0c74987c50f4a1e441c1906d0416297c336902f14ae1a0c856838f0d4a294428b8a4e8b0f1a3c3e287910e66483c2b0906d041629445278a2d09723faa014c49d163a07dc0968587066643d43e18e9302f200a2517d09d154500a68e8833303821ab41c1837513c20e3c1d580292466154c2858ef515511d8e3418132893b07dc3b1849d145e28c684d820b14b128be51781210d1e426c3e2820b0f2242741f884c70cbe42b41c790e914bd04ce1218132945f2f7c33691470416296a514c66d0ce62c7a24ec1f70ec6405c096868f144e1f143e187cf14ce290453887331d261d2c9208a75146e0e4c24e4a278ac21a3c30c87c504161e4484e83f1098e12dc7f58a29146228bc51c851721fd1d8e0fb812d0ec62a8c0908aa521ea1f143c8909d07e2131c32f90ad071e43a4554476383ee04b43b18a7b15862a1451386730d120b743e7874b158e0ed23b1c1f7025a0e0c5548b5b1549127658283b51dea0b7428b8a6083ef04b40fb849d06220c2c090812b0b9a08bc1b3923f1b81153e0b38502893b47440fb8b1d23b204b419981c1039a050c2a7923f0b0e47440e086330a660e0c0b7817f02f23b641ba89e11ae633dc69b83ab005200dc135923308c61be46e88dcf0eee037c24e4587a3a22c7453983328a9f17340fb4333a3a21ab42ab855b1dba128c29841f79f1e2f640968f8f14d20c2c58e8aa7247e180c8ec91d1024204ac2a7876302be050c1998dc10b0e08bc0fb83f120160d02199c30b163a0e0c8f4831d0b0e1cc439983f10e8a131c32f84bd17c242b459f8333071e0ed48b991ce8ec70c2c1c18375030a0eb40518f1f247215522a7d1d107061a7418591d902de15442a7817f02f2052c76c837506f235cc69b8dd31ba233dc1d582c9010a063c135805f08da037c9108db50dee1d8c6dd4b1da3a20e0c25d816713c200dc58e524184160c72539c383038205e480c4a69825a3e3c5398a690cce131c55383f1247e161a534c383025a3e3c80b8aa714d248fc09083671b823b640af92430a62034c24784871fae4902921d2431ca13ef60798fbca4873704095822f006e118c2768e48a02f0e0c0b38def1dba40627c7d1d10706180c8974b598d52428258ecdef202e140a539cb1d16b2312c1c98a72958b02fc05e83ae94e729cc5628b1d188e3e3c5ac524186ce394c7248e030bae272a91fca5d04162a9a91ec3dd082d48ce25184a9209546a62b085d8a2e72e9c099c677026529c65618a7122e62c6a890cb190d113fb61ab8fec95ab1ac43018ff894832a14520917315a93bee2858f80989340b490b4c038416448432b8618960b29d45828c030ce21afa60ed22b064d306e1c983b496b7182477d8ee7071e1f149198372968f18248238ee6968b0fc44434b0598920b745ad4a69968e29a45828c1d23523e3a581c6490ab5299e5a28c1b16060e4c53351058c0e441276ec38302be3b7291dc2dd21a948e60608530a28704ac8a150e789c6265a64bc50514a115d62ba8c96a15b47641c1837306ea0b240af90ac89b73eb401c41338ef23a4c25c851709b61a9409990e6a46f059c1ba5235a16e4702919c2650f4a485a3ebc66d0fad186630c8582a4630ad40758efca45f0d2c8bec6af22f93f3e7a18fcf0fb9420e84187c28403082c10043b985ba3a342a283b8a45b3b6c18e472385fa1c8a915c217044a00e2514ca291fd628ea914c35f1fd918663ca86189d3b3a7434747f785621fda913c0eb0c6a489615b87269fd719cc7f552238d123a7674e906ca4430be407880fb030941e6227875e8eff41e43d7451f816e1dfc28f51d1a3a2487e0908984a3b30e0c01991d8a43b2e7428b8bc2a42b145c5ce51d1a42a04848e8521b9e7641b25f3c50f0a222f9a90cc505183d1c8e10587229327143c2888992a42f15842ed52158976059c1c18fef0a063b748f847498e920ed2909c20b204d48460b384bb2086140a907ca5922ce2bca833c16720cd47be33891eea41b030429747498d821d22905c0d1095948260898144a40f0e3c1328daea40b18248da52038a222d5a900c609225540661bc901906e947fe16e8638a3fb1e1c3d750d3831a434a8fdc6090cf21a828fcc48708bd47de0fc91c8a3eb182431b51f385ba1afa824d0490d151c8e3918316a3db185c2ed4333866647b276ec0c31db947c6243852ea3df159430391848ff3016c3fc4025811a00948ee51ed80d20b248f5d1d506e547a6046802f13c12c6633686730cde2c628f3c05b1115479624a8a88a3c7159430385daa3c314442878aaa928b25142718942a3bf2a742828a9aa3bb0dd41bb808f23a9476e046808f06ed25c627184e712e13c1e05c80c303c63c1a8ecc16313c1475e4b984e51329475618883130071474e2b88204959b19cc3388acca3a314144c151cf983a0b7453451cd8a0a2baa8e5c2dd07694726161827aa38f12ec6f781670a06471624384c723870f7c22f51c18c12441a8dfc3110ae219a2817c5650c2e40bc82c51bd835e0f228ddc65906313dbe3418f6ea1ab435435151b98c121f143e187a51d2617742769106a36f145c88351b5a08e3d228d9c60f0c6d3b7606781ad1db9)))) (q (q (ReplayFast.packedGroup 6 0xef434e46ef8bd6418a26ac56d0bdd12c66f2832d1c5d0cd62b98fda8037006c466415982ce199c1ba402781b21fa200dc8050036234c00d88a50fe60334064852f004e23b42828804804f0cd433b8805019201ac0348067004e138c73c8dfd1ada135446a815902de05b46c78f170dde3c0c3eb8cdd228d056633b880509c601a46fe80671ada01ac73c84d511aa032401384b102da363c0c781031e2e1ba437a81588963201409090d8866b2014282885080370334064852f09621edc3f98335100a204c33b806b00d2019c2718e791bfa35b426a88d50a1201a425d80670036048440a830b111a0d1200dc02700363fbc09847b78976201428487b68963201428888a6866b201419a87f30962048440644b19036079419a806700ca009c00d813106ca055219ac81b100a1fbc19a8509102d0cd63f78805066a204c271884d103e06d425888df0e6a2364341886c8fdf0cd4409880509c604844004335866a1fbc3f98813904a20123f7c335100a21bc402805b11450cd619a88a5066a142c40285090fde197c3db47ef900a23dc19a47b79fde207a19ac7ef1036033406488130a5e21f4194866b0d1a1f3c3a5806900ce019444783b7076a06bc16a8a7b066a37ac66287b71aad223e0348067071e0d4419d4813900a14243f7888f0242204a447c8050cd614243f78121102a200e17e8ef28fdf201432f80cd019214243f7852f0a0a3fbc401482187060dd240dc8051036208428288ee904323d440d88fb100a224c410850500b6170444748218a12220c28288e71042183c30b838911d623a447fc6af202523d6449880509c6234c40dc805112623d427188010242206a47ac8cd019a032429788fb1126201447f87d70cbe3fbc47a806900ce37f41968d6c920317ac22f48ff91f6224c0348067227622361c787d69037142440d44b180b6223406680bb00d6019447f844d0b9e12c247fc05b111a0fc41fe888711ad234e28288d291f7229c40288f78a22233247ac509102923ce29b863691ab1f5c1969083042506de07081b71e7e01c2452c80514e6144428788d2901b203428888009127201402d88930fe6228e2e8888d0a222292449c8930696016c45185c10d09224e46e8805019a032403580670a5e21bc7218d51099e3942437c91f0a22237242ac35f02a9201640288d4906341143454805900a23d402d85c111252016402886f20ba23fc338805b0d16224c3e285cf0b921e4447d88f3204e081c47b883110a923de1a48ec29063417447f868b0f8a1e4481387a5041620c482e88ff0702240430788f6900b417447f8671100a441c1ad868b21fa215288dc7330631441e883905d11fe19c4034806504c60b5482e88ff00d6019402d868b11261f2c2e785c90d8223ec47988870c7a442e1f884910899441e82e88ff0ce2081c02d868b11261f142e48791204e23ca69ec4cb1a7941762e8914891ef3a5c1c7830b06e60994139921711ed3f661c08fd8a0833f6c139870a9fb717ec7ed500d8d56446a48ec67512393fb61c28fec9e031ac47804d59835a35624ecc38113b11b7606e86dc8297041c0a543558d020d5279ac6b12019245602f8914847316648308f350471242e216803f00e11eee82e84271d8a1eec00a800520810bce042890a8097012c77242e985e60ba406a501f8716407a87ac0f900fa12ba788c0fd1e213f867f0868a858f0b1c82b50e1813a442a85bce5109ae39027d5c0c30a5e420209ec13d068100961c1808d011e030c0628fab004942b62b88219047a0c341024f07847a0812607c50b0aad2fd60908f0694eb2fd453a8c0ea10f067c80c5017860640d27fdc3831ffd3fce046808f06f138ee7018e0b05023442714ce291c721a7c71d4dbb812236ea7e3c1ad06e93e3e240852e9eef0b0c16385ee9e1702f49054e59871e3a5a0d1c1a30285373e0218ff28283068c08781409b770f7c01c4db587d6117269bc341067a06a40a14cf7817a48e2624d1f10a0518c61698630980719e47fd4be982860cea5a1ce2f1ca21a7c7294165898605945a18b5ba3f2140a5a1c4fd09fe117c0b28ec082c3058427f4b058d062b0c334497192e2475a089c341022619a2184c307061200e2561c30d15852b1e0d5815495870c3c01c4a85890212b253dcde7197238346a887b71b4929d62888be894e72404477850d11bd29c625c85171dd126867178e0b0766368a4c9c9931342145c4ca49a9935214344cf41e38216043433441c9818203440f141bf839206fa533c09d030929061c6856d0bf609cc2f78a4114ce059c72c837705a606b47d54a69a16e441a520c56d0bf609cc2f785f3012228dc5208a6784e615b42fd85f30bde1224843845c94c30e8c7bb4a4194620e340b38e5906ee43847d44a378bf63b22518c38d013a0bcc1544a2f8c1212d2513cc49203524c659784e516851be624881af0ab5161e1c98e96894b1f6c3c8909c893b24c4272892c8667199c26341f782be14c2014d1d1070600a4358869d0c0607dc8e881d3066507de8e883830d621a7425d8b1d0a9e0c447e39142805307dc01486670616131c095849d094a100c1ef854f0b0d12960fb802923a2199c2638121093a1a1c096830b06ce0c44095831302de10741fc8ec108be153c7248a270c6612947fe8e4b02f205fc78584691b0e34446a7826b01be) (q (ReplayFast.packedGroup 6 0x47ea90bc609242d48c623b853d0996103491884e89f8b108c7e2503d88e640f28a5c04f03093f167e287e89ef70e0413992491482452a318cf7b0c620dca26dc303202e136a115c56f04564a1294cc3e9082d447e356901295172a2c5564c3394ea30ca0b0c52502c1427e88f8588855717ec139838105553e7e3c88733213e160a310c6211f3d4a5e02a881a97d719c43368bea8e931d2431c4fb98716087c7dc4f47870a0c0c40d83471e8e0f2a94ac035004604c282ac091090e415260fc6970d360f2a605c50d18092f965f28511181530366068be7183d4a4e32f8667067d168620485a09fe31ac41c48ff0a51b4a34892833b049e0f24948c19b251f04240b6528d83460cec127817907913356666842d19a94a2e2b9856d0ba5223e2af888e9e2f17dc7aa8f170bd94a263038636a50f0c2c0d352858c0216528e1c60509a93b8e1fd84c6834f0e0c0d3472781ce1c9a198c331099a3b8a847c5fb23860a94302908ea3e31a742fb91d0834f3fbc2a781a723e14a0e0d6852ea50317ec13985f2a4ff199432e833ca4fb11b40cc87688fe704243f9527581ce49d293dc389079d3ed60748fb4a4f3189c31784890be549de1ee841285cb09f4172525b884e496a93ac2b70dbd49ce2358189084a133c93980111e4549ce2128189099e2452938c56d0b2949be0c584f89cdb0f7473644f9876606f200bc48709f21172007c00f002e1042936c32d04693ace0c68eb2a4d703840384915922a10323c0c41f1f411bc6378878109d149a60728072a4cf06a40a4526588d2498e1ec84529d6711b4759526183160ad43b4525f810e0aec36f4ea587d23a927c8c43f1f2140de1f09036a4bb06ac0a1525b81ca01c2232c48708c9420e07582bf084e1ada3d4c27f0f513ca679483b30316420a14ec29d1f79168e2d385a29cdb10ec20a4ccda4b633342138e6ca4b7107c2118cdea4b3141c5d652418bfe0bc49204ecd87023b3292bc3e7098d49560c484cf02713d4e06c8f528edb0394218876d093d3c8e791891524a700542064ecd9d9a06941b941c5838a155a472c20713b116ce2b985b2916b0244047808d06f6199c28148ada0d222d428288ac904723942838822a4a3022c0478f569f57031c7d5524f8116023c34b869905553e9e1be8ff29f4b17ec7d240319f4e17c2012c031003a0092888c30b1fe5438e047808d06163b322fec5fd222141d606380c50122023c83a4c5d82e206e2627cc4f09e23172801c031003a100a0aec10302b93f461c38fd09823023c046838106ed1efe1be83768eb3023c046837f200505763df875902b9285e2ff90088ca7427482687990ca6438a2a0d11f213914d650b8509182112d629a8541096949361c0924b04de47aa925c03902d64772924c56d006a09cc1898fdb1f2a3b34244816b08b9491e04780911f2942fe3008401217d4916139838113b2490e15580f11e3149061c5821f054948fe813859d040e08c41314a8b9562125454552398ce63cf48995119a2320f3a918c7570ef948a60b391609ee33dc43f4522188fa12ba90dc1d30aad483e139902aa4170acc11b51e988d612628ecc7570e9d475e12382629217039448549a983ae48a24c9c993135226d28e7d21b2035470e2fd85730bdd41262b2860720913d9e0cd8f66a2fb0d5c8be446587d613d4232517383c600e2089c33d068206a40898142a2b3082c84d4f8984de3b32010c0211f1145260718f2e9f8f03d40ee42c7891e0b1a0d3c1a71f8d31a602e8c68a28f0bfc18c4c6980be018c63441bb8a7e06ea05bc05d01c60ac405b51438d360612883c057098d18b6247862c9f730d247dc4f11811e0b3478850d9904a274235bc4790d6d430e06c8070a12311fc20c50898aa603f42ab463d906218f2108c041050a084436e462d85a618b2841c1bb0e5b1c0c396506389020df4326505d8d624292822c36d0a053f3e01d80949f67040c09b4fa38d6217e48524f8d8206056a7b9c37d07993da61c481849e7f13ac0b64f1787c6100a786c2b51e19193632680ff095d3c4e26784e898ff10e463f440f87b611c42074efd817a03442574ed188fa470a72cc44f09f9331600f8cc491b3016401c83fb11b137ae043808519d5331601a840294f7021c158827f1df929ce6ef832d1c5524a63aa86d891f70e342fd912e91ef1aa42ad47d181d23e320d1c10f034512160248ed0883712141f2841a802f004400b87d091eb25b44da81b5125123be2128fa289ab17e426a48ed808e098a475c35f22f9144e30985130d4123a6083814491cf148c8ac84fc91bf0df45308daf1ed20f2a24dc4690935236602c822e91ab138c7e748d3860a3b52466c3050cd122962848a52914719bc30b86a087db198c27f850307da47e2449c60f204e20943c8838f0f624242447c637211216021cec19908da0e72446c46d033248c2437c3a9079121b61c78231067921463d087de86570cac344481b870a206a40bc45b09f90e6631c81990732205a426c37d079520968558f3b204d207e1a681cb0791206e1a38fb8902f03ac2368efc902b182472c83cf05aa46d2409c0591b7520362ff9110800b021400080051e2520162788d748e7f19e439f8ee2900303ac7b947f382fa05b2039c05d00e51fbe23b90c28fd311c41ed840c8f6f10bc7d943c38a7a063481d43bd8786) (ReplayFast.packedGroup 6 0xcb469a40698ff601a406480bb00ce01940aa812103c101a645385b300ca019c0aa81af10fa0794034812710ba218c420833b071e3d2a2d9c1e50ce2019403391e702aa07340d7806b00d216cc19d883b10b61d1c85b485b80d6019c6a58d4f0996354241dc67100d601947a0844d07e20ff4778868b0cae0bf43e290a710e51d1e43e81af0e8e01a40358065099e13346588ddf1c863d0471f80e50fcd1d1e035806715064bf46a445b390fa0e3c7f041e58b66019c0328155024e04840d781e511ba16cc8f3887d123e218c43b885b00d2019c19d8cc922f20e3c2638911076e0ff43f08747123648b435691b11075218e43e80cb01920ca41c983af10c512c62588d4e90c7019c6a98d49099e38ba2d9d0d70b9a171c43185d110fa01946b7867900b6227c44b85b322561f7c360863905aa16fc91f88988b6701ac03486050c1e182444c85b31135354e035806900ce354a6b7c5d12269218e2e888629aa729cc6a94d5580d6019c73d84d71add299e9818d54839f073c533530d8cce130c985c27906f14c261398ff506ee199418581ad1e123f6a08ac4bb022942a61b886689e47078c2628ee49a0302348544915922a343c0758d00922b037406f8e088023133c7918011122933be041808919dd13d627a84871b693a6e0468e9b25fe4a3a983c38106e54c1673986351c354b1633892c49e9f11a424c8f4f013133fe0438083011233fa70ec4cf099a3872981d30309ae133472f53039cc2133c7334d419a920ecc6a053018996352a97fc6690987130c2608038a02f394c31a8e0a87d70fac80b52fd899e38aa97dc46f0c6a127a97cc70318b94bde2ad81a10aa541263379048a5eb4a042448fda91cb0b5447252f389ca266a978c4a90c9d4bbe2fd857b04e217ba7abc38104e63d5a936ca090a122efa480c48912011bb60ca832d0dda49b270bc08f1c2d4bb62668e6aa5d72b74584840915f54ba605e80d1096546668cc8c26a5cf143c2868b76a14715e42bd92909d2b0df41b94e919d223a548954fd3a1463f4c8f152e580563f9a8b9c065009245ca971c57908b617d22f2c6630bca140a970d1d52031140606384590a02140c7d486630be94b7e2918500a5bb133c3f452db810e0ac436f441192e225f2172ce531b82392c72082e51bc908ce20882328fc31f8485552d9a562124421285550a164ae296bc4cb099a354a96ac4bf02612ade2838ab6a59f142496752d38a0e2802968c50716f11f4e06f87d2a59f14144ff52cd8912117277dc7351dc206bc39885571d263bea965c08b05453d2e1db8f4b1e913fa601681308a3f27b42838b3288e7021427884730a3d1cb610a822100710b8e07382e30e5a06f23e9c4690fa5303e84481db0aad2ae60d78c0e95070edc3a287470e661f1c7f449e39572278c0da8a82857b19cc57c42bb857a0aec6ea44d583d24aec93642d18c2226ba123ce8b048e0b4426a52c98222499a963c4b90a2e1362962c6730cda2c02610ca7518414b0e24a8baaa523045c092803898bb061c62e526d857a49b2939c0e924e53db623e8f6ca31319dc8c440b7810e02da400c46f100105960198164a1c30e2487040298afa00a282fc47120bd45a63589168a4371ac490d478188d61e02242c14d0909430e01d90c28ddf122437747ef89961fba913c179252137ae0418dea809701940254fcf88de489a7d6c671230931c60d08c709e5703747954239857e08e20b2c01f02c92e061868fac96e32dc45c0851116f13ece21c8f8a9dcb01547724c5d81b631727bcc13100ae4052735c18f1f6536ae1408fce8e57017c0ca86e285cb1cac1728d108e5707a43848f150d8a010492d8cb72576097c70542e583d21c24387872b057e081c1188dab1c16098c075863505ca3de2734c05307be100a6d5c59921823c543628e690012496c6d54e698b32430438a87610f5a36ae12f8cb68e8703743a14ccd834a40e2665c2cd0bd63f5a664c65f1b5531066208ccd085210942108cca98833104664842f0856334a664ce6908623322620cc411cd54b0635485529e3704ac08c8574924b0f7478d4611924a259a16dc2db0c2218e295fc5ff1d454af61c482f5039e0f4a8a7c38d142d09161228204a21b1aa434a504782860d540a450299f3a0d547f8c10702853b46358838920523fc2742c3f9098d3356823868a989b31342aa477f8c1e19d43bf4c4da02a3b447f34c4b8bfe3b22623d0431fcd31162af859a988333547394c3d8c020e1c176914e859f0b3c74583728f6b125474244118822310430b8c46882318243078c3c846731146268607189504e6041805d01b24432037c0d9007601bc36286e70eae020c02e819708ee1fb426b87b5002a04e41198410a5771c3436986dca573157c5ab885108654ade2f985ed256b0b3431752b38d623fe23bfc77f0c6d4ac6307888e84d3021c13452af8c1e42ac428859ca55b09e410252ab84c60b3e1678246a55306941d752a78d560e141ac92a6948f291c4ea52a7864e198434a4a458a0e2912875d0eb0f1d49c62fc9270a47f157c3ed87dd0f221e4c91f48318cde20c431b52a58f2610ca494c04307ea24a404b507384163e7a328c55d0ca241cc2f752a3889e3f9a109c4e304254a8617a83d28f7711ac3dd529f831206e294ec3e9082545d605f9174a53703bc05251fb894a))) (q (q (ReplayFast.packedGroup 6 0x26d250ac50914292a4e4d884e31335292608d8038948b1ac41a681d713ed27e60ec834b05ea0f224fbc3a11ee5136e341824306a204f409184da93eb0fe4788413d861e04f24eac52309fa3c0422a845922a10d160d1834492f30e841a5915e914f041c1a048a18a22138c44144ed870241020f5c4ed16de07ac5b28a4318262a22444c1d9254121863e18e930f8a1e9490b9207203513b65b78b650cda05643ac83051daa089410b820711860e7679c904e8737405c725420188b64a020f5cb6b04022dbc82b87c31d261f2c36087c50f4a1e4413e8b6502b20ec41ce839b03d62da21cdc5fb1d923f320f5c66d0c1248d48369217203618e431b846d03d60e6c07588890fed08065b58b6f20ae1f2c36087c50f4a1e445b2820116d219b43049235209a41b431b91a9008a13b2100c15916de2d9482b83b10f961b041ce820110c12196838865a90c3415c3e2873305da18944ec820722662a52100cfa504010e76572886110ca435c31c8e9714d218dc15a80eb07392276301905c8e4f0d7c83c4625860a0d5c80f42018bf609cc19a8a31040114661af89108403188c3128a6101aa057c3df415995b2056439388a70ce63d243e187cf1d261cf43a5851912f2228444e8b2d152627e41c9912b1f0208046019095076a11ec0cb81b3244925e67a487c50e663af47708a7e8a332e3428c8b26914f2a5c17e90a28e4f2c8456c815916de1c9c093897a8e4f3d243e7874b0726333c2858e970c0a183c3048c1b05ba1c9c8a98a43025e1d64453812712f11c9e3938a4513a91c9e393850716f60cd45be472793ea0cd44fb451987263d2474b87cf0c0a183c304874b17122e2c60d833505ba29220acc12d16ca2dbc56c815916423d243e18e930ce60e4c8958f8108f63af4450889d16fe2a4c28c82010d7e3d2c15b87269d7b3d243e18e93225618141c987cf0e9619cc1df901b220643c482a8a2082b3059c1c186731e921f143d28ebd165a29fc6098a3d1fde0e3c0ac8377089e0994139875f16553fbe7a487c31d263a5c855901b0c0a2ca419a8b2a9d7b1f0c74987c50f4a1ccc0b3802507063e042858fef1d6e3af43338265089e48dc80c875f033e452c00d91059dc22a8a881d0fd1e9143c65488335154504a618281291fea058c45350d78c0a183c3048ae1066a2b8a869c38522f921260eb8848a16f14245c350a788b617b25b9cb710a1e145c5b950a38ce63bc454b46138d7e184c869507b8d62074c93d50798d6241ea768c1d320d63b4490d50578d163d243398ae6a0ab0b7460d504b8c46189406a5039a52a47e27f5d2bf1fd527c62848a8e913f227c4f85037a0f23f9a7f5c38323e13f8680a8cc51ef13f7e8a98f789f9b27c42848b629f7f02fc7df4fa985ce0bbc06a4f7d818203440ed42e982be0ba20dbc03d036d3dd68dd8fea9e83068c8aa4f35847e432274ece9d15453cbe4588262880701642014a95952a3c9e8c18a9089db13b43a94d6585ea359200dc01b26193c8e00d8f229c2f006c70b4d018036340274dc01b1d353c8600d92fe8987006c2614f1b8036428a772c01b1dc91cb600d872c9e23006c948450180361402782c01b25c13b7e00d8f1a999b006c6664ed180363b42115c01b04553a6600d90548aeb006c2ba44db8036136a310c01b0c413a3e00d8f269b77006c81b48138036204a6c4c01b24992c1600d8b049adf006c925456f803615ba6b2c01b1ee9236600d88d89aaf006c8d04d5580363c426a9c01b23d50ba600d82e891bf006c46f42c780360b1a0dfc01b037d352600d8dba94c3006c5304d3580364502184c01b0611332600d92329587006c5614c1d80364752541c01b1ef9247e00d90569237006c81c49178036412a488c01b1e69243600d8d88920f006c7ef48dd80363f3246bc01b1f510b1600d82c481ab006c06a48c780363a6201cc01b0071230e00d8e8e867f068c19f48a78b623f6a44fc50716c1226e1c093088e1709cc38592809133006c1c1816720ce116c8ee4897803642fc926488b809e029a43ec0a7212601449384159870605642a748778cce153a439c7b123fd205e00d84c3102e00e2189c313060a04c22d8c01b0b61219e00d8c1c90c7006c10b922b0af24bfa42ec09d1ead216e13291c290930d7c1e4483d8bf61a72418c01b1d6e3fbc13784c2900f066c0bc81da826b03647828f2f016604d23fdc56522091fe63588ede8037006c3fd405b87ae0fd200dc05b024e006a2d9c6b103ae0f32066ce411bca166472940cb8d620e2479040678a223942032c5fb0bdd016e02d806700ca075c42a40c9884636b2035c60723fd01a61c1910280b7016c034806b0b82201a035c0690ff1016e02d88c70ba2479a02dd1e70b9201ac02d80c90b2e0334065890d0c5e183c42488d680b701ac02d85cf0b8a225a064c05b113e1724483406b80d6016c44585cf118501ae43e916f0f961b043e287910abe15f4343859700d6019431990270b02081c1f880c905aa0b742e985b3089903268b787cb0d8219bc02d8639019243c22d9c491106246cc303883d13b2245a034c06906a216ca424c06b00ce29a46aa84cb099a3592420c66f0c0e335241dd3031aad16ce433806906b60d942d988c68e8f0fc480a45b38ce61a2c3e287331dc221220f2c4d71a8903260358065110e442c31e40bb9b32) (ReplayFast.packedGroup 6 0x46c0a2801916321a24920826505e20c5474582d10bb602ea430c56523da23d22edc6890f8a1e942b285db0c2e466a05dc7c31d2621840ef90a3036a02ec85748619432287c50991af13dd1ca62ff838b1ffd0b462ff82ad008e18cc13e8c5103be0b446c98d9b1b32320c159902501c61ca2184c68706120d9c4fa80191632262c4c682230d121f2c3d08989108315948248607108209942ce82d5054608c4476430993ea00643438f2d0d0a08ac1fd84010b160c24430422b823604bc11549f58d0e00642e949eba4ae105a3dbc0d90f6d07ae34381ea82531d640944831a10220c24f1c6ad25e1073e1c381ce93bf03ac97d49c98cee4b1a4dcc0d91b551fee07487fa837703a40dd47bb81c21eea4d3d06913e91c2e1c0870a82cb00d40b249a5810a33ba19bc33725910cc633b833091bf1d6446f47b780861eda4b0c03f1f8924d6073926091df06347da48b581ce3ca2435c8b51add1ade2fd9244857f0afc35b47fb88d623ba0ddc18d037508ae796822a8f5730446c446d5a3b6354a11fc67b0ff500662de85b9047e262c00c90df12a61a3c3e28eef040e437c3c8909d07e200a4095886b245e131a32bd01523bd08fe08f889d131500662e085b9047e006432b86d515de456451646d58c22261a32bc11f1281184634787c50e660fce2b08f74847f006408f8aa30b7224d48ac89b88033006408f868706ce1a3c3e2879103be368c2dc802d805a08fc86f9178847f278c84e874713bd00b6551861121be2c2a00cc5b92342056408f85b9047e1a1c34787c50f4a1ccc3c88381005a4b141b388e91a9e017c94a86571dde3bcc86f91470602254c103827d041a42747ea83f107e6131c00c865f0cc648bc79a86d522e6013c65b87ab1a21195e8d0811f113908fe551868f0f8a1e449628ef321be195c4f58b110b021d1c11f402d811e00b406180c520d23bb249bc9dd124f141c54d489d954a2a0453c924b1551136e1c08936823f049c08f423f8a0e269208fc12d023e16e42de85c1043e3b0c12e83050eb2046c097922f0aea19a411f866b0b56292444e84db0d1609943e287a51322249c4b083f1188e142c4c590ff0a822f224b0c3ef089e262c2ee875f179124de7669192924f280c4dd921724f5227631283051f720e2c1b99085158a3c6208fc5b9023d21862628668823f16f408f4803a466131a26dc4db0e8713944c044db913e25d45b48289a2b640520d4c4e512c1048e0418742823f049c0d4811f024604b49154123825a047c514828902462564493868b0f9e1d2c3e18e930f8a1e9428389691392269c49b89cf2446306c7c0827f0a1640da144ca290d161f0c7498a9312b226ec59e8bdf07263e047a5850b035e3132091c8031625047e144886106923b0c3ac837f0692085c1818683048604f4091811f09b615d474d89e090c30a240d4c3030d060d24121833d068206a47f84289824e170434381eb14362964144889d258a1a246d789570f961b04304886115a247fc5194dafa58a36bc34487cf0e961f2c36089671d223a3449a4daf8d121f0c749886124990a2634381eb14b22274096896d258a1a243e7874b0f8a1c7c49d87eb05ba0ed41c78daf04ca0a240ba8a0c94b34b14272899f132e26644308f48943717044b891d1060a1d6496286890f8a1e4450d88671daa131c10383f10b12467a50dd1d114b21a2229ac5350a0a141c50d4a598f9e1d2c8cd9179233a492c52c4e91983618d4748486786ae0e1433384bf097a219a52ccb3b17b6296482a8af2a4f7281c933c507176148ce1fc8a48847f08fc91945c38b862ee2873d0e7135546263049188a49b26e44b19201137d492e3048e90a47f244c7ea8908a46f1894301520d82aa48349334a03a4b2280a919c26f040948be79a88c29e9b1ac47a6522d8a0a2802915c60320ba49b2393c38705da1c9a912c6710ce62bf2906c10702a93cd61378f34a40f230c60451f9a5aa131a784c1a51e113a167428d34a3e3230c60481309d0b0fe46ab4c099d0a3c422e5c5cb18112fbe0b4850297cb2f942878bee87ff0ffc1fc8308a2f345e44f44525838e14928f5c30506fe3b0c8f392a91db1479e182837f1d863f5c1b951dd8a122c22154c2a9054947562858c46a0730fec01c4ebda3822c9c2ee4bb3897640e475e4abfa3a23f324ddca090a0e2eca401c9bb024e200c55f51c387f60c1c52451a18d5a46c281cc16b207145f62838aeaa2f31424576515d89ce261281cc4bb194640e428151558a164b92197c7310e7a0cba4d4c37d13514506083925ca26b0fec69a512b9efa1552885c0c105f115661fd8558a2071ac475040cb85da032a878c30b205d435e3008ec89cb308a410c803896ff458c2858e588ab315ac2008b7e8a4b14942ac4d8f8a0e2eba013c9931a5633946b680271b1d42de09f83ad067527ee1a683a9027e0cea491d0b713f506d649181b513593e967d28bbaa14714245a542a9a2ba0aa2838c50d185941062b88f1083c3030406881e0a02f2f148178bc693eb27d480a4fef85e227627d2c50914093dce1be83a1245d30268cc8c089ed3052c19d4f01a2963c7c7b44ebda20e04c22ddc5bb17092e367f88340971702f49064b89897619a25bfc8c316092df61d583ad01a92a0e8838a82949304bc5244b2d898e4a543c64b278a164a8a54ac99f09c6)) (q (ReplayFast.packedGroup 6 0x29bc30148df929e164e2c988df0eb2085c52489b30b9a16f4190868507c1270e56d8c9291bf164c46686b10c4a0e144e190770042237c81549c3919a1ac4263865f07423d1a2c9c9b3119a270c2c992b29387189456a88cc9367131c3ac886691bf09ec05f80cf01a6237a4a3c5d30496286a466cec3042e251c7f6812721a6067c0ee80b91492270c1f18867136616f4570868511992b864a390d30c4a3b5c81549c3928e3fb409390d3033e077405c8867098d26ce2e689479366251c11385d29367047c2df8bc0882326cc20849499386252256fc495131926ce4b889b28847255c961849524290c96192842280e749a403980d91a1d2b760f5897c82bb16640ae461d9c82187465b4adb9bbe109c6f14ad1a4f217ba55bca931d6249e42bc8ec0952717bc2f880910b610d661c283590d560f4a537c2f70b7a284a52ccc8b1ba2109c6e44a339a9e3904688806f80de3942515cc9d1bea109c6fd4a299c6235441968de6943f1d641828f20851b0a348fb4a1b86061a0c19e83a906061a0c5c643e98b560fa4760929c94332dcc5b892e7170d270e6ad89c2837b03840de4a13a5560f2a4fac4810aad27c6097807e91131ac444449b3936613844ce45d79c9e391c2eb8e0087770eec65a842519610eee21483ba92cf07a495d920a92af255c4b349ef8a22390a211c4231c6d27a633b917e93872e445cc49b78956392a4b3cbf31862145c606495797ce302c6064423996e108c720494f86663b4a4a5c6810606206c35583591e8e0ea41258b8c92932e3c5cb494786b21aac34a865f254e131c7fc8591246d249e8c3868a9047227c411893f032e249c8bf85071419250e5d78505177524fe6c78a0486130c24495c5090a0e2eaa26ec4dd047e2e72493cbb716c245fc5d7490796822cc4590917f167123b696c842b21c9236e2b28617231a132c2cd489d89ca265a2a7c1670706153c96f84c3120e452a446c9d70a0e2942411c67117d6141c4fe4811a0d2208a2d6c4bb0adf0b441ef8502896f40d42ba8b04871719c48964205a02a0fc48028ef0803300641c58af2803312dc1c5801902421a1c0f69069024a045c2b7901507f600e460e84bb237e1a141028af9258a2b2c34587cb0d8216b457a860923fe28b22d6c5c5096d081610e826f0b5a081225bc4b707162bba25bc38b0032048496284b720991846103909a87172234339868b0f8a1ccc1c591048c1b059c1f6438b911a0e2a2a0c38f10d50e2e88a854107160064090860d07fa24aa305c4450aa5150688a889d0b8a0e2e430801911b60e2c47681210a6619cc34587c50f4a1e443e1904d1faa445443283f105f6131c80a84bd0a82184449386730d161f3c3a587cb0d82274c40887eb23fe0b743058e8c91db04844764861a22a2a7a308cab713cd150609083811fe62184788438b8716150488a85cf0c1b2a242728a988a8319cc34587c50e66183433985410c2224f61f8892ba02a24da490c9f113b523b688a919691b72234339868b0f8a1ccc7708a80911b049c00c48658ac221942c04861862209bc1bc8ecd251d210616a90648717048400c42d189762d6c65140199316253c00c838b10821ca41fe82d087172104339898707164132420c12d222a2502394c98109ca25ba306cee1153d182e1da80e90c1a182c1c88f0e8c3704ac08c856e8bb74734576459f8c122d1c87491c1111a18da26ec495251104162009134805312545dc40198052172426e895709ba2bbc08284dd00322c6434487c50f22427425bc3f1202a07b68be89e8820b04b4343836709ba00a400c8b190d121f144748d4f15de017c20e87a50f2241b42b0909d1faa01141f884c7202a12dc25e84630f7a39240f6810507b21ad226ec0290b921ca21c5c3f105a3405449085071305065e4fe8507173500b6461826f219100a6016801916321a243e18e930f961b043d0868705a2065c5648adb15c22b8c014812d06ce0e2c515806b0b8a2b921c5c2230b8a2104572402995c62b7c0f58ae7005246848c6851115b9065e16885db10c200641c58b190d1229e42b287c30ef21f2c3d087c50e6646ec3de830105fe2ba42048fad1dd2167c26e861b032e3eec11a486185a22bca2edc2d100322bc21c5c12d00590b46168802d00322c64344812d21fa24fa168c01916320b444b389650aca2cc48c2861712d90b46016801916321a244c5812d05a20e2c2b290fd15323eb430b894a8717171443042d180322c6434487c50f961e84016898b025a1ccc1688ee111d90b4600c898b1386492c4e3402d80320b44016838b0bb6254c495915912790e2e4af872900322c64344802d13160e2c49685c50f961b044bb806b12f50e2e39482d100322c644c585c50d121f2c3d0838b11b523b64a4823f1285236e86f89468e530b44394898a90c3251c30889b68e53261c30889408bb72c6434487cb0f422bcc56c8ae915e208fc2e28af48717260411f898c861348b44ff42d18032262c58c86890f8a1f0c4c48e930f4a0dfc182902f132102ee61d82dd14dd00b618485c500322c6434487c50f221a1c05d836705a2077c0168da285a3468418440bb86120bc42ff827d00322c6434487c50f4a0c5410f92410716099474582ad008e0b4439481df017627a48ee88611b26366c6cc8c830566409446d854a81770c24394821f0716) (ReplayFast.packedGroup 6 0x136c1bc80bf05ce0a8c0be8f848fcf00644e6801917c2006411985930f13271435dc95b077e1f7c36091ff1271164e00c8b3e8ac70fc487c43df825a0f7a1f4c30510ce087c13989d905ce136a1efc86701860c8c1ae83e9097604bc182875901860d7408d85b107bd10de95682790476083a1f4c30506fe1d6408d812f028e16c40ae827911860f7e342866886471704053431f9fce051a11bc16101a9083e1b983af02bb0dcc0d28378814f030c1ae80a70ba505668078f610bd9029e0618261025a029a0a0c0d312aa462a053c86701860d741ad80a704ba09641288323063e263c097811b0eb215d40a08597062a00640ac92c513b24ab43458593149227441f487cf0b460f7c1f890930e9617b434b815d09223bf43c4814711ce12bc06b87290d161f2c3b287c50f2210dc3f38987213e16048a4803d0ac61b143638f150d7608dc107828519f505760ae855b035213940d7899f212a25423c4cac512aa12ba053c0c306ba174c43380c306b6029c1bf8305009201fc05e9019025a042405e816d1716311a2d5c7591491029e1bf812d014e030c12c811b0956094412e859706ba219c359835b062a1d6418289d9025e006491785750b4610443348b6d0b5605747c2869d017e0a6c26d40a781860964128825d10ce0d741ad812d0cfe046c2558597062a15cc3ac8305025e104405392ad0b260fa42d18ac702bb29641ab8a2b03d208dc38686bb02ba01043c4415d82ba316a183d19d060e466a563c1eb16d90136026807e94df11142ad41dba5ee076c2ad49f1825e0e122f0c57b0bc127460978d5693972b1c88b40c386fe030a4dec8df0aad17862d885e1011e2a4a0ffc0d301822b4417c81ff04c525de0b384c108b6140a4aac0d3227d253e90c8c30929b157c2cd90230b05251e11392708bd302fc060862e8bc3189c2d885e90bc2031456f40c3825a030a476c8ed084a10c466c48ed99c610a473b450d8a1a29ba456c45b07dd222692182a48b973a1c5b640c3824e030a0a2c9cd138a43644de40c3828a030c1ffc217044a1d641c2c8c310050cce331907511850c9e2e58c150a0a309a183c39322f1030e0a28867064e199c18383850666200c06180c720d2493c2988c0e870b0c9c1838667028a219c19984c7100602e406180c503b63ff42e0844915e50cce0a28327066622b41ff4145870a0512167cba915d20e4c5984145828a219c1828ec3203e085c11388890b7e173412b82ce8777067c2ab42cf8d521a5432f8305059e050476182070eb2292426383f107ba25bc4768f7d22ea1d0431783ba91db1aa434a866b0aae23dc2858481092212bc562894d11da261c2c48947129e0cb453984291925253e4a78c64928f1e3c3c88e930f621a944b6893b1d1a273a476c95912aa254c476895c87770eec51583571ca632dc72590831c812226182901f028a219c44486ad202647ac8ba8b029113046c3ac8ec3042e0c140a282251186131c6dd866b11120fc40a08227040e407c43389471efa45d43a091eb0496174c2d38fcb0d2e4bdc1d7898f0e52427c2588952928f19ac1f889471dfa051c62385230c9a12bc562898f0e52427c4d08962928f15542ad850b0d2e174c2d38fcb0032272c4e689bd12b647ec4e841458eb225dc0a28867060a3b0c8f582270236033c06981470a5e311a33fc01917810c86069910a828b25dc0a285f720123b0c1128217149215e446183050cd216f434241459d86085c1128a490af200d4461822710ce0c14334814513e202f45c58817028d051601a81451186077c190845b17de205c5c5852f1f1e122c06983af05f22b7433f82cf128e25364d084b112992b760ef841113424672190c035028e03449748add0cfe10644b783bb06412b76208832115b9051e0b69018828305040a3837495e70be48eb4aed9416141c5da4ae58796092419d48d38a4e234a571d2e31f32205a570cf6907912b7e2bc8a931d8218ba56dc5e706f12b562bc85f494eb312427f48d394663942433c75911a6085c0718867100527069119027138114365f28c170a1a3002537cbe5185928ce53a8c33184214346034a1b8a1a2ea24d9d16b24da2f045a3919a92ef087c7614549892a15224a5cd4d1c5a0cb46f1494787763f320aec15d1a511f9e7088d450fce376246fc481095d224e85d92b681c704b407143579956388c2138e1a81c70d5c0714237a18208dc1598e268b2712f452440e381c60e1612d8ec281c70e142c988ff01c5222604883df149118968b083a106b3068c19d40e381c63b0a190c527119a264c74040e3870a26cc02b821f0b260d640938227128e1d64053821714920f741ef88670ba623a412b824b25160c842d18fcb0bea1a5c60f836f07a6067c28186251112246c23380e3113d189646f8fcc86b34a9c1c289b300ae171c2c98cc52006219c0108d490b7e48f43558127040e087c12582570c4a029c1ac83cb11d21a54330901d12962224530846711ce489c1bc85e301c625ec4bb8975112625fa071c0e30c39057621884271a35038e2488eb901c632e46498c77196232ec632815d1965253e2148d4a81c7253c2148c951bbe390c6c08d4b0566038c26682f2929f28cc6f2494b92de237e255861d87761872466cadf13091896093894a8b270e1431288cd0d62164c40d8ed30eb20c1c95988df2386))))) (q (q (q (ReplayFast.packedGroup 6 0x91e19982bd0c022e547c182ed0b7230f474590d70b92098c1af85ab06660af430085b9172a30f474585c521ae15b493890bf01160fec69780c1048e224a15ec5c5057a17241138333004e18641bf832320d212ec80a910707f616b40b58039237e19ac88991788c330e2c83484bb202a441c2d6816b06fa146409843238646139c7e6438b832e139444f42bd871649b41c58227004e186477382bd0d1118663e586c10c32281c5008a0d21fe182447946198f863a4c3e287a50e661a1c8cb892b233645e44d9916b0a1244cc75e827f14a50e2e199838b137641a44c6837d0a310e2e2dc85c90666009c113854122421f0c74987cb0d821f143d287330c320e2c4a48ad9151218e48998b6f148609fc75e438ba2421f0c74987cb0d821f143d2873307162f545788a5715422d1c8d58ebc8717181c8f1838b0c722a645278ae904fe3d1230ccbcf17b62d5c4c5850b22d1150644f927b127e47bc0cb4247a3363e941be8c1d224e4ab42a0423b8bf215b4745824704762b422d5d15d1f99089e2e292710b721a1c34285f90ada491c1fd8401183a089a261c60f14090ffe979897a85c70ad41d982e287d309c49778f950c4611721c2c6b700a60aaa1bfc37f09ce2a221bfcaad09ca2a3a199c5b90b8a0ccc00c9271248e0fec2008c1c8667006493884010ada17e4199435d96d6139c5df434983da3b8449b43338d0e00643428226863f1fac37c8e8c85cf094c12f8de51c1607a410842278cd22e24199889304f2034c568422583d24aec384406b94be2d045ea806b17b5085e59991b716610576148907a828f231c2ad40a78a12275a013c027060a029c1a48683048645dc08381271a6d046e1398146819310244be40c3817201fa013c12d0236009c0ae80c30b9a2f02061c86701923b0c3ac837f060a407c0618227042e180c34e86b30d020c7a0aec11b01923b0c182901f02ba0dfc76c816b0186049c173838f0eb2089c1128217040e009c1c2835d0b9a0c7c623866b0a162f2c5f08bd90d8641b21aec603225e174a08dc0c91d8608943ac821702ba130c1bf811b14920d7488f83e886bb05740648ec3044a1d6410b84c306fe292422d8503024e046c18280c306ba0d6411880c91d86085c11285ab004e089c1038bdd17962f8448e8bd282bb03241bf8ec307fe085c1128305203e05742d5c7590236230c2d89195014d0ffe2d580c907fe3b0a2d5c027178203241828ec3042e407c1bf815d044e447c2e94593881225321f7c3ef007114e62f785f10af2117226dc6b7009e0aaa013c0271f72029a1adc8cd12dd009e013822706b50d5e7138cab1c360d5c6ec8cc7057d13666968d0918b634a468d908319f5047e01e925a804f047c2de80c9014e047c880802706060dfc76182170eb2089410381271186173c26c839d07bd136634487c50f861e9474984d9202e2f3226cc6890f8a1e449119027179d009e093835b044a085c08f85f7014e0c0c19480c909b204b4199916d0eb20dfc5248fff02360fa426d897106b20eb412d802686b30d641ba40279fe24a3c01344db842e200a26cc24b06b50fa62fb83e9102e116c5f7861f0a5d10de31085ee87df130c45640278a4e009a1f4ca93011e16c48538038823f1d641ad8225042e047c09388c3098e48cc39443df913a25d21aec36f15c50d6e0648ec2863f046c097803907c22742183c82510da247208fc0a70606032418386830486047c2b9812702250c1e05380c9025a219c1bf8ec3040e0c1c55a826522021a243e2871f1376147c143888c860f03247618207024e029c1818867060e0c7c337866d138d0c7e1bf86890f8a1f2c3e187a50d823a4c18f901706b62d3a173c30306fe3b0c10b82e723ce09045f4435b986a30e4536806b186d0c7e34487c50f222702183c0c90eb23b0c10b8a49044a230c08d8207014e16c4183881708b619ac28586890f863a4c18f8bcd178a2d5c5e4431f8d121f0c3bc87c50f22142c30c8589204e19541f883ef080a13645d0430786061d64431427b8cda47ca115c2310abe167210fc48f256d050630791fe81930d24053c12d0192087c1bf80a70bfe0bc4156804f07d208ac0a08f19217a278a0a0c0c910ce0fa400c827a819304b4115886701920c1c182837f0c6203440a08489091e00cc18f4307819218141bf80a710ce17dc7ff835b060e3a5c8cd435b814e17dc1bf8fff04f7030c1ae8bc08193219c061835b06fe0c14053835d0b9e171413080c907be1ab47ff86450ab64bdc8ba9019022a083c263802104f50f7e061835d10ce0d6c05385cf04c2032433f415d93c20b9c94740c986fe447c2fb80c8828f0de40ae928e81930dfc1828759023604bc54985b104f217b452483e51a92116c0a38f0b1782077c7e680c911ea07b428f853906474b4c5d540c98dca36a421680c885cf033c13d815c845716f4053c0c306ba219c1918019014e0d6c4e640a7814e0c8c433801901860d745f040a787be029c43383230032030c1ad835d086e08cc11583fb0b560b9c35d801913890b9e13782e684570c8c433801901860d7421b823307be029c1ad822b0f1110de2dc80a687bf219c19180c306ba164a191c867014e251c113837f0ada0c1421b8057248e046c81c40a790ce030c1ae835b014e0c8c1ef87e705ce09bc3ac89f085cf087c182837f10ce) (q (ReplayFast.packedGroup 6 0x1ca458c86890f8a1e44173835709b226fc25183f117aa31048138285125913b61e7849d0c8a400226ec0271551128e84e90f9187d127617b85cf0d5e193c2a687130e522d0c4c843cf85ee125c35783cf0d36193c25185310d5e155a24bc10505d212ec24b8f39233e221c7d24497804e0df488f8bb285d30df4475408b8bf6276415590e10116027c1748a6125ea19942d881631fe908de83589d5046d12262918a6088bb4a0497a845c82bb1ac485c83a102ba40aa200c9af09c62662174c2730e161efc276848905d10fa62fd82731fb63b348258ad086bb0e3c30284ec8693276416a82731e921f2c360866d157a3354847860f157509d68ac8a5e844f369c94d86b6842f1abc7f541f3a0de43da0acc56b217e0fec05183e90ab104162dc806a817741a425d901517021562051d06909762c12035c5c901460564113806b061600941a4840107f634d42b8826f1e0d01ae0518159020a1714090822722021a2c3e587c30f421b0474981f322021a2c3e586c10f420c2c1c18b1d06ba01ac34587c30ef23a4c05d838f06e6099413a86091fa646e410b8b7a84eb09d45b4449386160d141ba40bba03642ac74b8b5101761afa10bc7cb0d8218e43e187791d261f143d28275042e40bc8dc82dd14c907ce880874307fe12740f9894923fd00b611e802c8717037c7a7435d974a2f7c5eb8b6b22fe2f42082c0a3020a056218fc52304cf11647f341ff93ea156a082d24724e20fec2008ac30ada08ec08241f3926207fc5918b2b11b62ca20f3d0410cd105660ac85c503e6079c13383fd05b740541844267a2021a2c3e586c10f4216b41ae831f1f99079e11385c522021a2c3e587cf0d821d2c16d81590b8a07cc11391010d161f2c36087a106860e2c48390690976405488383fb02d600e40f3849304ce01ac300856e84cf1a2c3e18e930f961b043e287a5203647043048ebd240a0e3c1ca839723fe3f9431b826705c21eac236871b105a1b8a249cb6b09ca2e921a1cba309ca2da20f9c5c903e50c7e26e8fa485b70ff426390150cc64a142ca8697111a26ec18f851e83e7171434787cb0f4205640f98bdf17b62ea45ea823f16dd07ce0519101044e05642e2868f0f8a1e943e18e930f961b043d083290a8207cc48382db11462c9c8b142db8f863a4c3e287a517a23af48748b4704ca0e3c16e830b260e295a0f9cb3b117e2f3c5d18b6917ae46cc204912716ae183c16d8497092610cc2d0905b03e60d0a2b7c4bb070210041fd856f11120dbc3d545ad97e216ea173d1010d121f0c3bc87cb0f42208c13a889e82d705ac2d64275979e2ec45388ba282b3056493883fd0e52028c2b6924724e20fec2008ac304763c420ffc4e5166105661c2822724e20ff4051856d248e0fec2008ac30b8a18842fc81590afa21f45ea89911e220d4435d823d23a634446f28dc10b3209d4729862f05ce07fa310c3850c411aee1a88e408c43089c93883fd014615b492383fb08022b0c88085c50eb2188411d80391e221aea3acc68b0f961b045908b6b148605045b346bb8d161f0c3bc8e930f961b044af89890812272435d814113191aee52d8a5116ae142c8a94621a2021a2c3e586c116622e945278141174116ae4cf84e512fd0e161c29270855b072c1e942278b920ab417682ad044e17143c4834d8ff21aec90d4227855a0bb431087590b56089c3108759055a028c2dc834c849b09340aa434d8c320bdc31384ab074240ac8e482c9006e44ec20b814d24da45ac7e6860911d90ab605182ad0c420d3439446b38d620df41d09161079e071c08a861fa20e44da1a6c227069a028a30cc61909c6139c5bb46198c322e1a1a6c34d0c3d188635982ed0c421d643c4c22723a11d662e286b3044e028c37290d706961b0a37cc1d307123c02372d1691e9a1aee07f88de8c431acc176822701461aec31086c386160df41d0902b05920d6235dc2270d661b0c16a86870d7626ca361d16920c63d3235dc2f70d651ade358855a848b0c3412246b381461acc156c601070e0ab41d0834b01420f22359c0a3044e188430f45418a8226ea33fc37d20f1188e2978f8f091e193a30fc30b06fa0e8481582c906b2187c13146218696028a113c0a30ada49c41fd8401248e2b0c1138d35047708f49564227814649c41fd840104760ff4113838a8c3f0d341e4814f227518662728bf6847716e430c861f0bf217142b692711126034c56892470475187e93885c51f4618641fe919b0c3e49b430789428c3f440434487cb0d82220c4ab8a19084618da30dc5271ca239047258cb7084e286230cc0a324e20fec2008226848f3e5c0aa422786fa0e84815827910d5028e12380a3044e00643008ea3249e0d241fd84011a6a09bc61e40a3848e089c05191d085f309e469a423b84f20412051c0a30c02187c30d80a3848e08ec00c921b0ff212040518edd0a6108ee12385f9220615b493880a30b8a009c34385b90476224c06980c105f204841b38f2e8147091c30c80190146440a30fcec90031186e52082468c3317e4123924724e2440c1c1816712ee015c00d81611e090d2630d9284814747440e9838902ce450c8a580a30ff10cce40a8a9686471ac42ab83c9035a14c215ec68b0f8a1ccc1a44247848e0ccc15e85c521ae49b2123c333057a16e461e90d7048e09948b590491f49) (ReplayFast.packedGroup 6 0x25dc833812b183a2b6a1e2c20520f60e8c1d2906b042e1a1c53086f906de1fe42418e8f251617d211bc4bb046d085e1028217040a0bdc83d906b074a0e8c90d88dd0ff10cc62ae92f485eb09cc10742e9871e46f216dc74d1eb1081601381f5040908ee49e8588840b29e43398173040e24f482741f58c2205ce0138173020a2f340b98105140608145cf80a7166e22dc3368f490f8a1f0c3d28e9304762f1c16d850b0a3614749728fe703ea2f2211dc205020a05cc54f8f4906161f0c3bc866d14062e7c25d88bb05ea045c8838f1b096e3bc411d8bc50cb2269c1748b650a16139477442f5820a05cc4c3420582e604140538b37153e2bbc1028b9e83eb113c90286091d7a0b8416e85d903ea1fda16dc30b140612ec408918d0d4a2f141c78b8122460b447888f40851316f45e2427586221402102cbcd05fa0e4c86f8ee10e623a4c39e833082e7009c0b98205233619b48b5904d07e20b6a102c17304ea456426d820484eb05cc8cb4205914a0f120b9c27502e608145548a0d11a2141c5db84dd132108160b984db094505ce13a80a70cda3d243e287c30f4a3a4c0b9830b040a141c14482f50702438c8d084c309ba49ec4dd902f20360d448b88bae89bb0c2c25d8117202a441c1f884b7110e194c5e744c38a0e2ecc4c142898cda24dc1448aa2840b3d243e18e930f8a1e943c8866d13da281c4ee8819078a41b48ac91a10412282491a92052036485c17089fd0332146c3fb417384ea19b426d82050a4a12ec834830b1282045c88384b702e50f161e289dc896b3f6477589d8878f0e3c16a86be84eb0f1c01384b50986029c00c84db04e9130e053801909b60bd225ac0a7096a009c00c8a8114f22a943398aa90b0e0e4c30291f3066a288a25ac027014e006458c868b0f8a1ccc25a91592136130c4438ee115e1130e399857f23761ef417e84db145912d655089370e8e221a1e3c0a700323fbc1e38027094709d455443c7804e16f417a817286b3009c8cb40a7814e04148cf8359014e466a1acc4dd078e04141ac84e7094617044bc81ea89470f1c1ac866d014e137425a4359814e0f1c1ac85c116c613945ce4359814e0d64176866d0d0e1374082898506be174c03e826304622efc5dd855f0c1e16743ce879121f2128c1f89015175512d693684b50a12130a26ec0a7233620341acc3590cda009c10243c7814e466c1ac80a707623b9c3e287cb0f861b0474983c724da137413e82ed0ab2142440e88190b3e276489e455985da09f4053926d1dce1f0c74987cb0d820ec445788b30b3e27648b544dd89ba142483989d689bb41cc529449da2b2294a1e3c359101a3b9c3e28791014e16f41e3850913ae484c50243c794a6484c5dd43c5a2b2275a1acc027232e029e0538a45014e206c1a5830b06fa0e84359824f06b10bd633682059e921f143c882050a4905ce2929015168a2a82053c0a702e60bae1af81d71e9a45a424090f5139505ce0828173044f48940138a9f22262bba0b9c10502e60bac51b8027258a2ecc11342eba2b224ba0ecca3703b105ce0b985c1004e24dc25d810516590af617a82eb01aa12bc24e417382e61c9c0138105146e2ecc58c8937044f1a2c3e287c30f22280c0f6927b05fa21920eccbb3126d05ce15e817303b2029c08280270ab21a1c358837d09b905ce0b982bd014e1ca4372867e82e70af41e2817303b3075c8b4807d139505ce15e83c51b82089c6888041083a029c08286b10a6615ac2b7855b1c964bdc0b98531091e121c24582e51c923a2c1278e3b071505ce0ec82271a22009c35883b10d0e41a429184dd1ef203541e38109055e382c6c381730fa915be20e85330a9a112c2228da3196e131c8618f250d964be46c3456b804e154c728860b1fbe128421f844b11d238dc2638e41196e353c6da84d701b2258472443c5814e04141ddc6870ba50af658c83bb06be029c08280270d621a1c15e83c509ba15665018525127615068ac8aa88a4b3d243e2888d20e624da26ec69d09ba180a15ec6b114de405415e44dd8d0a3de408485e503c50eee1af8105004e1ca47f08b190d121f141dd84ed09b9029e2de8c4b014d14062bd92ac848b15dc12244a38a0a4b4a24ec6b10a49125e3338e9a83f7009c0fd4489a0d2225a239c19308e50f3e0748eb285d3420440b42e781821402053c027020a0b9c0538497094618141e785cf09120ba21e7c027233612741abca690a163f7a053c49705ce041405383cf233e0d5c52f43cf8c0a3a5c1c782e8814f125c082919f092e466c24b8027079e029a276caa920e6297a24bc2e70c7e4172244c38f0c324754667435796321a243e28027092d0b9e1ab810505ce122226ec3bb137d125e83991968913009c25140a7814e24ca1abc2e706ae0e3c013837d11fe4554667919a85cf26a42e7872905cd0eee4468a03182624da173c3bb0b9e04141be911f16321a243e287330f860b9c4df8bd50abe137483991bb230228ea1ddc3570d5e12240d683ba89130d5c357802706fa125c0ec869d0bee41a424492e4892f0df41ab86af0746156c2548cc91d1e199c822435789da0bdc1ab86af038e433a1abc49705ee0d5c424830886af0d5c276c497004e0414251d19b093b467c44683cf9826465a1abc49705ee041411385cf079e12742fb8c1f09da3aac13082512062))) (q (q (ReplayFast.packedGroup 6 0xe84310916102be058c1858fa720560d2c13c8d6508ae00e4127811d0c49092612b824906163e9c01383a10c43207c09f4249a2c20c2c7d385e70d620d2c013902b04ee0e8412483c9033a44ec03581d51a021164184419d8bce1ac4815827722c2449427d8459033a0754680424986960c2c7d391610742092419dc625067642dc89284591ac9179e81585e72149186609588c28c2306b448d438594820e12305c5cb247117d611181048bcb41cc43945d9871e1272249cf6f0925172e10381048187007406145bb8d163d243378b928b2b08b410e80388b270d0470d45878d42466a2bfc59908f2432a2bcc063011211c436f45778566152a2b8d09b1d3915be04580188ad72eb428b8b9e8ac707e4013822e880310045ab45599fea199494042a1a1ba1e62028c0511eb628741508eac8a9316a4829452581ba4b6a280c4690f811286373875709ae11dc92987ec87e700fc038890b01c2365a1d4cbcd15de0e4c59b43a79c4a0d0670e8d470996350a19fc1c90bd24424317430da5ae20ea17bc4cf18d90afe0e487d8848340c420c90912255076684390c4836b02fc7d741a392fe271c204899e833b06740d140c9836a0324185830e819306d409f81d9082203244698113250d07660da86810942076408c830b1a6d076694a81311586229a0e3ca19057d06d60da8971038e484429389931ca1071e1258172819310440649295082e39020dac1c70b9a104446992111781032620881df1b4625ac4ce80c90369071e0ec84bb038d07665969287038f149c255835b132639320a3c4830c5d04fe1a5862500d705142e48243028a01ac0a2834b027e171c1a584111ee60c8c4db413fa1ae171409f406b849601aa0a2c34b02d21ac428085d11da20c340e38113061e441c0988033020e0cec1a0838f074e0ea4335814707823cdc76885cf04c6081c1f9814503b208f679e831c838f05a428083a1049e27e41a58ed10d623f4411e83f3048217440e38ff101aa4a4c47380a715d905a628085c1069605a431242bf997236946f38e551c86038415f41698a4a08f4280834b07420df419f865d0a920d2c17686c3074245847b389f70d2e0bdc0b4928c85ef0bdc6b2928f08b2136a089c65f022514961d0834b07923da4280823d0a4a15260958e848a4b174412581731781007e019801f045d14766ef84771bcd14061a789791ee6174a0f7c06103dd0ae6024807e84d3140421b84c6848b09bc12241ef83de0ae413443fb898e0fec78845018c0215c410e8594886f198c85f88c285d3210417443e98e5a0a8a1f3c675255d0eb678888c31dc50e8e2858a2e857b40c420d841707ce13f2123c681221904fe1d181d71e9a45a409f85230976079c15e90f50cba091c42443a3a0ba17e436143758ada2b42174c4e71dce1f343c587d705d21522141c2831bfd079e25d9015220e0fec56181e6867f0c2c19f837484033ddc55b411b8af2080408d430f8d060e8a186c667061a0c3c8838e8502610bc618582f10bfe3d5c7ec8ff504e602741d684dd086d0bbe1858fd91fea0eac26e83e905de217226ec57902c616c4396809f0555118e85a846287a71a5c34d83d289b7087c7f341a3834629d2261c20b0b25044e331866702250fbe09581190b620fba252c609094a1a8a251d0eb21f1128600f91070cce34da24ec30b1fb1100679d90f88647172c5ee424d974e10245e9413f83ae1ac42ab8f4d0902075c191853113f604fc12643f380aa08ba1e2c5090a0a138c50743a3a2ee041c69b435f8cda455a1a6d2a50f65016e8ec805a838f071c4374349811e4b2a10fc21f0bd9022e013808a86631abc95f42ad8ea646a211bc2ed015507de2b184c681570e241af82ac811707dc055808b040a048454a408b815608dc102868f0f8a1e4439988d115522be404583f317b5022e2fd808b04e60e8c1038a3114c20cc42c140ab840a0d24055821789c604844c040ab840a08dc7a487c50f863a4c3c8827d0762085c1e280ab069a04844c543c5840a0ec411b827d1e921f143e586c1042e1f0c7498791108e212c2cf834d1545085e1028217046e3d243e287c31d261ccc3c88aa515ea0d341f98bd686933d243e287910f8619b411b81f706920f14200918f10c910067a487c31d261f143c88205069a048420043c5840a04844a2434983ee085c7a487c31d261f2c36087c50f2208dc13e83b1040a0d241e288b3115e167c1a68bbc878b3d243e18e930f8a1ccc3c88205069a0f14617434d8bf6022c139834d07450f161f98b0c87470bb41c48273235a3d5a1a4c1f7042e08147a487c31d261f2c36087c50f2208dc176827d07120ec455e885310ae167c55185fb069209cc7ab82070b0619441c791ac81573d243e18e930f961b043e287a50cda48149118fd5242e08242cf80ab0e310d36103838f0ca2160a11bc4a3046e0e3c0fb8205199e142c6f7834d0a1e47848ac8a50846f07dc10291d1046e0d3410291d1046e0e8c8ac8c96874708148e8823723bd0d3624e91de846f04ac44c41f7840a07dc17684db0ff2081483d83a3046e0e947b1423782ce073c11b41f7842e15f40fb8603220608120fbc20520d6074c3588389069a3a842ab84c30ff233dc25081f70df10d361028217069a081483586b1071241ec1d28ea1078a0304261853109b7486c10244c382ce) (ReplayFast.packedGroup 6 0x1054364926a816702546f1846d082a035c6f480b31bae03dc64984990ee6105420d40b38106018c04a8de3082a0adc31a89df079e1dcc6ca86c901ea430c64940998016377c0318de7082a02546f180f101de375c6ca80991bc202240598de9056e18d41e740b381da324c04a8de31bce105408f80b31bb9047e236803f1ec902ce6f083db01de36540c680f11bae018c04a8de308da105406b80b31baa4b6c3ad840d09963792059c0531bc203b464980951bc602cc08f8295053316442b1411f9926047c6d940b3812a378c236841501ae1b1436787570eee3d7424f85970c6617a204cc0ef1b2a06340788dd700c602546f1846d082a035c04c86c50d9e1b243ab877725b602cc4ef8dd507aa24046f4409981de36540c680f11bae018c04a8de308da105406b8099093e277c3198de908a6375496d82990eb602ca229c9010e0e169c85a429981de36540768c93082a002493540b3882a02546f180f11bae277c6f4846d01ae127c31980ed19261eb42cb85e8813303bc6ca80ed192602546f1841501ae1dcc3ad845901e2375c0768c93012a378c06082b7056237a46ea85eb08be395c1ea82990f5a165c318400b9bce002c23a8de107ca02cc67c80f1013102ce6f3800b08ea37841f280b3192603dc04ccdd7056e0ac404c8de8816702546f1846d08a6375c07d80b288a71054229877308371b2486140b388ea378405980951bc611b420a80d71b2a178c36286cb0d9e1e143818777093e3abc27585210c2a106c6f485af1bca13ec1e185e782e235d22f1cd95007610549354475812a378c236841508ca1dcc3b886c90ed611d46eb80f101f603dc67c8d95192600ec9354475882a02546f182b5056e0ac46ed8dd508ea33e42f18ddd2186149464945e388a213c42c3c36f1ae9149606083dd087a104a23ac0ed192637a404a8de31cda242c6ee4465882a02546f180d70931002e04a8de31bce11b40058cf901da03c40778dd708a6324c6ca80951bc6105406b845980ba1dcc3b786c911de000c0384453882a02546f180d7093e277c31984591bd1002e04a8de31bce11b420a800b1b2a03d4649803b1ec901ee649803b012a378c23684151ec9002e04180951bc6379c2368415017e11943a688ef00ba00040058c9301ee375c03d8de10716114c13e8285050217546d98fd71ba901ee02e8c9300f63afa232c415012a378c06b8f58882b02546f180c1083a379421584251bba49dc6ef440f895237820baceaf1bc1043e2f5836b08ca168c85e40999202375204ac0f301f233e46498fb1021e37a407c8c93012a379421784291bba39b46ef40958d8e1b4c07c8c9301e633e401d80fd1b2a03fc6eb80d7012a062c0c38ddb013235d204acde50d8e1b4c3628757021e37a407c8c9301e633e401d80fd1b2a03fc6eb80d7017a103c20a8ddf02ea11146ee87ef1bce12a404a8f7f137209f423a44a982de05c46ba8109101505d60798cf901f2324c0878de90d961c0c07e8d950c8212ac2998175207511ee7e18d7488f33d4c36e827d050211d66d98ccb1ba910560878de907ca10fc20a440f9bc2103c23a8dde881f379436287570d92043c6f480f9192601740798cf9010603f46ca80ff1bae02f423887e9081e24d429284cb0b2e376c6ea8de7217a3e642f186430952188a23ac10f1bd2190422cc5a90bd1043e6f2810f1bba03fc6eb82b701f2324c02e80f319f200ec04180fd1b2a035c217926b0d8a11646f3847b031a1da222cc0f901e633e407e8d95021e3774649803b085e49ac22c8d7502e21eda22cc6c70da61b1407f8dd701f2324c02e80f319f200ec04180fd1b2a035c22c89351bb6026604c828106de375222cc47908ea377c8588de0821f03fc6eb82b701f2324c02e80f319f200ec04180fd1b2a035c63f8ddf08f23794214926b0d8a1b1c36689350ed21b4c3978ddb030e06246ba8d39021e36cc7bf82850fc9043e08780bd01723e7419b83391b760f840fe8f22861b059c139830c88af2dfc4514423a4fa3d6219dc18b0ed10aa67bb82a8861b226c75b42f58696080a094c2f51fb20b4c09442778cee18248d14249a442008466290b2836f447454b419d861a299a0a3cea9024234c209fc6ad217205ca09cc6f304d5029e2758526814b3a64747855280d70c2c1be83a11f4e009c1a5806b0b6604fa035c0a524520df47b9806b069625e41d080a7079a0f2434b82d50272440434587cb0d82093c93f85ed0c0a18e44ab8a69129d04e61a7837d074240ac13b8f7312f20d2c03580a52452029c1e68697027215b47aa85c9043e051c1918a331c9904e61d8834f07423dcc4bc834b014a48a405383c902de28cc2938e311b4a174c12b825f031610746e181b71971029e05281cb004e0c2c7d3813e814b0c2c7d38f7300d60d2c4bc902b04ee09e490791610742029460f819d014e04e42f6824b24fd04e6053834b07924a6c0cd8605028e17a43178e1703ba119c880868b0f863a4c2c382491c5a38246878199056a096c09c8cb48493466c08a8fe71812108c50c419d869e2f02052c34f1782095c0b9406b80d6093c035845706960c2c7d3916107420cea035c457049245841858fa70bce1ac4296834b004e40ac13b920f07420d3c1e4819d227601ac0ea8d0108b202940538a331b863834689828514b9115e1858fa7004e)) (q (ReplayFast.packedGroup 6 0x324c48586cb0ea213a403dc5470a7636546f3848b1d7501ce01e8ddd083a37940298de3080a1e04226875d0ea213a42a3853b1b2a379c0a881a102fe3f1a01ec41d1bca014c6f1800107f2112421d8c931bbe005c67c80a11f0a3654090854700ba265200bd0c30d9e1ddc00b84cf1a72052c3fd8d94802f430c36587510d8a1b9c01d84e91bc2151c29d8d951bce052c00b803d1a71016e3c0804300b5017626584cf1bce450469c40599d7e3782029c00100a6377402c8f8b150a379c6ef8de50842132c5af405980a6377402c8de107b2000420e8de500ba049c0908f8519f2010c1fa874f0eaa1d5c36790c3192611042428ddf25ba34e202ec053202a149c4c98de680b311f402990151b6a131a029c44500023ecc6ef80631bca015c78581b5095612b45428e8f0c66119c2418de71bc237a426586490c963d6c6eb8cf9056e00ec6498ec70096096c6ca8d391b660624091404b829a3aa201dc429007500f67358d7480773dc4861401b821a131a005c4311bc9001e237846d1bd20b1c6f34003898e044c9044001800233e40768c9301e2375c0038de70036365404a8de3082a035c00580031ba9002e02e818d08da4b6c36480748007000467c80ed192601740788dd7000e379c00d8d95031a02546f1853f08da000c33286610cce035c854836b1aea376c04283b31e1900060038de70036365404a8de30a7e11b420a80d7010612643b8876f0eea1b4c381800b0376025c0008041007623bc6d98c9304aa375c16b809a8017006c6ca800b017a05bc0b880b28037002c0038de7244e35d40c98003017a02fc060890d19f2020c07a8c93007603ec6eb80951bc6001c6f3846d082a01cc15a82b11bb60dac6ea400b800e000c33384ff012a378c0038de708da000c1b68ddb06e206646ea800b19f203b407880ef1926375c6ca80b70a7e0ecc38181bc8017000c1b68ddb06e237540038de7033202546f1846d01ae002c6eb80fb01ee3654649805d023e497a005c00306e23754043836d1bb60aec0038de7033202546f180d70036324c07a8d950a7e002c27c401b812a378c0038de708da105401d92688017001c6f380951bc614fc236841501ae1c143bb8498800f33dc80a8de5007a324c0768cf901ee375c001801b1b2a014c20a80951bc6035c05e8547009605c42548d751bc2002c234838b06e2000400387f71ba9012e01e8c930006006c6ca8053012a378c3e887050eee016402583dd0ff6377a02cc0951bc6006c6ca800300a61f4437f86d3007a324c0768cf901ae025a029c18b0312376c19b8d38809703b467c80030cc2199c05c80411b66042c025403d8036365404a8de3018200f469c8de500a6043c6ef4053899e1eea01ec003017a044418581488037006c6ee80b9018202fc48f8dd7017a243467c80f500b1006e05c80c1017e247c6eb80bd121a33e407a8c9300061984333841501ae3d4c13e82851b66042c02a8ee503f60f542be83f68017000c33286610cce0a048548dd480131d44274400380f637746f280091926026467c80ef1b2a02546f1854701e2375c02e800b082a035c05e80b90532377c235801b1bd20adc31a89df24e61db43b78d39000600f449a87691f3a36cc6ed8187020e0ce46ba83e11dca13dc3f9401b813233e40048c9301de365420a8075012a378c14c8ddf08d6026467c807b1bba014c6f28009192603bc6ca854701e2375c00580d70d961b3c38187771a6618cc00d926f1bb5006e06080b919ee4a0c153862d0ab6168c34c84f700350a6603d8ddd0182043e1ee843b082501ee6f280091926026467c80ef1b2a02546f1854701e2375c005841500f60fcc367877713be14046f48de107ca16a47db4099821e377405c80c1001602fc04c8d95123e375c0048c931bca105404a8de321863d4c36286cf04fa0a14140874d0eee36cc6ea8f1d1fae37a42ea85eb24ca3782087c0b90182002c05f80991b2a247c6eb800900b3324c20a8f5304fa0a141408db31baa016414c40998012324c01d8de50016105404a8de30a8e49ac36386cf0da61ddc20a80951bc6035c05e8097093211a420740099bca002c20a80951bc6035c05e80ed01ea33e46ca854701323774004816f02e235d4254928f1bc213ac23482db08a100260768cf9012a378c04c8ddd0012377c07b8dd7082a373c36c8777100237a42218548813300242928dde801302546f1846b01ea36546f2800b082a02f43fd87730ee21d6c3b586d30132002420684cf1a7205347f8409981da33e407a8d9501ae02f404b809902de05c427580b3a51e35d204cc0d7017a025c82f840e80f703bc6ca80f11bae03b464980951bc6377c2358063082a035c06080bf007e3f2403885970d8a1b3c364874d0eee01ec31986351bd23e643158ddb0baa062c92f92651baa17ac6f0407b812a378c0778d9501e2375c2358063082a035c24d849f1bc214cc2968d75010a061c49a927525b6376c6f4810f1ba9002e04a8de31bce002c29d8de48017379c0058ddf013233e40598d9501ea01ea059c08300c602546f1846d082a035c05988ef1eb102ce05980951bc611b41e78c9301ee375c15a82b11bb6375423287710ed61b4c20d8de107b640f42c3441b81ae02fc2f586dd1b663f5c13e836f0bce026a1e7c0951bc611b420a80d7023e1dcc24c411f8076) (ReplayFast.packedGroup 6 0xfc07080710d961c0c62e805880173794001803d0a6600040098ddf00c6002c6f18d3119f2020c00a8de108e2005c01a8c932186036401d86c50d96132c267805d0e06379c69c84810a9a06ac6ca89cb18ba35d404680d516fa0abc19d8dda806b005c0098ddf0016378c6f28447009634e42678b5e802f004c6ef80150006002c6f18d3119f2379401e8533083a10a4649804b1d523b1c12d825f1a7236546d98dd70312010414282e31f36376c0b88d75034a4a3c1b48fe70a46192487a40158016378c0098ddf1bca000400b8c93085200040058de3002e324c0018d3119f2004c6ef90c30d961c0c3a88de5000600f42998f1309d234e426581070296379c7e18014802f3a9c22390430b8a4882005c013001500566ba8c5d1b29002e0018001001600d46978cf9000e0054649400b9bbe00546498de5084a002c00b8cf8802b377c6f28425013211245af401380ae379400083dd0026324c21e807f029a34e403d80151bc6017c5af40138026378c00ac4390a5611fc02b8001124a16d42574013801633e400980079bca10c486186cf0eee1b2c38186c70da60364001803d0a661264236846f08d2379c6f48de11f86024423c8d751bae31740038d948027000c000805907ba10ec0838d39021235d40c7810d021604046f2803d0a6601ec09b86eb1d8a1c043658c5d1b2a3b1c64990c30862378c23f85a4801700047c280039bca00f40018cf90002013c78f8c530016377400a8de302fe36540be8d75030e14cc0b780e903721c04364890b19261c143bb875b0dfa10ac2aa80131bbe02643c04013893211bc2348de91bc235643778f331bb637542ea8012802b002c6ee800319f205fc6ca817d1aea061c0c1803d02de14cc0008015192600fc07081b90e021b24038841d211a19248284015800633e4027803d0002005423f84411e3e314c25740159bbe002c6ee83d71bca10840018cf902fe36540be8d75030e060c027816f007a000478f8c53002a0a7c75692311bcd005629980011bae039c0dc87010eb61fbc6f38481089612ba005c00319f205fc6ca817d1aea061c027816f007a00040058097002a051c64940159bbe14cc07081b90e021c0c36480151b663e1c2148de4802b3ef414e829500a2375c6ea851d016d002e0018cf902fe36540be8d75030e05bc01e85331bc603a40dc87010d92002c00a8c93138601d200acde30016377c235800319f205fc6ca803d0a6605bc0748de50aaa109400a8d39029a4502005c00319f2013c000800b012a324a005c00319f205fc6ca817d1aea061c01e853302de378c07481b90e021b2403a800b1bc5000e0b78043192601cc6ca80031bc6002c02d4003812635d40398d950086324c0018ddd00ae00f46f2808d01b205bc2998001012e377c21490c30d8e1b2c369870303720f0c0c58de71bb6120466682c51baa26e46eb4097887211fc04b409380e636540218c930006377402b8093007a14cc000815718ba061438086990d92430c20e855b1bca155c21484811bbe025e257852b0b6a2492039c043000637740b7803d02f235d4039814b1a7101ce0c780730a9a379c6f292ed0dd21bd47c684eb09e23a9c6f040738272378c64986c50016430a021c0031bba00f400080431b2a0734458404380e6378c01e80031bba010c0008de502de14cc04b8ddf084a11ac00a8d39029a22c200ac189253e133c00a86fc812f015c04ac43d024201fa039c0031bba0484754404381be036c6f18d95039a3aa2001c03d0006037c06c80db1bc6324c6ca8049039a31f2001cde507e201cc69c8043012a324c0a68002812b35d401e8533085e430c365870318ba052c6ca404382de010c6ef842107ae24a2021c1791b2a0234021816f007a14cc00080970da21b5c3a68703037202d40c6818b1bce376c24590b1199a235c6f0908b24c501ce021816f007a14cc03984cf1bbe02540bc8d95253e1bfc3698096812b35d4081818f008605bc04b86d10de6056c2758eaf09de3782039c04302de01cc36b809680e705bc01e85331d8a1c0c735929f1aea05e46ca40158eae1b9c2068015026d016e07490c30d8e1b4c81f40599f0a33e2029c2fd065e3b8201ec0531bc6379401e805b1bbe01cc69c805f012a324c072805907ba026c4b981270242055454789f3035e01ec274877d0ea21b9c3658e6b21863e1c37d817680f7133403d409b80b6377c02c83dd00a6378c6f2803d0a7601ee7c98de680b3025464980531bc6379401e805b1bbe377480a807b12161b3c3bb850100b102560298de31bca00f402d8ddf00e634e402f8ec71b2a151c5b1405f80be000421584311bba324c12d825f1cda0ae47638db31bae37a40908d9508de0adc31a8189024634bc67c4073807a37940298de3000201cc2188c93029a0ae2039cde500a6378c01e805b1bbe02546f3853b12e6048475f8072812b3f0480a8eca80e737846f38fe716f24494402405b9bca014c6f18425007a2d7c26584cf00ba379c69c8125022e04840a581ab1f3a36542a3889513e64b4480a84bb061612dc5c1852f170e121c2478de90c2e183c5c28f1716d500f66f280531bc6107401e8ddd202a02546ef844d0132016c0398cf88133133c02e814d1a7102562218c9312161b3c3bb807b0a0205d2039c03d202a377420e8de500a6378c0398ddf0886)))) (q (q (ReplayFast.packedGroup 6 0x41c91e86330d2a197c30e8eb91eda13f429a406f8d5616fc91e86950cbe0d3c4e5920d222e05541e480d125d240cc75884ff049e18740e3403d824a1aac2df8107247a18cc34a865f069e04e401e89cb222e0554974903309fe186a01ec139024a048c08381d5038616fc1a785c7198a052401e91650d56093c125834f0b7e171c34d8021142500f691e863309620ef41e082631e6212ac01e8e41196e353c1cd8d111f3201ba09ccec704be0f4c8b24137984e082c80341319ce63a0c2cc8dfa81770d3c05d81d713950496319810f0d561a5432f83150b8e3b4459641238b8e0d3c580810707e2017458a855f0b021e5c3b385d115ce048c58784e10f69048e1a7887b06fa24444ae41078d5637b202ec6ab0d2a197c263805d07e2041c2df834f0b8e2f1409190f714ad048e3cc873b22f6082c7708a3480bb1aac1018fd1033e0e3c17685c70ba217341c383f102461a54335865f0b7e0d3c763802100ba284c1038131026e04940bc8a75128504de6168c2b1846473c614413198022fe45fe84a517fd04968cf85890f1e3a4c7a1919a82471734091810f821e1aac0eb8f4d10aa07fc87a41238d561a5432f8ed1020e0c542e885c71659043e1a788e91f3a06ac05d41078b7e009c55040bb83ae1aac2ab40a38a161244800404980921a3a02bc4bf097a1654082402d80ae048405180570ade1ffc4c589810ac219c4345904d1d3e1f141f882070f22131c087812b118600b449740a380ae028c082812d0242081c4a0831d0e761f3c7a4868b0ce22ea2051c0570242261a03ec2771799016e090898280af016c02b807d0ce21a2c3e28791020e49ea03ec057032d016e02b819700ae139444f85c91405015e02b834300ae01f42b080a300b641fa051c5ab202a049c1f8865321e6413203ec057202a028c03e8b6509ca2fea051c057004e12ec05180191e921f143e187330f4a3a4c22b8123017604dc54f412382462d942728bf882470414103831d1541028e0918057004e12ec35888e7014604947a681d722d2142c1be864d223104961ff85c507bd028e336860906ae1ac47a681d709220e8c2ab4057824a19c483484bb202a015c1f883f907fa05cc0b58ee50cba028c098904d026e2a7c0938986826f05cc103910f1e9104c60b982071316049c551909b178d028e5e68205209a028c4438c3e824b41a425d901500ae0fc41fc83fd02e605ac01c8ee503fa19ac5cf8205209a028c4438bfc8247048c09284e709c60f140988b5e824b048c18481230d0e41a480a83f1026210442d68127153a44547448653024a04140f382070cd608f2098d01507e212ec83483f907fa45ac0b9816b233e3b94335904c824b150c5b24123842e487a08fcb1708122bfa08bcd3b0b32357a032c56d00ca0dd42f482a8822741b45514111a0e61d143d883b881931a1c2e883530b8e0322087d06d004e082c4a0410d804e0d9a085ce7109ae359a02cd15900b1041e02d906c8203025c85540fda40243bc3ed40fb8b9a2daa07bc20700e902ce7a48609240a1f2c2848e9714d20ad436080b30c6d03c602b929502621e342c581e2802f491c00b400b8cf6002a077c47f1d9d03b61fe826881cb01ac87d400381fa000a070c08f05f1036e1a58ae481b315cc2f0407b86c601ea06bc67307261afa05fcb65016f171c05b40b98bea2db205bcb6d020a02dc103910e816f16e42dd40b58b8a2daa059c0eb08da108a04dcf5704ae0aaa04ccb09185a0e4c5a5403b8fb61e9401d40978abe183c3ed87dd0fbe1e443c986c121f210cc20f8636812719f43078092812b1e4c1154093872648ea046c68b0f8a1f2c38f86c100ff0a1c42d91fe80fb1644082407b8d56408203ac2ed069227641c3834f22c240ac4bc8f7307420d2c1378c1f07960f245ca86b101de05ec0cd81dd0c4e0454604817309560c8c1198e4e802f005c1c24073a1f21e443d8878f1d26183c85592b116ae0efc1cc40718c1e46d202fce59020901761c3883c80b7081c0b94059804e2502028d1fd0c6d013e035808a80970e0487840498f8a1ccc18e8936808703742394041874a433a01fc027005500ee0b38609242e46a4132844f10ee0de201ad0ab10a208fa011c02714f9006e8258334802f15b4940821d045a492422d8038802b01ac55140138cde249c2ce400b8816159c2cd4009806e008c1174007887648f2001c54d1509000601e800b002a377c0008d39000640540a5855503563bda001c0151bbe11fc0018413002a377c00592568007005421f8dde80030004005801a800300546ef800b1bba3794000842b1bc6131c25e8f90800300546ef800b000600f40048d75000e00046498049004e04c4263865f0cce3a942aa848b00fa4a72000cd9500163774001803d0a6600040094007800600f400080171bce15346f180351926001c02c4035809205440138130802f00246ba8de5007a14cc26686f125d900260058009202a489a004c0351bce379426680151bbe002c6ee803d0a6636542aa803b1926005c00486ca807711045af40358016000c79284c6802f00fc9354015801637746f28003007a14cc21084c7021a005469c84cf1e261df43ab86e709421fa47358de708f6378200ac03d0016131c08690151bba0f5c6f28421000614cc000814b224a36546ba92311bce49740a68c930027) (q (ReplayFast.packedGroup 6 0x2a40568b590fe902b64648083013e021c0528fdd015216fc45e871d1d260efc40740a98106021c7ee87250f720d542df85c7117a47fc30788790152243a052c0a5026e02a604180870e45029605285cd10e902962e683551011027e29980271192027c01388c91086009c2df85cd10be22f40498858813f2a741aa8940813b0e048974011919e0274008400d801a2072008c0110bf623241c0912f116500460068011013e04a445f8089010e17743d187df24022324459886906aa1ff204fc09d11664684462409d801a04a2008c12710fd003646481270022027400691d101020242006c121015a027c4d280a502c6057c0448083134a489c679816f015200340a1852719d234947a88d22815b029404f838d015e02c405d8185229e02b205dc08104e64bd426e8dea816302044f28f5704e637ac0af8fa8815f02140418087244e0724675827313c9029604f838d01020214041808702ce0c344d2818519d609bc1368165014a072431440a5837e047422a8ec0813f453c04e80a5118a027c040830d02ca0fb405d84c1232a21fc4678089010e22fc434867907264332052c0a51165027677f88b28037027404f830d02be058c13989d90036035406c8200815b02940448087110223e447e89030bba1e8c3ef920110e2059c340830b08c502962828167115500460428089010e04e41c6912f00220a6c052817d1af1029647d80a509ea4712052c6a911f602940bd8156814b1aa42ab401191f600446f5816719fe1aa40a34011814a269404480830d52453c69180111a4a155c2a990890382355469380ef1a2e132c1b78d150d3e2382008c083011202944d2838d225e0a44682827d0a6605bc1b78d150022345c24588b519e607441368d008023269404180891a4614cc0b7816302aa02a405880ad015e0224041854d18e2348467484250021055645a8cf2814b0e340aa80a50309055e2a986bd22a2130427f40a583a20704354826d0149055647d86a902ce051e23091908273049c01385d110960e0c8978083010e20bc09c85c50bf216dc45e887f118a22fc7ee8ff723c504e645c80850112020c043857d1c2a1c749088783115222ac27988ce826f17342e389088253142440e412780422322092c1231cd2204c155412384e617ec38585591e1217c208fc663097612f422e410f8116043c2b78205020e4692087c56f040a022c08385db021e487c102410f811608142b78107021e14145cd410f840a022c2b78107042614143e18e93235e2eda083c38317ea0312070c30502510316095897702ce038460e8378801f009c2a08c13020e04b4007888707e2195a007c0c501160d2c0838c13025a2a747a487c31d261f2c360866d23be2a842de8243154a0004289901507e217041bf8a8923ca0ba431e832b0a2a144416c82df001d0316062810798260d62062c0271826009413e91d123be024625d8977034e04ac60e408f803a3fa2018c08f01220314063803081ab00dc2fd857b04e202aa05dc039183a3e22055c5ef259a17ca051ce071c560ecc6cf407b898e432430c406f9e4a187a02ec1f322cd00861b08020805315cc2d48eaf0bd900862e680270ba200844a0802900ba1aac34a866b0cc201bc307807b109e2d7c1be80a3071e3a542d983cd201a0f2c13282c3153a2a2c0ea82d501aa18ec3d887af0f4a3a4c28291e30d422aac551850b04cd028e08085c7155d01ee03780211282028c2e38b6500521aac010805d0c1e1a54335865f06fa01ec1c786a30fb61e440fb407b8b6601ec49040a38052017401089411832043c54e406f80422aa201ece7921223a02014c027005200844a040298042049c090810f13ce142454e4021820e173401080290b8e2f22010c3f100520d3c01e85cd00421f8c51c40218d5600a401e834f0b9a2bfc58f805d0abe15f41f886950cd619742df85d100422dac103811f0b0a1e3c3c389e9188a2c6c3028fda80430bb43558203070e17442df834f00423b1c509403d85fa01742af83f121da0c62014c05d020e0fc40378029054243e2014c029020e18cc18a80a30a1617442e38b65007a02ac1938be31da2141c50840ab8d5616fc2e8923d0b8e1a5432f84fd0492187445892bd1fbd00f635581070052028c2e885c70c66142c01e86950cbe144428b89ab1346400412484fc8147028c2e38b9e8147017401e8b570fba1e4c3bd806f0c1e041c31986ab0d2a19ac2df85d10b8e48f45b285a1081208c4219865509be29cc7228f991c8501be2e8803d020e0fc402e806f0156100405192b0815700a41a785c712a501be2e3803d020e0fc402e85bf069e01bc2af90f908024ac43c78787086614dc975406f817e2bf460c8b068053017401e860f0d561a54335810707e217442e3802904be01bc1c786a30fb61e4487c80ab0c66043c8cf406f9d8e0f22014c5c70ba200f40838029017616fc91e805d0c1e0b541f88633095618e43d8861d0f2243e45b240298d56041c2e385d10176017401e860f07e21a54335806f071e1a8c3ed87910efe43e40148b6480df1aac426403d8ba2049401e89b50b7e041c91e803d12de01744cf840909c2390201ec125007a0484491403d80de097c092812305fa017401e8ec707a644e453585c7026d00f601e84e102422852037c125020e18cc03781d50396248c09286ab0b7e) (ReplayFast.packedGroup 6 0x2d845af803b231102ce0598b59001902ce34d800d142e2dac2fd807f15b22dbc5b480fd164101fe010800c801f02ec54e400d96da01fc013800f001a2d942b780570f8a1e4405a8113152e2a8c84e804500ae1f143c887c31d261f2c36087a516be02cc06c8b6a816b2db403f800d16ca15bc02b87c31d261f2c36087c50f4a1e44007909b041a2dbc5af80d916d62da4059d09d0c1247d413b82ac801b2db403f800f016e17145b58027108a2a8c05989db001a2a5a059c027154617145b580b30d620e240e983328167009c2fa8a21154617145b58a7f05ba481454b400f801e2d9405c807f157d003e5b6807f0ade015c3e18e930f8a1e94399802716d23f3454491bb001e2dac2de8b67110a0e0c17d902f238e469a007cb6d00ae1f143c8909d07e23f343e3800f14860e345af84c70ce2199c25d91a7010318240b1407f96da01fc04081eb00d601fc04080b312de2db40f5830b01ca09cc7fa83811d9a4a3c80a811b0f1902ce03f808116da2d9401380b3016903965b681eb06a203942e9417184f20dca05aca4322b22a22059cb6d03d60094177408180fe2db42fb808100fe2db405980b516da009c5b281711242426c1038fef148d05c68d08a42816b2db403f80b316ca013c521802505e102ce5b280d9001d01fe5b6802702e205dc05a80570f961b043e2871f01660414103807f02e905de2be80bf16da009c2fa8a2082eb01ac53f417196da009c56c81710f8a1ccc082820722662a220b8d05716d9058e3d387dd144d057e137821d111102060408b64805f0c44985401d805e0074923822e822f045c6b5415989061d0207bc2fd0e7d03ae075846d01ed04a633a860f0abe1e543d090270aee1672009c60f0abe0ca402b8013225201c48c18e970f9615dc3d086c10e1e10cc8d9846b01d604a20abc2fb0635023633682dd011a48145514057804e015c7a4868b0ce219bc2e08c0080af3d2434586711566055c531805717f61a3c2d5812103e9015e345866f1e9219c460088e30d1e00b40ac8057098d055e0ab8f490d1619c4602868f005a45645fd80b3816604120adc18b08de03a41cf83d101ed055e345866f0ce23d242de8c008167081c05987210f6601fc035835f047902ce76d87c72131003600680b282ab00342bf4147801a1ad20a2c00d0b3d050e006872a827f003493e4139801a3f3a09bc00d219504a6006905a824f003435c411d801a1da2080c00d0dbd03de00686e281df00343e440e58d0603940778b6501ee03bc05f40f7804e2dac54b8a7f144219b416e92051546172c04640ef804e1a0c072859716d6090c8af8001071e03bc54b8a7f04f62882077c00d16d6456484d8a4d147a19b474b8ccf0c263d2a06cc0d90bee040409f40d98b7a16ec3e18e930f8a1e9401380d9152e2a8c548918d22c6142c2278fe716be145c54640d981b20404356820b02e64afc52140d9a1361ab40138a971e921f1406c85f701ee16f40774101804e081c2de810101b21f142dd41018b7a081c35680270bee03bc84d80f7804e3f8c51040efa2b23c9a06cc791022641b483991a1149502ee8f28aa4816310dc1fd40af92aa4a0a054c50f0a2e2bea052c67b0985027e0d7849111ed02267208087800e27aa042c281050a36da041c027028901ce14b856280830fe43d5401587120e940af8041030a0a3c3df401180e6003600680110f8a0052040c2051ff6043a008c011001a00567a4868b0ce22382008c02710961c7c041808700220054103828b105d0056008800d0e3e020c0438105117238544174011802a1f3c3a587330022020410384b505f60c62040c0110e66020445c909b001902061c28207062e0bec00b8f7a802322fc006808100223f52040c081120a02142e28912810b00340408905020a005448c8f490f8a1c7c04180871fba088c41b4081801a0204008c7a70f8e0042040c081117a021404f85b9121d021604088bd118a16d445c40818112021c2b285de8073059c8634015801a005401c916f117900e6006887f0072022c00a85b9001a3d244874039802a21fc006868b0cde25e445e401590fe1f143d280390102021401387a50112021c406801506fa23fc48285df0aca16f445e40158f4a1c7c0068083010e022c7ea80a91c2a0052042c00d1212013c91f4081804e1f143d28733010217f40068859014a21d2040c06b1ee621644898081040e02240439145062d00e643f8039001a022c04288b880cb019431340a58b9644ca032c27300c9021600685f5105e1f1438f808701060a2c103800d0116041445c4081820a003201cc00d0f8a1e9443f80a51faa00e48ac8027002900e643f87c50f2202943d28fd5015200e4006806b154603dc84d4039810202140448083252e0d1c181881b0436081c8138583117a157434186690072360c686817d092d00e634181e307d600e2054c00d009e20da052c0a5015201ac45f40ad844601d2054c00d010e41242dc88bc814b01ac482890f013f0034044808720fa3d22008c02d0d1d0036093887f013e004400680a50a1220ca052c09f0022029441c85cd1191029604f80110fe2027c00888c906aa209c2e885bf107e171c41588bd0726040441a409f801a23240418087013e02947ee87250f7214242df88bd0282240a052c00d013e232428485cd11f9027e464809f014a))) (q (q (ReplayFast.packedGroup 6 0x6e02c801b070200dc102817300ae081c3e2879120da00e4628803f16822cc459d80b7166900fe02c801b006e08140b9820700ae1f143c8906d101a00e659e804f17ad00de00d8059006e2cf4045815d245202fc5df403780b2006c2ff8ffb0662043c185802b2349006e00d805917be17fc1c08fff1786043c185850500b6466c015c4bb034d006e1d88f490f863a4c3e287a50f2201641c0801b003200b4871830b005631445d28bd720da012c1038bd102e61a0c0628110805701641d8801b003200ac5df80370a0a14241c7805b00722822015c3b100323d243e18e930f8a1e9402c802b007e333c04e850b00963f9c2de850c807f01641d8801900563d243e18e930f8a1e943c8838f218e00fc836804b040e05cc2de8167128500fe5de850500b614248338a0680570164015838f218e14b401f402b9e921f143c88ccf0a1600ac04e906d040e04b40b9409d974623545de401b80b217ec139801b061612747fa838f1d2e18149778fdb0be2198c5414037974a23545df401b80b217ec1c0866d076215f404e810f040a31440128127006e006a062c059071a015c3e7874b0f8a1e940b3806906f20e3c1d5826504de333c2a7850b089e20c43af914b22622cea040c66d010102d627e805a81370e0c06240598136016449740ab871e02d204dc12102e604841028207004e015c3e287910136456411d409b840e009c090820500ae1f143c8830b2306160c84d8a250aba274c34185071712016a01bc0551d0a00dc2bd80aa8067435c51b906b03a61ac4176907b0136155c09581ad0ff207fc74284a71ec6246c019803705a205f41f4409b81960d841d881d30d620bd404d898f0d6208da093c16704e60c343df81cf05ce2982092c5c309764a1c8cf411b8c1222845cf41118266016a086c4bb17124054883816b0ae903f668c8e19050a371a07dc445080503ae620844d0019038e2e4809e81b328cc0878326805300a475790531ea902ae0fc80aa813f036404f809d0b2203ac071809f040e009c04e84c7202a198c25e858f01f600b402440fba48e02ac0fc83ac81d7027c114809c81cb491c08c88d881c7048406cc02712820274305809f040e0c7439d87cf1e92257204fc105013b009c11382050242089c04e809f12823d243e29073125d027e113809d0cda036404d8205021e00642fd8c5300621ca40718a79013e426a071d0df128102762d580d9044e1a3c3e292c501c6081400c84ed071a027417d8ef31551038e11392110409026e11382052422089c00680d901360814090812d01c5026e113820502421a1c06c810d0232003400c80d50246049475f8325008e026a071cacd03521a243e2873315962a048b38a3e81b748e447286be81b30364045898681b3048406c808b02e6081c91c8aee81b3022c0718a9e817f141402d40bb82e221aa05ccfeb0955025e04b8b56813b09cc2fd9307041e2554169853880b7016c04e40b78bb2235205ac2430d060c2c24940b387060c2c816409f840e006e4ec83c70035020e1d0881f0105005635881d3002a155c7b187f8813b02d45768983013e0d54575809f0d5202cc04e8efb176d00ee1c987310e663a4c3a2803b1f0102d601380b5040a015c3e28173040e3e7c49b40b5804e24dc4ff925902e6081c05a910f00ad02d6305917c813b147c9678bab0d6202740108aed02e60e848b0837d224a036a059c0271535027e9678baa813b008457681ed013a009c3058936813b08145d64093812608145774095840a2f32049c02706520814430407f840a467a00dc01904e617ec1c083770556006c0b940518856003201dcab9076d003601d85bf001900ee5b38b6f013e0144049803b001a009c5108a770d02173403f835316d62d9489c8a7f013a0e3c6f982310129027e02880930076003419480271442459404f8fe3036e29fc5b586a90efe1f842a28a9c80a3014417e8093007600340599165013e28f45b580b5077d02ce02882fd012600ec0069165013e0e048978b6b16be02cc05ad11b0fb502ce1df920316490146049803b001a459404f8b6b00a22c8204fc00d0d4e46c452140518c1e02fc04a8061013a0e5c1ca8051200e409c17f878f0f2208d474987b11e062d5c31b80eb0c7101460288395072e01842af860f0cea08341048cdd0e1a1c54387876102020b8431c87b10f661ebc3c887931d2643e42198b5707ae3e8409384d106021e7a028c55f0c1e19d404f92b90b3611b4028409f88d611dc872409d8abe183c82c87e10e921dfc3ee87df01ce04a42a287930e2a10cc3bb91e8812b157c30780930cea00ec00683e70b3a0e543d087930fbe1ecc5ab86370c7214dc23682e109321dbc09f8891013a20a2049c0b516d6183c04a809f007600348b28095016a2dac0498ac90616003434080bf06a6082c183409f8bca02fa04ac03b001a45940138a7f0cea024c05a8b6b0c1e0b7486a838f14ee0c2c04f800d0d022dac307867523fe0d4c3d980950679024e049807f16ca009c0068b75016502d62e6800c8127003404980fa8167008453f403b804e2a2401d809f96ca01fe2e3800c8077003407d803b0166293403f8b2f001a04448398b870e8a1ec43f5809f1d1902ce03f8b21001a03ec01d8a430bca183c00685bf16cd00ee2fd8b6916de02cc5b1869b001a285c5b58fcd0a0a) (ReplayFast.packedGroup 6 0xfc00b802d0aca002c18f85f90aba136c22d85690afa222c2c880351d6209747224035806a240468f8e1f0422373201ac057006a33f413f8d02806b02141414009806a173c01b80350d5a011400480130082185c00585f721a20114004855f002e00b4015820b22f6160a020c00d008a005c0168029014a009c0154035808a00240098039006e006402784bb00d20e3c83484c7220e0fc41fc8c1d21f21004958878f0a1612443cd8fe70aa6113c34c90970176002a00bc0372342006401c84bb0026011401a838f002e013c26391070081013e0048045001a475404b4017806e011401c80132342006401a838f0c1e12ec834838101da009c30090d7002e0194006801d009e00fc15e8393252a3914017848905a20944185865d068900d625d906900d200240768017001a002c01a802880d33ce4251405f9a7e135c69e40599c1e35ec2788e1280af36dc67a82811b71013e1c086010162441c0af404b9bde016a004c00917950126004898e808b00245e9403f8012093201cc00915d900de0048bc0805f002457b402d80122972015c009154d00a60048ba6803b002459f401980122f7200ac0091415004e0048be080172f64004c01302e60064013800b0b7a00542e28009082e096c12c800d0c3a03ec19240198b9e002e005801302e6081c07180570f8a1ccc18e801302e6081c00580150039002e0058013004e05cc103801900ae1f14399831d153d00660098092802b00542fd8029002605cc1108215004e173c018920723e20c4c0848ff4802b0e040148015002605cc1108215040e009c00c802d2222230c26391f102d60122014c09f0052004c0b98221042a0e0488888c3061640d41218f1104b20c3a014c02b005246c2015c01302e6088c1dd4029802605cc111800b07761ab48cf401f89fe016a00dc4bb00b5004e00d8015004a007c00984bf097a00a402f80588027006c00a8025003e002c01484c70b86004c04f801b002a00940278027020a0114072402980360054012801f0026027c0278383001a009c88f802b020a01142fc80e504b2096c01483248057027c02b87c31d26002c015856b1dea02ac01f401f8026027c185838309760244034906702ce058418f83ab122e3afc017811921660fba00dc013013e006c25d801f0616069c8d08b1c8057002c5e6401f803e006c009809f0d0e0c2c01586830ba5007e00d816520d2009c2fa81050432236480a401b80361714009800d0016006c5e3809f00ae1f2c3d08b9f179a27a4144401b803e006a019c30b0cd1007e08282070bea004c04f80570f8a1ccc18e801d802a009c5528a8114460234554401b80b6002c00d8bc7179a004c04f80570f863a4c33691b90166406a009c01d002600b42e4800b0b9e1a3c3e18e9300b6006c5e3807d173d00768e38013803e00742e7812b071a17ec08f84c700620fe408c8e850e5a004a00fc5c90016170c00a801d071a2fd409384bb250e006200ec5c90016007c00e85c3002a041a00fc0150016172459b85c9003a0e0c88f800b14aa2f2416e801f15de035c5e6401f85ba002c45b804b00e217045e2401d802a002c2e48019166e295445b8bc70b9e006c16e92050095005600a801d013e0d2c056806b074240ac1648105051a2b8200ec5c9002b00547b985cf013d00561be801505da0074019801f22220e8440f8168803f002c5e68015003a002c019812121ce0bb41be8687003e494409380d911060d743eb401f802a0074019800b0242439c962868d0f863a4c3e586c1076200e45e4827d0016051401b88f0803b00541be8027003a28dc3938ec902e60a5c110902b013e00e4962802d23f21a241fc87c30daa3a4c1c7801f2036006a00fc015003a05cc76482972056025200ec07f0016049200ac00b002a467c013801502e6007c004837d0d62429402a860300e608bc00e86d5005e14641d2806f1fbe05b200ac07520ba41ac301809b002901d68e880591f56024202cc00b0b85013e17882ee80970ca402b87cb0f9e1b043a591ff1d1a1fac8e582c102b5011613c90ac807f002c5e29129179100e60058bc6806f002c08d401b80162f22009c0d504e20c7c0b08fa90549002e02c857d0016022c02b87c50f221ccc009812d003600dc01c820720da358408988c10d06055c01f403985da0d2404140378036002c04580570f8a1e4402c84bd097e01d4103872d20da230200dc04f0015004e0b982072136009c0b982070016022c02b87c50f2201640898a37232d002e01b801900ae1f143c88013213a0fc480a8059003600dc1c080190616015c3e3801301021f143c8906d040e427401c8173025a1f2c3d087c300b601142b0801b1752232c554910117aa12e4104865b047e181c180800b028d00e60b9801921c60c2c3418039007f3b7c3344039848a05cc8718618805718345c44013806e006402b87c50f220164016801302e6281c1038d610b0615c4341855d24ce04bc10d8a1e802700dc5ed803700320c2c00d802d00ae2e8c01588c10f86004c0628bcf0ec6016a015c03700320c2c5de913d0a0a00ac02d403780b2006c01c8b3107022ea43368037040a038457482cf01b62a6201cc0590bf618cc3388031006e08140918127023e131c88380d50232352201bc63300b217ec1c0803104e60c2c8a68ff505de05cc08a82070739)) (q (ReplayFast.packedGroup 6 0x97c04f808d01f61a5c19484910016001c09b80e900d611ac01c8e0b1b820b9415985770c4e1c3c95d80310b620404688818d1cd2087c728406b81d201841948e071b7a0acc2bb870f2576342c7348e3d08d204040c4814d1a9500ce0198055000e01ac7204009824a029404880270012031c06180d8806700cc028802b195d00ce71b8033196d005601c8e33091a122c71c8e290a762f0a005c06f0016049400a4055807200dc65b400b80de050400a80ad0016402a00ac1070242047a005c06f02460344052809f015a198408a8cc50242002c00a8f3f0089002e037812301a2034c04f8091011a0dec082800b1d16015408c8262822b030408d8115104105060528ec6807b00f42788d8c80ab0a4c02a406f814a02343a0806f014a0244016815101b3036465b8033006e38dc7af8e4081b301440158039195e3d7c658406f82820294046806f01b20d6c01640d9870603b40898125015a4bdc00c866100260412037c141014a0244013806f01b10506052808d0e81015602a85628217042c73f413f809200d42788e6e80eb04fc03a802b007232f209fccc11cba00d47324075998600dc72f401581da01d400a41379b4600e46cf413381da4222097c125095504a60239116816302c45e14085810a04a466b803919c904a601580371cf101fe0168259013e0234075802d008e01fc077c4c501da0244089810d25ee17a42478019022a005a03fc0eb07e21814016804700fe0244099812f133501fe016804719be37ec73e8d691ba239cc238825d0122388c09482b301de01fa099c133003a26b444789aa82672e844478996825f00744d8412d9ba200d46e3412b9c4600d470c407f990201fc6d8405399be319c69440218042014a064c021057d02be01080ae80130324004409980420262094c021067d049e01083a8801700840054125848e0022091c02112a9047e01081e0823700847be411980423ad208ac021100d044e9608008822340a4004410fa08e0022086c8f700110096010802482130084562410780420722082c021203103ee850800881eb1a4c00440ed8d520022073c69100110396340800881c700845a540e180422cc206dc021075d036601081de81af00844b140d5804225a2067c02112d903360108a86819700844b240c580422d4a05fc02115a502ee0108ad6816f1a5400440b580422d32059c02116b9025e0108b5480b72fec2878bec809b0084190404786ca0022020c021003a2a745a68b4917862b3c5a592b90cf2183c17e855f09923daa016c0090ba200242df80870012392c0238e3f006a00b465a8e3504be382402085c704a6096c73480011b7e391c02d80970aee013471682d30596393c70085d70b321ea204bc0091c7e392c01a8cb5008e171c129825b1b7e00b471a8e691c8e016c067800103d2331412f8e09065205446d0814901ce00046a6894b03120b4c0aa8e4e80b700847258035196a011c02d83290166053c04b894a8167008402d832908e2392c01a8cb504be382400082b3008e3684073814d1a9a252c26782f3075e06946c2405b9c9600d465a825f1c12000402385770e223b140a88da124aa05346a6404d8566013407381511b410136781870f08e215e40a1818b1a9a053c6d040418012392c01a8cb50b9a097c48a8d0f1c12018c023825b1b7e016c1298001056607a44b392bb0a961c240208e4f0c4e175402682cd05a6380471681ef07221c5a026c02106520004159862f202225547268e2d129606640a786e107663682023c0091c9602440598e3f006a00b465a8e35008e013412f8d0f0b9a094c12d85e91c1200046df82251c9d02ce0488086816300bc5ef404581a203040698481008901be010800904821aa496088f725ee076c0378f7d01ea0064075801b002e171c70240ada21a0022055c3530011007e285850f003d02962e88008813f171c004409d99ae33442788c7880bb2a74586805d18490116747804480e301c463d409b8026005a010c0210011025e0cf83ae812b000406690db099a4c02049c0a3005a2682048c5bf001102362e680088117007472040859cea3a0401a8ce080cb002435488f71dfa0192041c1ad003102063b3873880ff00d46d6407d9742145c838401f8026007a03ac19b1e7d01ce0d0852880e3336c2788ce080d700ac658406980d231540158d1880d300e401a8c58809301246c5802b18f1012601c8068801301240044069806a31ea032c0650aad005600a855280cb07fc00c40498242012202dcd0f1c120a146df405787260672029cac512aa12ca027c26f0c05011600d80b4801b10d40064041880e003201fc41f001900e6212800c806f109c006403588520032019c42d001900be24a800c805b1084006402b88620032014c40900190076270800c803313ac29840178a06016a00ac52300b5004e0b3805a80170e040ec4009801200e483484bb00161a0c18580330ae60432005c015004e00dc00980090b2e01240178029001626a4175400b805619dc00e839300a61cd477081b303621cc43998e930e7a1d147c08c03076a146c26981f1026d002601c84bb0026005c02280370012171400c860f1df2003401f802d001610cc3d087930fbe1ecc855863902820e3c16a801d10920122005c039202a00dc01c80090b8a006402280130c1e12ec77c82bd001a) (ReplayFast.packedGroup 6 0x14a009c000801d004a023a000c091010e02340008027003a000c002800901e212ac075400580060244043809f0002002c05c80eb1c0a131400280a701350016001800b0172012c0008091010e0032001c005000e023404f800b0006131c00790b900f6186413a804e801f000c0008091010e03ac00e808d001e046c3a0400f898e003c00d40038122021c008808d0016000c4de810c8023009c00e8009001602f406081330032006c2638003021a03c407990b90026450a006c00d0109003e0468064801b008490e400184c20002005c0f5000100260738000800b09640004003800600140c0800101ea163434e40058002009c0a980e701e1000e0008ec7004e13140a58153012233140508e05165a05bc0c08179002e001424880030192154407681c1001209643228fbf0e8205642338007000202ac06d800f001a00446278ca1013a14cc634800b1922017c64f804318e5002e650809d1a0e31a40058c6300460164656832d0471002e06e86db023a1d843688f7f191e002c8304011994e321c65f8c9918ae1354635400f801e004400a84f11ace38846fc8d231cc6042c06e813a802b35dc6c88d7f1ae6089467840119ba635b47128e671a5613546fe400f807a39c2006c0350022003c6f88d171aba396c0068dc4802300d40148ced1ae20a14633400f89e2358c6e58df71a3a3984006c103065a04d2004c6470c9a03ec026812305220dda002c001000e0974002400784a20002002c08d00023b1c07a84c502a6009c5968e05014209640bc801702de1e340a58c6901f600b4003811325ee005400c807508ce00240078005006e00ac70d8e7b1b920ad49828f2a800b037c03a8c691942003400880490072064400287d319a100466378cab19ce065409c400f80d21362006c00d007232141428ca4801b32ac1428c8a8013002407e800d1952326c6448ce3044a3162006c0fd025604b401a82851a510026048816f00122e84006805318ce01a2006ccdf05ee334a004c131022e01a4024826b0dee1b5c6338ca91efe3222003c017000e0244006808500e201f409f8130800f000404880e7004e03d407d83e30cd2005c1f8800f000e09f4151836b00ea00340588009010a007c0549199002200ca003d1d1000e2b543f1836b024e01d2016c0011c0a3b1c0a9807f01de0d6a014cc75006a35f2011c593074e0d040f240218a1e286a00ec0470001003608380728017321426584cf191a0084630400794a600bc52d4001814a001c016808d025e0004003802d01220234070800b25d23e3c00680e3012e0074033400d800e00b4046800b25d2000407080912122003404f8027005200ec307802301f212cc24180311cf500ee0058007005a000407080912122022c5e1400b800e00b40468efd022200fc0118253000e00b407c80010016024404680bf007612bc0918481145100fe0118253000e00b407c800101c20244848808d095e120c24080948077142c01d40238002038400680070016027c04891170196035c06780290abe183c1a68636800302340008109000e00b409184ae8003001c016802301f2023446f8000804306ac0874001800e00b401180f901224244005802101462684049800d013e0234013803b096600fc129802d090642440008044807f133c00e84cb00522f0c54e92eb013203da000cba10002166486d888f00b5008e003802d0016023401189cb02524ba407681c48047008400688e9004500ee07685568047002c4d08007005a024484880a3006a024c04f81a30046133c6a08c5e80472e8495889968043001c016800b011a03fc25584af01da07fa006c007005a023400692e9004200fc04880871f3a008c58b8aff00822c32011c007005a02349748f8f00760244011839317863014020c01d0052390201dc00b011a38bc6ce819d1c6214f45f940239742015c621400d807e0244046802701da00346218ac11df62c5a006c0ed016e197c003802d0122424401f800b013e0234263855703fe0fc40068b1300462bfc3f180291472256409089cb1a6201e412d825f05461844051400d81da00fc0468027001a00a45588efb180900360468027154a03b405b865f098e0fc40058557007e001c0468ee10e6e00ec3b289cf001a01b44e5403f800e002c048808d004e031405d80cd007e03b405b80e10cbe00a406a8557098e272c1f8806d1dc20204006403f811a02cc04880c5000e00b497480b5010e03847c7802913dd00ce05a8393161900260048099005e310c1c98b16800f029400340158246020a004c0c5005e038a003c0070922002c04f8091011a009c00483f1021a48f409b8015007200ac2a38cb104be094c703800100c200c405180af1c8606340198123054e3912019c63500ba04e2018c04101c100560058091001248f409b80e9000e124404f808d1c82018c235805504be096c1298e0b1b820b9400081e9198a005415392b51c5e2684701818b14f50056068848f024605247288e2f1a9e135c3764009800e12440058091001238dc6d1803f1c821064818848d024639442aa8b430a7e2f0a004c0070922002c0488051007238cc20c90310246155400a40078122039405280070012014401c8e3306164a62004c0070122029471b803f0111001e04880a50066094c000806101ca002409e807704b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26804 : (runProg 6 (evenMask 217) (s26804,get4 s26804 0) p26804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h38 h46 h64 h74 h84 h93 h102 h106 h107 h108 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s26804 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4014 u12 12) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R (R Z5005 u38 38) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1758 106),(R (R Z5810 u107 107) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2816 126),(R Z7647 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z194,Z4443,Z194,Z194⟩,⟨Z1079,(R (R Z5341 u38 38) u102 102),Z1079,Z1079⟩,⟨(R u71 Z2012 71),Z6788,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3048 121),(R Z7843 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4670 u127 127),Z387,Z387⟩,⟨(R u57 Z1245 57),(R (R Z5480 u107 107) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6982 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3471⟩,⟨⟨(R u74 Z690 74),(R (R (R (R Z4850 u12 12) u38 38) u102 102) u107 107),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5686 u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z7355 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4090,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z902 84),Z5196,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R Z5837 u127 127),Z1820,Z1820⟩,⟨Z2855,(R Z7719 u108 108),Z2855,Z2855⟩⟩,⟨⟨(R Z295 u102 102),Z4503,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1121,(R (R Z5368 u38 38) u102 102),Z1121,Z1121⟩,⟨Z2061,Z6830,Z2061,Z2061⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R (R (R Z4740 u12 12) u38 38) u102 102),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u74 Z1322 74),(R (R Z5587 u38 38) u102 102),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2425,Z7022,Z2425,Z2425⟩,Z3530⟩,⟨⟨(R u71 Z740 71),(R Z4876 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1580 93),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2638 u52 52),(R Z7448 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4254,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z948 84),Z5243,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1851,Z5866,Z1851,Z1851⟩,⟨(R u116 Z2910 116),(R (R Z7750 u28 28) u108 108),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4540 u38 38) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5409,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),Z6851,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3335⟩,⟨⟨Z540,(R (R (R Z4788 u12 12) u38 38) u102 102),Z540,Z540⟩,⟨Z1391,(R (R (R Z5607 u38 38) u102 102) u127 127),Z1391,Z1391⟩,⟨(R u46 Z2465 46),(R Z7238 u28 28),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3611⟩,⟨⟨Z788,(R Z4894 u12 12),Z788,Z788⟩,⟨Z1640,(R (R Z5736 u38 38) u102 102),Z1640,Z1640⟩,⟨(R u116 (R u84 Z2702 84) 116),(R (R Z7527 u28 28) u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4321,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5281 u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1921 u102 102),Z6750,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2957 121),Z7779,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4619 u107 107) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1202,Z5449,Z1202,Z1202⟩,⟨Z2247,Z6875,Z2247,Z2247⟩,Z3386⟩,⟨⟨Z629,(R (R Z4829 u12 12) u107 107),Z629,Z629⟩,⟨(R u84 Z1438 84),(R (R Z5655 u38 38) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u57 Z2512 57),(R Z7274 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3651⟩,⟨⟨Z808,Z4945,Z808,Z808⟩,⟨(R u65 Z1694 65),(R (R (R Z5752 u38 38) u102 102) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2746,(R Z7591 u28 28),Z2746,Z2746⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4039 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z873,(R (R Z5009 u38 38) u102 102),Z873,Z873⟩,⟨Z1773,Z5817,Z1773,Z1773⟩,⟨Z2827,(R Z7692 u28 28),Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4469 u38 38) u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5352 u38 38) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z6801,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4683,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1271 121),Z5489,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z6988 u108 108),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3491⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4854 u12 12) u38 38) u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),Z5693,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7367,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4205,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z906 84),(R Z5207 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1827,Z5843,Z1827,Z1827⟩,⟨(R Z2873 u127 127),(R Z7733 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4519 u38 38) u102 102) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1126,(R (R (R Z5372 u38 38) u102 102) u127 127),Z1126,Z1126⟩,⟨Z2076,Z6834,Z2076,Z2076⟩,(R u126 Z3302 126)⟩,⟨⟨(R u74 Z483 74),(R (R Z4750 u12 12) u127 127),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨(R Z2449 u107 107),(R Z7027 u108 108),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3546⟩,⟨⟨(R u71 Z748 71),(R (R Z4882 u12 12) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,(R (R (R (R Z5724 u38 38) u102 102) u107 107) u127 127),Z1585,Z1585⟩,⟨(R u116 Z2645 116),Z7463,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4270 u38 38) u102 102),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z997 84),Z5252,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u116 Z1860 116),(R Z5870 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2921 116),(R (R Z7755 u28 28) u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4547 u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),Z5431,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2190,Z6856,Z2190,Z2190⟩,Z3353⟩,⟨⟨(R Z545 u107 107),(R Z4796 u12 12),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1422 84),Z5632,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2479 u64 64),(R Z7248 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3617⟩,⟨⟨Z795,(R Z4898 u12 12),Z795,Z795⟩,⟨Z1653,(R (R Z5740 u38 38) u102 102),Z1653,Z1653⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7548 u108 108),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4327 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,Z5290,Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6757,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7798,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4634,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1210,(R (R (R Z5455 u38 38) u102 102) u107 107),Z1210,Z1210⟩,⟨(R (R Z2264 u12 12) u42 42),Z6911,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,Z3424⟩,⟨⟨(R u93 Z641 93),(R Z4835 u12 12),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1476 93),(R (R Z5659 u38 38) u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u57 Z2522 57),(R Z7283 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3661⟩,⟨⟨(R u1 Z814 1),(R (R Z4955 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5794 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2758,(R Z7596 u28 28),Z2758,Z2758⟩,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4057,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R Z5023 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1791,(R Z5822 u127 127),Z1791,Z1791⟩,⟨Z2832,(R Z7701 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4485,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1106,Z5358,Z1106,Z1106⟩,⟨Z2030,Z6807,Z2030,Z2030⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z427 65),Z4702,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5495,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2407,(R (R Z6997 u28 28) u108 108),Z2407,Z2407⟩,Z3503⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z4858 u12 12) u38 38) u102 102) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1559,Z5699,Z1559,Z1559⟩,⟨(R u116 Z2602 116),(R Z7394 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4226,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z917,Z5214,Z917,Z917⟩,⟨Z1836,(R Z5851 u127 127),Z1836,Z1836⟩,⟨(R Z2877 u127 127),(R Z7738 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4526 u38 38) u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z5387 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2080 u102 102),(R Z6841 u28 28),(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u74 Z487 74),(R (R Z4775 u12 12) u107 107),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R Z1364 u28 28),(R (R (R Z5599 u38 38) u102 102) u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7185,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3563⟩,⟨⟨Z761,(R Z4886 u12 12),Z761,Z761⟩,⟨Z1606,(R (R Z5728 u38 38) u102 102),Z1606,Z1606⟩,⟨Z2656,(R Z7479 u108 108),Z2656,Z2656⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4282,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5260 u38 38) u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R Z1893 u38 38),Z6716,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2939 57),(R (R Z7763 u28 28) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4552 u38 38) u102 102) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5437,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z6863,Z2200,Z2200⟩,Z3372⟩,⟨⟨(R u74 Z583 74),(R (R Z4804 u12 12) u107 107),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u84 Z1428 84),Z5643,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2500,(R Z7254 u28 28),Z2500,Z2500⟩,Z3633⟩,⟨⟨Z799,(R (R Z4903 u12 12) u127 127),Z799,Z799⟩,⟨Z1657,(R (R Z5744 u38 38) u102 102),Z1657,Z1657⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7557 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4343,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1056,Z5307,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6761,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R Z7819 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4649,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R (R Z5459 u38 38) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2310,(R Z6928 u108 108),Z2310,Z2310⟩,Z3430⟩,⟨⟨Z654,(R (R Z4840 u12 12) u107 107),Z654,Z654⟩,⟨(R u93 Z1490 93),(R Z5672 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u121 Z2542 121),Z7313,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩,⟨⟨(R u1 Z825 1),(R (R Z4991 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R Z5798 u107 107),Z1712,Z1712⟩,⟨(R Z2769 u125 125),Z7612,(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R Z3983 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4077 u38 38) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z894 84),Z5037,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1816 u107 107),Z5832,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2837,Z7713,Z2837,Z2837⟩⟩,⟨⟨(R Z270 u38 38),Z4494,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1110,(R (R (R Z5364 u38 38) u102 102) u107 107),Z1110,Z1110⟩,⟨(R Z2052 u38 38),Z6812,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4719 u127 127),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5502 u127 127),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2417,Z7017,Z2417,Z2417⟩,Z3519⟩,⟨⟨(R u7 Z725 7),(R (R Z4872 u12 12) u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1571,(R Z5706 u127 127),Z1571,Z1571⟩,⟨Z2632,(R Z7419 u108 108),Z2632,Z2632⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4243,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z5219,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1845,(R Z5861 u127 127),Z1845,Z1845⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7745 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4531 u38 38) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),Z5397,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),(R Z6845 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R Z518 u12 12),(R Z4782 u12 12),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1386,(R (R Z5603 u38 38) u102 102),Z1386,Z1386⟩,⟨(R u46 Z2458 46),(R Z7217 u28 28),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3569⟩,⟨⟨(R Z780 u12 12),(R Z4890 u12 12),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5732 u38 38) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7515,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4303,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5264 u38 38) u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1911,Z6726,Z1911,Z1911⟩,⟨(R u57 Z2947 57),(R Z7772 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4602 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1186,(R (R Z5443 u38 38) u102 102),Z1186,Z1186⟩,⟨Z2210,Z6868,Z2210,Z2210⟩,Z3380⟩,⟨⟨(R Z620 u29 29),(R Z4810 u12 12),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1433,Z5648,Z1433,Z1433⟩,⟨(R Z2504 u110 110),Z7265,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3644⟩,⟨⟨Z804,Z4932,Z804,Z804⟩,⟨(R u1 Z1666 1),(R (R Z5748 u38 38) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7584 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4367 u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u93 Z1067 93),(R (R Z5316 u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1996 7),Z6772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z7827 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4659,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1232,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1232,Z1232⟩,⟨Z2336,(R Z6961 u28 28),Z2336,Z2336⟩,Z3449⟩,⟨⟨(R u74 Z679 74),(R Z4845 u12 12),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R (R u93 Z1498 93) u125 125),Z5680,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2550 121),Z7337,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨(R u65 Z843 65),Z4999,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),(R Z5802 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2803 126),(R Z7619 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4002 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4018 u12 12),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5006 u38 38) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u102 102),(R (R Z5813 u107 107) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2821 u102 102),(R (R Z7648 u28 28) u108 108),(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4458,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z5346,Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R Z6789 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R Z7845 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4671 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),Z5484,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6985,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3472⟩,⟨⟨(R u74 Z695 74),(R (R (R Z4851 u12 12) u38 38) u102 102),(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5688,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7356 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4100,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z903 84),(R (R Z5197 u38 38) u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z5838,Z1822,Z1822⟩,⟨Z2863,(R Z7723 u108 108),Z2863,Z2863⟩⟩,⟨⟨(R Z296 u102 102),Z4506,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1123,(R (R Z5369 u38 38) u102 102),Z1123,Z1123⟩,⟨Z2064,Z6831,Z2064,Z2064⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u74 Z480 74),(R Z4746 u12 12),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u74 Z1326 74),(R Z5589 u107 107),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2429,(R Z7023 u108 108),Z2429,Z2429⟩,Z3531⟩,⟨⟨(R u71 Z742 71),(R Z4877 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u93 Z1581 93),(R (R (R Z5721 u38 38) u102 102) u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2640 116),(R (R Z7449 u28 28) u108 108),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4255,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),(R (R Z5247 u38 38) u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u116 Z1854 116),(R Z5867 u127 127),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2912,(R Z7751 u28 28),Z2912,Z2912⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4542 u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),Z5412,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6852 u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3341⟩,⟨⟨(R Z541 u107 107),(R (R Z4790 u12 12) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1392,(R (R Z5624 u107 107) u127 127),Z1392,Z1392⟩,⟨(R u46 Z2467 46),Z7241,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3613⟩,⟨⟨Z790,(R Z4895 u12 12),Z790,Z790⟩,⟨Z1642,(R (R (R Z5737 u38 38) u102 102) u127 127),Z1642,Z1642⟩,⟨(R u116 Z2703 116),(R Z7528 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4322,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R (R Z5284 u107 107) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1922 u102 102),Z6753,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2961 121),(R Z7783 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4620 u107 107) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z5450,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2248,Z6877,Z2248,Z2248⟩,Z3388⟩,⟨⟨(R u93 Z631 93),(R Z4832 u12 12),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1439,(R (R Z5656 u38 38) u102 102),Z1439,Z1439⟩,⟨(R u57 Z2516 57),Z7275,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3653⟩,⟨⟨Z809,Z4946,Z809,Z809⟩,⟨(R u65 Z1695 65),(R Z5790 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2749,(R Z7592 u28 28),Z2749,Z2749⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4042 u12 12),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z5010 u38 38) u102 102),Z882,Z882⟩,⟨Z1779,Z5818,Z1779,Z1779⟩,⟨Z2828,(R (R Z7693 u28 28) u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4470 u38 38) u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5354 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R Z6802 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4686,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5490,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2401,(R Z6994 u28 28),Z2401,Z2401⟩,Z3498⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4855 u12 12) u38 38) u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),Z5694,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2589 116),Z7378,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4207,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,Z5210,Z908,Z908⟩,⟨Z1829,Z5844,Z1829,Z1829⟩,⟨Z2874,(R Z7734 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4523 u38 38) u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1127,(R Z5382 u107 107),Z1127,Z1127⟩,⟨(R Z2077 u102 102),(R Z6835 u108 108),(R Z2077 u102 102),(R Z2077 u102 102)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4769 u12 12),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1355,Z5594,Z1355,Z1355⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7031 u108 108),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3547⟩,⟨⟨(R u71 Z749 71),(R Z4883 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1590 93),(R (R Z5725 u38 38) u102 102),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 Z2647 116),(R Z7464 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4271 u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5254,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1863 116),(R Z5871 u127 127),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 Z2923 116),(R (R Z7759 u28 28) u108 108),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4549 u38 38) u102 102) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R Z5432 u38 38) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6858,Z2194,Z2194⟩,Z3355⟩,⟨⟨(R u74 Z573 74),(R (R Z4798 u12 12) u127 127),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u84 Z1425 84),Z5633,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2488,(R Z7250 u28 28),Z2488,Z2488⟩,Z3619⟩,⟨⟨Z796,(R Z4899 u12 12),Z796,Z796⟩,⟨Z1654,(R (R Z5741 u38 38) u102 102),Z1654,Z1654⟩,⟨(R u116 Z2709 116),Z7549,(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4328 u38 38) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1049 u29 29),(R Z5297 u127 127),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),Z6758,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R Z7799 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z344 7),Z4638,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),(R (R Z5456 u38 38) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,Z3425⟩,⟨⟨(R u93 Z644 93),(R Z4836 u12 12),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1484 93),(R (R Z5660 u38 38) u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2535 121),Z7286,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3663⟩,⟨⟨(R u1 Z817 1),Z4962,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R (R Z5795 u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2761,Z7602,Z2761,Z2761⟩,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4058,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z888 u20 20),(R Z5024 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z1813 u107 107),Z5824,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2833,Z7702,Z2833,Z2833⟩⟩,⟨⟨Z247,Z4486,Z247,Z247⟩,⟨Z1107,Z5360,Z1107,Z1107⟩,⟨Z2036,(R Z6808 u28 28),Z2036,Z2036⟩,(R u116 Z3115 116)⟩,⟨⟨(R u65 Z428 65),Z4711,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5496,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2409,(R Z6998 u28 28),Z2409,Z2409⟩,Z3505⟩,⟨⟨(R u7 Z720 7),(R (R Z4868 u12 12) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1560,(R Z5701 u127 127),Z1560,Z1560⟩,⟨Z2605,(R Z7407 u108 108),Z2605,Z2605⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z5216,Z935,Z935⟩,⟨(R Z1839 u52 52),(R Z5852 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2878,(R Z7741 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4527 u38 38) u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R Z5389 u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2081,(R Z6842 u28 28),Z2081,Z2081⟩,(R Z3315 u127 127)⟩,⟨⟨Z493,(R Z4777 u12 12),Z493,Z493⟩,⟨Z1372,(R (R Z5600 u38 38) u102 102),Z1372,Z1372⟩,⟨Z2454,Z7195,Z2454,Z2454⟩,Z3564⟩,⟨⟨Z772,(R Z4887 u12 12),Z772,Z772⟩,⟨Z1614,(R (R Z5729 u38 38) u102 102),Z1614,Z1614⟩,⟨Z2665,(R Z7491 u28 28),Z2665,Z2665⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4285,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5261 u38 38) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1894 u38 38),Z6723,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2941 57),(R (R Z7765 u28 28) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4590 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5438,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,Z6864,Z2202,Z2202⟩,Z3373⟩,⟨⟨(R u74 Z584 74),(R Z4807 u12 12),(R u74 Z584 74),(R u74 Z584 74)⟩,⟨(R u84 Z1429 84),Z5644,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2501 u108 108) u110 110),Z7258,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3635⟩,⟨⟨Z800,Z4921,Z800,Z800⟩,⟨Z1658,(R (R Z5745 u38 38) u102 102),Z1658,Z1658⟩,⟨(R u116 Z2713 116),(R Z7561 u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3868⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4346,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1058 93),Z5308,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1992 7),Z6766,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),(R Z7823 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4650,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1222,(R (R Z5460 u38 38) u102 102),Z1222,Z1222⟩,⟨(R Z2321 u61 61),Z6940,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3441⟩,⟨⟨(R u46 Z661 46),(R Z4842 u12 12),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5673 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2544 121),(R Z7316 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨(R u1 Z827 1),Z4995,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1715,(R Z5799 u107 107),Z1715,Z1715⟩,⟨(R Z2770 u125 125),Z7613,(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R Z3990 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4078 u38 38) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z895,(R Z5041 u127 127),Z895,Z895⟩,⟨(R Z1817 u107 107),(R Z5834 u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2838,(R Z7714 u108 108),Z2838,Z2838⟩⟩,⟨⟨(R Z271 u38 38),Z4498,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1112,(R (R Z5365 u38 38) u102 102),Z1112,Z1112⟩,⟨(R Z2053 u38 38),Z6813,(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4722,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5503,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2418,(R Z7018 u108 108),Z2418,Z2418⟩,Z3524⟩,⟨⟨(R u71 Z733 71),(R (R Z4873 u12 12) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1572,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1572,Z1572⟩,⟨(R Z2634 u52 52),(R Z7440 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4246,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z944 84),(R Z5221 u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u116 Z1847 116),Z5863,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7747 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4532 u38 38) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5398,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6847 u28 28),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3321⟩,⟨⟨Z519,(R (R Z4783 u12 12) u127 127),Z519,Z519⟩,⟨Z1388,(R (R Z5604 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2459,Z7222,Z2459,Z2459⟩,Z3570⟩,⟨⟨Z782,(R Z4891 u12 12),Z782,Z782⟩,⟨Z1633,(R (R Z5733 u38 38) u102 102),Z1633,Z1633⟩,⟨(R u116 Z2697 116),(R Z7518 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3833⟩⟩,⟨⟨⟨Z88,Z4306,Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5265 u38 38) u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1914,(R Z6727 u108 108),Z1914,Z1914⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7776,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4610 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1191,(R Z5445 u107 107),Z1191,Z1191⟩,⟨Z2212,Z6869,Z2212,Z2212⟩,Z3382⟩,⟨⟨Z621,(R Z4811 u12 12),Z621,Z621⟩,⟨(R u84 Z1434 84),(R Z5649 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7268 u108 108),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3645⟩,⟨⟨Z805,Z4940,Z805,Z805⟩,⟨(R u1 Z1672 1),(R (R (R Z5749 u38 38) u102 102) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3882⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4368 u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1072,Z5323,Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z6774,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),(R Z7829 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4662,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1235,(R Z5474 u107 107),Z1235,Z1235⟩,⟨Z2339,(R Z6967 u108 108),Z2339,Z2339⟩,Z3454⟩,⟨⟨Z680,(R Z4846 u12 12),Z680,Z680⟩,⟨(R (R u93 Z1499 93) u125 125),Z5682,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2551 121),Z7344,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3719⟩,⟨⟨(R u65 Z845 65),(R Z5001 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 Z1746 106),(R (R Z5806 u107 107) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2807 126),(R Z7623 u108 108),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R (R (R Z4006 u12 12) u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4022 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,(R (R Z5007 u38 38) u102 102),Z859,Z859⟩,⟨Z1765,(R (R Z5815 u107 107) u127 127),Z1765,Z1765⟩,⟨Z2825,(R Z7669 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z5348,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6799,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u1 Z401 1),Z4679,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5486,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6986,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3475⟩,⟨⟨(R Z702 u110 110),(R (R (R Z4852 u12 12) u38 38) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1539 126),Z5689,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z7357 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4114,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z904 84),Z5203,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,Z5840,Z1823,Z1823⟩,⟨Z2864,(R Z7727 u108 108),Z2864,Z2864⟩⟩,⟨⟨(R Z297 u102 102),(R Z4510 u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1124,(R (R Z5370 u38 38) u102 102),Z1124,Z1124⟩,⟨Z2073,Z6832,Z2073,Z2073⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R Z4747 u12 12),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R u74 Z1331 74),Z5591,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2431,Z7024,Z2431,Z2431⟩,Z3534⟩,⟨⟨(R u71 Z745 71),(R Z4879 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u93 Z1582 93),(R (R (R Z5722 u38 38) u102 102) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2642 116),(R Z7450 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4265,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,Z5250,Z958,Z958⟩,⟨(R u116 Z1856 116),(R Z5868 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2916 116),(R Z7753 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4543 u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),Z5413,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6853,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,Z3351⟩,⟨⟨(R Z543 u107 107),(R Z4792 u12 12),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1393,Z5628,Z1393,Z1393⟩,⟨(R u46 Z2469 46),(R Z7244 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3615⟩,⟨⟨Z791,(R Z4896 u12 12),Z791,Z791⟩,⟨Z1644,(R (R Z5738 u38 38) u102 102),Z1644,Z1644⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7546,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4323,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5287,Z1023,Z1023⟩,⟨Z1923,(R Z6754 u28 28),Z1923,Z1923⟩,⟨(R u121 Z2962 121),(R Z7787 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4628,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u20 20),Z5451,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2250,(R Z6878 u108 108),Z2250,Z2250⟩,Z3390⟩,⟨⟨Z632,(R Z4833 u12 12),Z632,Z632⟩,⟨(R u84 Z1440 84),(R (R Z5657 u38 38) u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2518 57),Z7277,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3656⟩,⟨⟨Z810,Z4947,Z810,Z810⟩,⟨(R u65 Z1698 65),(R Z5791 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2751,(R (R Z7593 u28 28) u108 108),Z2751,Z2751⟩,(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4046 u12 12) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R (R Z5011 u38 38) u102 102) u127 127),Z884,Z884⟩,⟨Z1787,Z5820,Z1787,Z1787⟩,⟨Z2829,(R Z7694 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5355,Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6803,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4690 u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1276 121),Z5491,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2402,(R Z6995 u28 28),Z2402,Z2402⟩,Z3500⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4856 u12 12) u38 38) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1546 126),Z5695,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2598 116),(R Z7379 u108 108),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4209 u38 38) u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R (R Z5211 u38 38) u102 102),Z909,Z909⟩,⟨Z1831,(R Z5846 u127 127),Z1831,Z1831⟩,⟨(R Z2875 u127 127),(R Z7736 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4524 u38 38) u102 102),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1128,(R Z5383 u107 107),Z1128,Z1128⟩,⟨(R Z2078 u102 102),Z6838,(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4772 u12 12),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1358,Z5595,Z1358,Z1358⟩,⟨(R Z2451 u127 127),(R Z7033 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3548⟩,⟨⟨(R u71 Z751 71),(R Z4884 u12 12),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1591 93),(R (R Z5726 u38 38) u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u116 Z2648 116),Z7469,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4278 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),(R Z5257 u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1866 u108 108),(R Z5872 u127 127),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2924,(R Z7760 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4550 u38 38) u102 102) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R Z5434 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6859 u108 108),Z2196,Z2196⟩,Z3357⟩,⟨⟨(R u74 Z574 74),(R Z4800 u12 12),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨Z1426,Z5635,Z1426,Z1426⟩,⟨Z2489,(R Z7252 u28 28),Z2489,Z2489⟩,Z3620⟩,⟨⟨Z797,(R Z4901 u12 12),Z797,Z797⟩,⟨Z1655,(R (R (R Z5742 u38 38) u102 102) u127 127),Z1655,Z1655⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7551,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3863⟩⟩,⟨⟨⟨Z141,(R Z4334 u107 107),Z141,Z141⟩,⟨(R u93 Z1051 93),(R Z5302 u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),Z6759,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z7808 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4642,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),(R (R Z5457 u38 38) u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2297 46),Z6925,(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3427⟩,⟨⟨Z647,(R (R Z4837 u12 12) u127 127),Z647,Z647⟩,⟨(R u93 Z1485 93),(R (R Z5661 u38 38) u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2538 121),(R Z7287 u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3665⟩,⟨⟨(R u1 Z819 1),(R (R Z4980 u38 38) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1704 65),(R Z5796 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2766 u125 125),Z7605,(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z3971 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4062,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z891 84),(R (R Z5028 u107 107) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1814,(R Z5827 u127 127),Z1814,Z1814⟩,⟨Z2834,Z7705,Z2834,Z2834⟩⟩,⟨⟨Z268,Z4488,Z268,Z268⟩,⟨Z1108,Z5361,Z1108,Z1108⟩,⟨Z2047,Z6810,Z2047,Z2047⟩,(R (R Z3120 u108 108) u122 122)⟩,⟨⟨(R u65 Z431 65),Z4714,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5498 u127 127),Z1288,Z1288⟩,⟨Z2411,Z7003,Z2411,Z2411⟩,Z3506⟩,⟨⟨(R u7 Z722 7),(R (R Z4869 u12 12) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1562,Z5702,Z1562,Z1562⟩,⟨(R Z2611 u122 122),(R Z7413 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4231,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z5217,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1841 u52 52),(R Z5856 u127 127),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2888,(R Z7743 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4528 u38 38) u102 102),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),Z5390,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2082 u102 102),(R Z6843 u28 28),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3317⟩,⟨⟨(R Z514 u12 12),(R Z4780 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1374,(R (R Z5601 u38 38) u102 102),Z1374,Z1374⟩,⟨(R u46 Z2455 46),(R Z7198 u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3566⟩,⟨⟨Z774,(R (R Z4888 u12 12) u127 127),Z774,Z774⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5730 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2693 116),(R Z7497 u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3829⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4286,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1008 84),(R (R Z5262 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1908,Z6724,Z1908,Z1908⟩,⟨(R u57 Z2945 57),(R Z7767 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4594 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z5439,Z1182,Z1182⟩,⟨Z2204,(R Z6865 u108 108),Z2204,Z2204⟩,Z3375⟩,⟨⟨(R Z597 u108 108),(R Z4808 u12 12),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1430,(R Z5646 u127 127),Z1430,Z1430⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7261 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3641⟩,⟨⟨Z801,Z4925,Z801,Z801⟩,⟨Z1659,(R (R (R Z5746 u38 38) u102 102) u127 127),Z1659,Z1659⟩,⟨Z2719,(R Z7568 u28 28),Z2719,Z2719⟩,Z3875⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4359,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1062,(R Z5309 u127 127),Z1062,Z1062⟩,⟨(R u7 Z1993 7),Z6768,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z7824,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4654,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1225 84),(R (R Z5461 u38 38) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2332,Z6952,Z2332,Z2332⟩,Z3443⟩,⟨⟨(R u46 Z667 46),(R Z4843 u12 12),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5676 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7322 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨(R u1 Z830 1),Z4997,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5800 u107 107),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R Z2771 u125 125),(R Z7614 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z3991 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4079 u38 38) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,Z5042,Z897,Z897⟩,⟨Z1818,Z5835,Z1818,Z1818⟩,⟨Z2848,Z7715,Z2848,Z2848⟩⟩,⟨⟨Z287,Z4501,Z287,Z287⟩,⟨Z1114,(R (R Z5366 u38 38) u102 102),Z1114,Z1114⟩,⟨(R Z2054 u38 38),(R Z6814 u108 108),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u74 Z477 74),(R Z4726 u127 127),(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5504,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2420,Z7019,Z2420,Z2420⟩,Z3527⟩,⟨⟨(R u71 Z736 71),(R (R Z4874 u12 12) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1574 u29 29),(R (R (R Z5718 u38 38) u102 102) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2635 u52 52),(R Z7444 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3786⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4250 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z945 84),Z5235,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1848,Z5864,Z1848,Z1848⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7748 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4535 u38 38) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),Z5400,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6849,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3326⟩,⟨⟨Z522,(R Z4784 u12 12),Z522,Z522⟩,⟨Z1389,(R (R Z5605 u38 38) u102 102),Z1389,Z1389⟩,⟨Z2461,(R Z7223 u108 108),Z2461,Z2461⟩,Z3572⟩,⟨⟨(R Z783 u12 12),(R Z4892 u12 12),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1635,(R (R Z5734 u38 38) u102 102),Z1635,Z1635⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7524 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4310 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5266 u38 38) u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1919 u102 102),Z6728,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2955 121),Z7777,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4614 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1197,Z5447,Z1197,Z1197⟩,⟨Z2213,(R Z6870 u108 108),Z2213,Z2213⟩,Z3384⟩,⟨⟨(R Z625 u29 29),(R (R Z4812 u12 12) u127 127),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1435 84),(R Z5651 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2507,Z7272,Z2507,Z2507⟩,Z3647⟩,⟨⟨Z806,(R (R Z4941 u38 38) u102 102),Z806,Z806⟩,⟨(R u65 Z1689 65),(R (R Z5750 u38 38) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7589 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3883⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4426 u38 38) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1076,Z5324,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z6785,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),(R Z7833 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4663,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1239 57),(R Z5475 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6975,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u74 Z683 74),(R Z4847 u12 12),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5683,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2560,Z7346,Z2560,Z2560⟩,Z3725⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u106 Z1752 106),(R Z5807 u107 107),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2809 126),(R Z7627 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R (R Z4007 u12 12) u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4030 u12 12),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R (R Z5008 u38 38) u102 102),Z864,Z864⟩,⟨Z1771,(R (R Z5816 u107 107) u127 127),Z1771,Z1771⟩,⟨Z2826,(R Z7690 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4466 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5349,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),Z6800,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3071⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4682,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1270 121),Z5488,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6987,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3489⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4853 u12 12) u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R Z5692 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7358 u28 28) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4195,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z905 84),Z5204,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R Z5842 u127 127),Z1825,Z1825⟩,⟨(R Z2872 u127 127),(R Z7729 u108 108),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4518 u38 38) u102 102) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1125,(R (R Z5371 u38 38) u102 102),Z1125,Z1125⟩,⟨Z2074,Z6833,Z2074,Z2074⟩,(R u126 Z3301 126)⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4748 u12 12),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R Z1336 u122 122),Z5592,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7026,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3545⟩,⟨⟨(R u71 Z746 71),(R Z4880 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1584,(R (R (R Z5723 u38 38) u102 102) u107 107),Z1584,Z1584⟩,⟨(R u116 Z2644 116),Z7461,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4269 u38 38) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,Z5251,Z969,Z969⟩,⟨Z1857,Z5869,Z1857,Z1857⟩,⟨Z2920,(R Z7754 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4546 u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R Z5414 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6855,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3352⟩,⟨⟨(R Z544 u107 107),(R Z4794 u12 12),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1421,Z5630,Z1421,Z1421⟩,⟨Z2472,Z7245,Z2472,Z2472⟩,Z3616⟩,⟨⟨Z794,(R (R Z4897 u12 12) u127 127),Z794,Z794⟩,⟨Z1646,(R (R Z5739 u38 38) u102 102),Z1646,Z1646⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7547,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4326 u38 38) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1044 u29 29),Z5288,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,Z6756,Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z7791 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4630,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),(R Z5453 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,(R Z6880 u108 108),Z2259,Z2259⟩,Z3422⟩,⟨⟨(R u93 Z635 93),(R Z4834 u12 12),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1443,(R (R Z5658 u38 38) u102 102),Z1443,Z1443⟩,⟨(R u57 Z2521 57),(R Z7279 u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3658⟩,⟨⟨Z811,Z4949,Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5793 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2755,(R Z7594 u28 28),Z2755,Z2755⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4047 u12 12) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R Z5021 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1788,Z5821,Z1788,Z1788⟩,⟨Z2830,Z7699,Z2830,Z2830⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4482,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,Z5356,Z1105,Z1105⟩,⟨(R u71 Z2023 71),Z6805,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4691 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5493 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,(R Z6996 u28 28),Z2404,Z2404⟩,Z3501⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4857 u12 12) u38 38) u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1553,Z5698,Z1553,Z1553⟩,⟨(R u116 Z2599 116),(R Z7392 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4211 u38 38) u102 102),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R Z5213 u107 107),Z915,Z915⟩,⟨Z1833,Z5847,Z1833,Z1833⟩,⟨(R Z2876 u127 127),(R (R Z7737 u28 28) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4525 u38 38) u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5384 u107 107),Z1129,Z1129⟩,⟨(R Z2079 u102 102),(R Z6840 u28 28),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u106 (R u74 Z486 74) 106),(R (R (R Z4773 u12 12) u38 38) u102 102),(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R Z1363 u28 28),(R Z5597 u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7179,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3550⟩,⟨⟨Z758,(R Z4885 u12 12),Z758,Z758⟩,⟨(R Z1604 u127 127),(R (R Z5727 u38 38) u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2651,(R Z7470 u108 108),Z2651,Z2651⟩,Z3826⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4280 u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5259 u38 38) u102 102) u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,⟨Z2928,(R Z7762 u28 28),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4551 u38 38) u102 102) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),Z5436,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6862,Z2198,Z2198⟩,Z3359⟩,⟨⟨Z577,(R (R (R Z4802 u12 12) u38 38) u102 102),Z577,Z577⟩,⟨Z1427,(R Z5642 u127 127),Z1427,Z1427⟩,⟨Z2490,(R (R Z7253 u28 28) u108 108),Z2490,Z2490⟩,Z3632⟩,⟨⟨Z798,(R (R Z4902 u12 12) u127 127),Z798,Z798⟩,⟨Z1656,(R (R Z5743 u38 38) u102 102),Z1656,Z1656⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7553 u108 108),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3864⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4342,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1054 93),Z5303,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1987 7),(R Z6760 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),Z7818,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4646 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),(R (R Z5458 u38 38) u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2304 46),Z6926,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3428⟩,⟨⟨Z652,(R (R (R Z4838 u12 12) u38 38) u102 102),Z652,Z652⟩,⟨(R u93 Z1487 93),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2541 121),(R Z7289 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩,⟨⟨(R u1 Z823 1),Z4986,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R Z5797 u107 107),Z1706,Z1706⟩,⟨(R Z2767 u125 125),(R Z7608 u108 108),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z3974 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4070,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z892 84),(R Z5035 u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1815 u107 107),(R Z5831 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2836,(R Z7708 u108 108),Z2836,Z2836⟩⟩,⟨⟨(R Z269 u38 38),Z4490,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1109,(R Z5362 u127 127),Z1109,Z1109⟩,⟨Z2049,Z6811,Z2049,Z2049⟩,(R u126 Z3201 126)⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4718 u127 127),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5500,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2413,Z7016,Z2413,Z2413⟩,Z3517⟩,⟨⟨(R u7 Z723 7),(R (R Z4870 u12 12) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1563,(R Z5704 u127 127),Z1563,Z1563⟩,⟨Z2613,Z7418,Z2613,Z2613⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4239,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5218,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1844 u52 52),(R Z5859 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z7744 u28 28) u108 108),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4529 u38 38) u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),Z5394,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R Z6844 u28 28) u108 108),Z2083,Z2083⟩,Z3318⟩,⟨⟨(R Z515 u12 12),(R Z4781 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1379,(R (R Z5602 u38 38) u102 102),Z1379,Z1379⟩,⟨(R u46 Z2456 46),(R Z7211 u108 108),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3568⟩,⟨⟨(R Z779 u12 12),(R Z4889 u12 12),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5731 u38 38) u102 102) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),Z7505,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4287,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5263 u38 38) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1909,Z6725,Z1909,Z1909⟩,⟨(R u57 Z2946 57),Z7769,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z334,(R Z4598 u107 107),Z334,Z334⟩,⟨Z1184,Z5440,Z1184,Z1184⟩,⟨Z2207,Z6866,Z2207,Z2207⟩,Z3376⟩,⟨⟨Z599,(R Z4809 u12 12),Z599,Z599⟩,⟨(R u84 Z1431 84),Z5647,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2503 u108 108) u110 110),Z7262,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3642⟩,⟨⟨Z803,(R (R Z4926 u38 38) u102 102),Z803,Z803⟩,⟨(R u1 Z1663 1),(R (R Z5747 u38 38) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,(R Z7578 u28 28),Z2735,Z2735⟩,Z3880⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4362,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u93 Z1064 93),Z5315,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1995 7),(R Z6769 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z7826,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4658,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1226 84),(R (R Z5462 u38 38) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2334,(R Z6955 u108 108),Z2334,Z2334⟩,Z3446⟩,⟨⟨(R (R Z673 u10 10) u30 30),(R Z4844 u12 12),(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5679 u107 107) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7328 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨(R u65 Z840 65),Z4998,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1735 u38 38),(R (R Z5801 u107 107) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2800 126),Z7615,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z3998 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4086 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5050 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R Z5836 u127 127),Z1819,Z1819⟩,⟨Z2854,Z7717,Z2854,Z2854⟩⟩,⟨⟨Z290,Z4502,Z290,Z290⟩,⟨Z1118,(R (R Z5367 u38 38) u102 102),Z1118,Z1118⟩,⟨Z2055,Z6815,Z2055,Z2055⟩,Z3231⟩,⟨⟨(R u74 Z478 74),(R Z4730 u127 127),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u74 Z1317 74),(R Z5507 u127 127),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2423,Z7021,Z2423,Z2423⟩,Z3528⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4875 u12 12) u107 107) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u29 29),(R (R (R Z5719 u38 38) u102 102) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2637 u52 52),(R Z7446 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4251 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z947 84),(R (R Z5236 u38 38) u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u116 Z1850 116),(R Z5865 u127 127),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2905 116),(R Z7749 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4539 u38 38) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5405,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6850,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3333⟩,⟨⟨Z525,(R Z4787 u12 12),Z525,Z525⟩,⟨Z1390,(R (R Z5606 u38 38) u102 102),Z1390,Z1390⟩,⟨Z2463,Z7224,Z2463,Z2463⟩,Z3575⟩,⟨⟨Z785,(R (R Z4893 u12 12) u127 127),Z785,Z785⟩,⟨Z1638,(R (R Z5735 u38 38) u102 102),Z1638,Z1638⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7526 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1920 u102 102),Z6749,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z2956 121),(R Z7778 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4618 u107 107) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1198,Z5448,Z1198,Z1198⟩,⟨Z2215,(R Z6874 u108 108),Z2215,Z2215⟩,Z3385⟩,⟨⟨(R u93 Z628 93),(R (R (R Z4827 u12 12) u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1437 84),(R (R (R Z5654 u38 38) u102 102) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u57 Z2509 57),Z7273,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3649⟩,⟨⟨Z807,Z4944,Z807,Z807⟩,⟨(R u65 Z1692 65),(R (R (R Z5751 u38 38) u102 102) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7590 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3884⟩⟩,⟨⟨⟨Z189,(R (R Z4427 u38 38) u102 102),Z189,Z189⟩,⟨Z1077,Z5340,Z1077,Z1077⟩,⟨(R u71 Z2010 71),Z6786,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3046 121),(R Z7837 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4666,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1244 57),(R Z5478 u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6976,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u74 Z689 74),(R (R Z4848 u12 12) u127 127),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5684,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2570,(R Z7349 u108 108),Z2570,Z2570⟩,Z3729⟩,⟨⟨(R u65 Z849 65),(R (R Z5004 u38 38) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u106 Z1753 106),(R Z5808 u107 107),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2813 126),Z7636,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4008 u12 12) u38 38) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26804 ok26804)
