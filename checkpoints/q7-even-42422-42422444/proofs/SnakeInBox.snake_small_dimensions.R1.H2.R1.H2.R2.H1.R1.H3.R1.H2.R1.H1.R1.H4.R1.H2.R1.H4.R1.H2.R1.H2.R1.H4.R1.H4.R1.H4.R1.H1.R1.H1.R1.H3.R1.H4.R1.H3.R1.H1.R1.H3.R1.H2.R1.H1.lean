import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s39148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178801) (lf 6272523563778688778248) (lf 90117)) (node (lf 1008911880453062808) (lf 136347495383051) (lf 8191264187117543702566) (lf 1008911880453062808)) (node (lf 15235342531) (lf 963856087936090140) (lf 15235342531) (lf 15235342531)) (node (lf 140752589553824) (lf 8412616123096857378880) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 7379382255801213173892) (lf 3342697) (lf 7674737322161552801800) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 1053962168632688730) (lf 96768164659336) (lf 96768164659336)) (node (lf 5973352521) (lf 7896071249239915102252) (lf 5973352521) (lf 5973352521)) (node (lf 131407546245347) (lf 1080973870188331080) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 14026940553) (lf 131951596797963) (lf 6272586620770541846548) (lf 14026940553)) (node (lf 62126769446959) (lf 900805697582202908) (lf 62126769446959) (lf 62126769446959)) (node (lf 53331750412361) (lf 8043744285419708792884) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 8855491124144743727206) (lf 974899) (lf 974899))) (node (node (lf 50029725442067) (lf 819754097288069172) (lf 909831588668850202) (lf 50029725442067)) (node (lf 16711606453) (lf 1026930676404617288) (lf 16711606453) (lf 16711606453)) (node (lf 66526963769417) (lf 981884782781349942) (lf 66526963769417) (lf 66526963769417)) (node (lf 3285391) (lf 1130534359092019232) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 3440955) (lf 7305586267904576503816) (lf 1204359)) (node (lf 15235113123) (lf 1080969472745799744) (lf 891817191635730480) (lf 15235113123)) (node (lf 13490495621) (lf 864776898818342940) (lf 13490495621) (lf 13490495621)) (node (lf 6778806309) (lf 8634085138372831739968) (lf 6778806309) (lf 6778806309))) (node (node (lf 9731940485) (lf 3252619) (lf 7305586270103599759372) (lf 9731940485)) (node (lf 1053937981860438154) (lf 1053965467436007520) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 58829979639883) (lf 981879285223211052) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177901) (lf 1026938371241181270) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 85771235573788) (lf 7674755343157132083220) (lf 12013723795)) (node (lf 16174686381) (lf 1035922482496585772) (lf 16174686381) (lf 16174686381)) (node (lf 14027399313) (lf 8855446060660679245876) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1130517864806744072) (lf 2023543) (lf 2023543))) (node (node (lf 2214830107) (lf 1035926879670681652) (lf 855777398426517536) (lf 2214830107)) (node (lf 172627285393434) (lf 1080983767537811546) (lf 172627285393434) (lf 172627285393434)) (node (lf 120410684874907) (lf 900825483422728250) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244301) (lf 1130500274902138922) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 720650713075810312) (lf 2483134469)) (node (lf 12148056197) (lf 1026930675532202056) (lf 909835989131280454) (lf 12148056197)) (node (lf 56630687948871) (lf 8412697168098940895260) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808365607) (lf 8043744296414825070664) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253959) (lf 10201653259) (lf 7305631306099873546252) (lf 253959)) (node (lf 95119232770189) (lf 1117018060974129252) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906513093) (lf 9150666019036560490540) (lf 15906513093) (lf 15906513093)) (node (lf 110620845065368920025317422) (lf 9150612001129799385178) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10537312389) (lf 1080949681804935196) (lf 104463671689238) (lf 10537312389)) (node (lf 12148170915) (lf 98966248079412) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 1116991672091082804) (lf 1728707) (lf 1728707)) (node (lf 16577650871) (lf 1130488178797658132) (lf 16577650871) (lf 16577650871))) (node (node (lf 720662262378037388) (lf 1008906378532012039) (lf 7674755349754201849888) (lf 720662262378037388)) (node (lf 12819284142) (lf 1117021360649863274) (lf 12819284142) (lf 12819284142)) (node (lf 52232909938767) (lf 981902372551442490) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227927) (lf 1130534360165761072) (lf 3227927) (lf 3227927)))) (node (node (node (lf 188423) (lf 3391835) (lf 855780695350837256) (lf 188423)) (node (lf 15503515811) (lf 1035945568885194763) (lf 8191246189211708604484) (lf 15503515811)) (node (lf 44535120453701) (lf 1035913684658733084) (lf 44535120453701) (lf 44535120453701)) (node (lf 8121098343) (lf 8486511190180933402696) (lf 8121098343) (lf 8121098343))) (node (node (lf 1140957193) (lf 109961364430920) (lf 7453277316283856453644) (lf 1140957193)) (node (lf 7449485359) (lf 1080992562758418538) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 7379562419573154644020) (lf 7449731147) (lf 7449731147)) (node (lf 7584210993) (lf 9150621011627589025888) (lf 7584210993) (lf 7584210993))) (node (node (lf 963870385950048390) (lf 1008900883859898412) (lf 7453205266386399789082) (lf 963870385950048390)) (node (lf 65424633159703) (lf 131951596798010) (lf 65424633159703) (lf 65424633159703)) (node (lf 52232775720983) (lf 7896107283534492270646) (lf 52232775720983) (lf 52232775720983)) (node (lf 210015244697710) (lf 1130494776270176282) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 53330676293661) (lf 109955995090955) (lf 909817290588504100) (lf 53330676293661)) (node (lf 17248559281) (lf 8412526031313100505116) (lf 17248559281) (lf 17248559281)) (node (lf 6510338137) (lf 1080989262411497530) (lf 6510338137) (lf 6510338137)) (node (lf 3211559) (lf 1130525565549002822) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 630578720528236552) (lf 286727)) (node (lf 2617548835) (lf 963875882433953856) (lf 909831589742592042) (lf 2617548835)) (node (lf 1613893) (lf 1035913683047759900) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 8412679173491640680512) (lf 7181492323) (lf 7181492323))) (node (node (lf 352267) (lf 3457387) (lf 7674755336560062316552) (lf 352267)) (node (lf 32438747488291) (lf 1117012562409111563) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912455614661) (lf 7896107278036934131756) (lf 114912455614661) (lf 114912455614661)) (node (lf 129207851638955) (lf 8486484176279750525014) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7674638256168252833928) (lf 136349643374603) (lf 6272613642368306118676) (lf 7674638256168252833928)) (node (lf 11215908654132681342992) (lf 1026906487148806172) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502259728) (lf 9150548929844295155764) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1666396739890462770) (lf 1117019159881777254) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 85231410240267290920763402) (lf 900818890580885556) (lf 7305793443383040573466) (lf 85231410240267290920763402)) (node (lf 1499289) (lf 1117002668952191048) (lf 1499289) (lf 1499289)) (node (lf 6376087635) (lf 1008906380545622070) (lf 6376087635) (lf 6376087635)) (node (lf 3416479) (lf 138001461313572) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 3350935) (lf 5903651732698609958920) (lf 1335435)) (node (lf 55528894275619) (lf 1116998268757737483) (lf 7453367408067613327408) (lf 55528894275619)) (node (lf 1876165) (lf 8412616103305648078876) (lf 1876165) (lf 1876165)) (node (lf 129757741859012) (lf 8634103152771341254720) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 10537246853) (lf 3449251) (lf 6125012663782550487052) (lf 10537246853)) (node (lf 26941055131685) (lf 1117015860944044043) (lf 26941055131685) (lf 26941055131685)) (node (lf 99740291233317385788735498) (lf 8486529189186280128556) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 1035945570495938646) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 963856091224653852) (lf 999880487445659668) (lf 7748434236364146507923)) (node (lf 16174817457) (lf 94568201568300) (lf 16174817457) (lf 16174817457)) (node (lf 132506252353737) (lf 8634103146174271488052) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121147447) (lf 1130488178260787212) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143888187405) (lf 1080962875944468532) (lf 7674638256163890004000) (lf 18143888187405)) (node (lf 12953559221) (lf 1035951069798908000) (lf 12953559221) (lf 12953559221)) (node (lf 1126020317460381850) (lf 1026926274868150330) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211535) (lf 1130514568553513002) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3342667) (lf 7305649318299359805448) (lf 4630814725)) (node (lf 125906229502117) (lf 1080973870792310856) (lf 1071965575716913222) (lf 125906229502117)) (node (lf 98531217821735768159698950) (lf 981870489130188828) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726941383) (lf 8634040106774604464200) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 94568200896523) (lf 7453223273088327909388) (lf 81605370723245044590002182)) (node (lf 130304007577741) (lf 125352782102539) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756332376260) (lf 8264961099116549947444) (lf 129756332376260) (lf 129756332376260)) (node (lf 132507192058063) (lf 9150621008329054142554) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 1116978478823964700) (lf 7674737329858134196246) (lf 1237015)) (node (lf 819754100241744018) (lf 1008906382290452534) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430134419) (lf 1026920777309962294) (lf 14430134419) (lf 14430134419)) (node (lf 17249018103) (lf 1130488178931875862) (lf 17249018103) (lf 17249018103))) (node (node (lf 846764701413179532) (lf 1035927978913873974) (lf 1071944679627096096) (lf 846764701413179532)) (node (lf 175926222913568) (lf 136349643423864) (lf 175926222913568) (lf 175926222913568)) (node (lf 69825364418591) (lf 1008926169741606970) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162395) (lf 138002669486160) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1237127) (lf 3244383) (lf 882809989696618504) (lf 1237127)) (node (lf 127005875298467) (lf 1117010364392734806) (lf 909835982286176326) (lf 127005875298467)) (node (lf 48933703852103) (lf 1116978477951549468) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584129097) (lf 1008916276150272072) (lf 7584129097) (lf 7584129097))) (node (node (lf 2214731785) (lf 117657945858134) (lf 999903580276899852) (lf 2214731785)) (node (lf 11879702699) (lf 128652189614186) (lf 11879702699) (lf 11879702699)) (node (lf 100949364644900102929465414) (lf 8412580087702768582708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419363537) (lf 9150666047623862812768) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88520954929289) (lf 1035922481624170540) (lf 6493992588950267789338) (lf 88520954929289)) (node (lf 11437512780695877238806) (lf 963875883574804544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151174) (lf 8855337975369133785142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249018081) (lf 1130512368456482842) (lf 17249018081) (lf 17249018081))) (node (node (lf 87046201075363972919820304) (lf 119852807700491) (lf 7453277330577507614758) (lf 87046201075363972919820304)) (node (lf 1597507) (lf 9150395794262824747036) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 1080990361923141690) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326247) (lf 1130525565817438282) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548899) (lf 3473717) (lf 7305577260705321746440) (lf 548899)) (node (lf 11208532131) (lf 981890277923356683) (lf 7453367404769078444074) (lf 11208532131)) (node (lf 13490495683) (lf 85770363158556) (lf 13490495683) (lf 13490495683)) (node (lf 15369789603) (lf 9150548936441364922432) (lf 15369789603) (lf 15369789603))) (node (node (lf 1400971) (lf 3309935) (lf 936823495189987336) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 119856096591962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114362699792580) (lf 900814491930394668) (lf 114362699792580) (lf 114362699792580)) (node (lf 9224435015574619766954) (lf 8412724221582542372950) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 5570207763) (lf 10201686142) (lf 7453232284685629177876) (lf 5570207763)) (node (lf 11216124835161333661712) (lf 85772108546076) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 12396716473473078722576) (lf 8486484157588052852788) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 2023603) (lf 1130480481410842632) (lf 2023603) (lf 2023603))) (node (node (lf 85772310036618) (lf 981883680853491723) (lf 891797394520850458) (lf 85772310036618)) (node (lf 1482905) (lf 1026938372986011734) (lf 1482905) (lf 1482905)) (node (lf 6107521051) (lf 9150611981338590085174) (lf 6107521051) (lf 6107521051)) (node (lf 3178761) (lf 1130500274633703462) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597603) (lf 3473729) (lf 7674539163777948139528) (lf 1597603)) (node (lf 11611185315) (lf 105562445430848) (lf 909823887658270768) (lf 11611185315)) (node (lf 1630279) (lf 900805695837372444) (lf 1630279) (lf 1630279)) (node (lf 129757741613220) (lf 8634112159970596012096) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 139275) (lf 3416479) (lf 7305604284502109274124) (lf 139275)) (node (lf 1351106279510458404) (lf 1035953267681312868) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15772246211) (lf 1026915281496997932) (lf 15772246211) (lf 15772246211)) (node (lf 62129856897103) (lf 8412724223781565628506) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10268876947) (lf 1008892084880637963) (lf 720658409657204758) (lf 10268876947)) (node (lf 1466419) (lf 963869286505037876) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 8634112153373526245428) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7986798679) (lf 1130496974353940492) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 98965107228724) (lf 104464342777888) (lf 88521223397525)) (node (lf 12685058205) (lf 1035953268822163556) (lf 12685058205) (lf 12685058205)) (node (lf 794653) (lf 105561572507706) (lf 794653) (lf 794653)) (node (lf 3326223) (lf 1130534359763107882) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10000375941) (lf 3244369) (lf 855775197792616456) (lf 10000375941)) (node (lf 56628540137507) (lf 109960223506504) (lf 1071967774740168778) (lf 56628540137507)) (node (lf 127008023044291) (lf 9150593952646429409308) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 8265123239698251857992) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 100065759780918) (lf 7453232280287582666764) (lf 1695889)) (node (lf 8707709976289488486564) (lf 1117019160485757030) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332327052) (lf 8855256909476329340980) (lf 129756332327052) (lf 129756332327052)) (node (lf 1080995317913796814) (lf 1053962168028708954) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 84023517546408279781031942) (lf 94561892663307) (lf 909809594007109654) (lf 84023517546408279781031942)) (node (lf 1387137825643986964) (lf 1116992773347541046) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1720468) (lf 7379562420672666271798) (lf 1720468) (lf 1720468)) (node (lf 2105595) (lf 1130500273559961622) (lf 2105595) (lf 2105595))) (node (node (lf 2080595991) (lf 1116992772206690358) (lf 855780697229885476) (lf 2080595991)) (node (lf 12953575585) (lf 8486276978811053899804) (lf 12953575585) (lf 12953575585)) (node (lf 123710025162959) (lf 1117012562409111610) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293467) (lf 1130512371275055172) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1188959098322862084) (lf 3375457) (lf 104462732165128) (lf 1188959098322862084)) (node (lf 11208532105) (lf 117656200593419) (lf 999907975236354118) (lf 11208532105)) (node (lf 48933166964745) (lf 8412535047308448284716) (lf 48933166964745) (lf 48933166964745)) (node (lf 1621361844068057160) (lf 9150611991234194735176) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 5436088337) (lf 123155503644683) (lf 7453376395475658784780) (lf 5436088337)) (node (lf 11745452199) (lf 131949851967499) (lf 11745452199) (lf 11745452199)) (node (lf 16040730831) (lf 8043681235024925491252) (lf 16040730831) (lf 16040730831)) (node (lf 141303419117745) (lf 9150621013826612281444) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10805780629) (lf 1080958477897957420) (lf 7453232287984164061210) (lf 10805780629)) (node (lf 12819292327) (lf 1035933477612863552) (lf 12819292327) (lf 12819292327)) (node (lf 999917328870719638) (lf 8412679167994082541622) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1157561459784024256) (lf 1130494776672829472) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 123705863938201) (lf 125351036928011) (lf 999903582021730342) (lf 123705863938201)) (node (lf 5570650179) (lf 8043600157037493141532) (lf 5570650179) (lf 5570650179)) (node (lf 141302345490641) (lf 1117021358502264890) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260715) (lf 1130534362313244752) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 8191020976244990836744) (lf 1204357)) (node (lf 11476983971) (lf 1035933476740448320) (lf 7674755355251759988778) (lf 11476983971)) (node (lf 15369543875) (lf 8265006121918684200988) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 8486484164185122619456) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887580933094851559428) (lf 3391859) (lf 6272559594774731063308) (lf 9887580933094851559428)) (node (lf 129204227498147) (lf 1026943869671735392) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362699792520) (lf 8412697176895033917484) (lf 114362699792520) (lf 114362699792520)) (node (lf 1941739) (lf 1008923972731666518) (lf 1941739) (lf 1941739))) (node (node (lf 10403094675) (lf 810733704162213916) (lf 909831588266197012) (lf 10403094675)) (node (lf 16174686383) (lf 900814493675225132) (lf 16174686383) (lf 16174686383)) (node (lf 123709085573321) (lf 981883683269722164) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 1130500272620437512) (lf 1859795) (lf 1859795))) (node (node (lf 119857170497674) (lf 1026919677798285323) (lf 8191291202118238208026) (lf 119857170497674)) (node (lf 2039961) (lf 117657945751638) (lf 2039961) (lf 2039961)) (node (lf 12765570287405265141786) (lf 8855491097756464660534) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293449) (lf 1130517866820010022) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 7231844327605877866504) (lf 1409359877)) (node (lf 125905692565667) (lf 981894679258415176) (lf 8191291214212866113584) (lf 125905692565667)) (node (lf 56630687899719) (lf 8486466129995403804700) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927751) (lf 9150639008433912496192) (lf 7449927751) (lf 7449927751))) (node (node (lf 647185) (lf 3441023) (lf 8191048000041778364428) (lf 647185)) (node (lf 97318390292645) (lf 1053967666459263076) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415693) (lf 1035922480751755308) (lf 14027415693) (lf 14027415693)) (node (lf 69826438324303) (lf 9150593986731289870426) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 86321931657349) (lf 1035913683047514123) (lf 7453250300183650320406) (lf 86321931657349)) (node (lf 3691405347) (lf 1035926880543096884) (lf 3691405347) (lf 3691405347)) (node (lf 5839151123) (lf 8855491096656953032756) (lf 5839151123) (lf 5839151123)) (node (lf 16712130775) (lf 1130514566540247052) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223348365) (lf 864791188308672523) (lf 7453376406470775062560) (lf 88521223348365)) (node (lf 105565935550638) (lf 1080990364607578214) (lf 105565935550638) (lf 105565935550638)) (node (lf 53332690034767) (lf 1026930672914726970) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277077) (lf 1130514568956166192) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 855777396815904776) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 1008923970718318603) (lf 1071978769856446558) (lf 10847144912193109417990)) (node (lf 8486466154191170060422) (lf 9150611967044938924060) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870067985174806694) (lf 8855419050058031251528) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695879) (lf 10201686074) (lf 765688908372852748) (lf 1695879)) (node (lf 8707709976289488437388) (lf 126452293746699) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6376005711) (lf 1035926877187293236) (lf 6376005711) (lf 6376005711)) (node (lf 1080995317645164718) (lf 8486529217773582450784) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 819738705199775878) (lf 981879282806915079) (lf 6272613645666841002010) (lf 819738705199775878)) (node (lf 12148056213) (lf 123155503644730) (lf 12148056213) (lf 12148056213)) (node (lf 1761367) (lf 8412580088802280210486) (lf 1761367) (lf 1761367)) (node (lf 2105533) (lf 1130517865746268182) (lf 2105533) (lf 2105533))) (node (node (lf 35736342749213) (lf 100064014286859) (lf 7453367401470543560740) (lf 35736342749213)) (node (lf 12953559217) (lf 7379508363183486566428) (lf 12953559217) (lf 12953559217)) (node (lf 123160269373646) (lf 1117015860944044090) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277089) (lf 1130534361507938372) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188989885118226438) (lf 3457381) (lf 7453367386077380771848) (lf 1188989885118226438)) (node (lf 1450149) (lf 1026940571136852058) (lf 999910174259609674) (lf 1450149)) (node (lf 44535120437257) (lf 1035922479140782124) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098538) (lf 1035937873914544200) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 11879456909) (lf 126454038577163) (lf 909804096448970764) (lf 11879456909)) (node (lf 16040452263) (lf 136348771008632) (lf 16040452263) (lf 16040452263)) (node (lf 14966972615) (lf 8633977045384704884788) (lf 14966972615) (lf 14966972615)) (node (lf 9445818464107209818288) (lf 1053967665586847844) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1269787) (lf 1116987274916986924) (lf 8781415875692177211418) (lf 1269787)) (node (lf 105015642742935) (lf 105563317846080) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 8265123229802647207990) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3219847) (lf 1130512368859136032) (lf 3219847) (lf 3219847))) (node (node (lf 123708011454617) (lf 128649974464519) (lf 7453376409769309945894) (lf 123708011454617)) (node (lf 14161584323) (lf 9150404801462079504412) (lf 14161584323) (lf 14161584323)) (node (lf 140752589668560) (lf 136347898544186) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391789) (lf 5534653800828964536328) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 855760904141242376) (lf 155653)) (node (lf 1008911880453062800) (lf 136348770959418) (lf 8781559997477323096102) (lf 1008911880453062800)) (node (lf 14161633475) (lf 981870486714007580) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 9150485886046581620800) (lf 1859683) (lf 1859683))) (node (node (lf 1138699) (lf 3359083) (lf 891787498916200456) (lf 1138699)) (node (lf 1400875) (lf 1053962168901124186) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 8412580083304722071596) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307900137643) (lf 1117002667207360584) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879587985) (lf 131951597019248) (lf 6493947549655459119124) (lf 11879587985)) (node (lf 35737416605713) (lf 963856092365504540) (lf 35737416605713) (lf 35737416605713)) (node (lf 62127843434569) (lf 8265105214304626065460) (lf 62127843434569) (lf 62127843434569)) (node (lf 811091) (lf 9150639029324633423974) (lf 811091) (lf 811091))) (node (node (lf 50031738724379) (lf 819754091852234763) (lf 104463940124698) (lf 50031738724379)) (node (lf 1581239) (lf 1035937875659374664) (lf 1581239) (lf 1581239)) (node (lf 1549291054346977352) (lf 8412724203990356328502) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293443) (lf 1130494776941264932) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3473723) (lf 7453160220494521352200) (lf 1335431)) (node (lf 8338730055520019054755) (lf 1080969471201902603) (lf 909831590145245232) (lf 8338730055520019054755)) (node (lf 15369576645) (lf 7896107269240841109532) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 9150593972437638709312) (lf 6778560549) (lf 6778560549))) (node (node (lf 95118293082253) (lf 3375481) (lf 7453160222693544607756) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 1080987063388209163) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12175256455500754599946) (lf 8486511174787770613804) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941733) (lf 8634112172065223917654) (lf 1941733) (lf 1941733))) (node (node (lf 14161207443) (lf 864776899422322716) (lf 909808494495481876) (lf 14161207443)) (node (lf 106114751766673) (lf 1053936881006100524) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079633) (lf 9150593965840568942644) (lf 16175079633) (lf 16175079633)) (node (lf 8523817079) (lf 137997836812296) (lf 8523817079) (lf 8523817079))) (node (node (lf 15944730714125) (lf 1053941277911760948) (lf 7453250305681208459296) (lf 15944730714125)) (node (lf 172627285327898) (lf 1117012564556841050) (lf 172627285327898) (lf 172627285327898)) (node (lf 1126021967331868874) (lf 963875879145439290) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293453) (lf 138001461362730) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 8191075019440519381000) (lf 4630618117)) (node (lf 15369412773) (lf 1035937874518523976) (lf 936857586895552582) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8486484144393913319452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029808136231) (lf 8265105225299742343240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385055) (lf 94567060045835) (lf 7453205258689818394636) (lf 385055)) (node (lf 103915460059277) (lf 1117018059967332363) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027366541) (lf 1080958477025542188) (lf 14027366541) (lf 14027366541)) (node (lf 132507192090855) (lf 1026940570264436826) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 12147990677) (lf 1116978477548142599) (lf 999903580947988502) (lf 12147990677)) (node (lf 12148170899) (lf 100065759150134) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 900819985864540214) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 138001461182484) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228692) (lf 1008906378532012043) (lf 909815091565248544) (lf 846764701413228692)) (node (lf 1581121) (lf 128653062029418) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 1008923970718318650) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 138001864179780) (lf 3277079) (lf 3277079)))) (node (node (node (lf 319495) (lf 3490139) (lf 7305703361494888349704) (lf 319495)) (node (lf 12282355879) (lf 1053959967663112203) (lf 8781541999571487998020) (lf 12282355879)) (node (lf 48933166964805) (lf 9150638988642703196188) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584145481) (lf 8634085142770878251080) (lf 7584145481) (lf 7584145481))) (node (node (lf 2214731789) (lf 109961363914763) (lf 891817189219811340) (lf 2214731789)) (node (lf 3154468903) (lf 1117021358502264843) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 7896071253637961613364) (lf 6375989319) (lf 6375989319)) (node (lf 62129856716849) (lf 1035951068054077536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 88520954929301) (lf 1026915279751708683) (lf 7674566195271317061658) (lf 88520954929301)) (node (lf 1396146124410372118) (lf 136349643374650) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 48934106488855) (lf 8043681236124437119030) (lf 48934106488855) (lf 48934106488855)) (node (lf 210015244697694) (lf 1130496975293464602) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 53330676293649) (lf 109960491499578) (lf 8781559996377811468324) (lf 53330676293649)) (node (lf 17248559265) (lf 8486313007608072929308) (lf 17248559265) (lf 17248559265)) (node (lf 6510338081) (lf 1117018059967332410) (lf 6510338081) (lf 6510338081)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 5534689829625983565832) (lf 286731)) (node (lf 2885984291) (lf 963875879145439243) (lf 104465013866538) (lf 2885984291)) (node (lf 11953940559313576148996) (lf 1053928081825677340) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504023779) (lf 8486466149786613104704) (lf 15504023779) (lf 15504023779))) (node (node (lf 614411) (lf 3539307) (lf 909801897425715208) (lf 614411)) (node (lf 58827831894059) (lf 1117012563684425818) (lf 58827831894059) (lf 58827831894059)) (node (lf 110514274869385) (lf 8043681230626878980140) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234498250) (lf 8855419057754612645974) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1204243) (lf 136349643530360) (lf 855771900062990356) (lf 1204243)) (node (lf 11216124826914795126800) (lf 1035913686403563548) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12396716465226540187664) (lf 963869284760207412) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056439) (lf 9150666053121420951658) (lf 2056439) (lf 2056439))) (node (node (lf 85232590831888008332066826) (lf 900818890849321012) (lf 7453367395972985421850) (lf 85232590831888008332066826)) (node (lf 2039991) (lf 109961364357192) (lf 2039991) (lf 2039991)) (node (lf 6376087627) (lf 8486529194683838267446) (lf 6376087627) (lf 6376087627)) (node (lf 3449251) (lf 1130514568150859812) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3375425) (lf 855768600722751496) (lf 1597579)) (node (lf 55528894341157) (lf 1116998270033264704) (lf 7453376415266868084784) (lf 55528894341157)) (node (lf 1613957) (lf 8486403079600620503068) (lf 1613957) (lf 1613957)) (node (lf 129757741858980) (lf 8855464081656258527296) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 11610988677) (lf 3539321) (lf 6272586616372495335436) (lf 11610988677)) (node (lf 26941055131661) (lf 1117015862219309152) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698537163) (lf 8634103141776224976940) (lf 14698537163) (lf 14698537163)) (node (lf 62129856929895) (lf 9150639020528540401750) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1220629) (lf 963856087935844363) (lf 7305604289999667413014) (lf 1220629)) (node (lf 16174686353) (lf 819754098428919860) (lf 16174686353) (lf 16174686353)) (node (lf 123709085524113) (lf 8855464075059188760628) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800679) (lf 1130491476795719692) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214830101) (lf 1116991672695062580) (lf 792721501253402656) (lf 2214830101)) (node (lf 12953559213) (lf 1080987066072694880) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956382669815962) (lf 1053947873035026490) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244303) (lf 1130517867088445482) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 7453223270889304653832) (lf 9463472261)) (node (lf 125905692565637) (lf 1080973871060746312) (lf 936859785918808138) (lf 125905692565637)) (node (lf 127007083520195) (lf 8412724189696705167388) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143297191) (lf 8855401035659521736776) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187979) (lf 94568201674796) (lf 6272640659568023879692) (lf 1187979)) (node (lf 103915460010125) (lf 1053968765970890854) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362766885004) (lf 8412535051706494795828) (lf 114362766885004) (lf 114362766885004)) (node (lf 132507192058031) (lf 1035947769519194202) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256632915856606773254) (lf 85770362912779) (lf 891795195497594902) (lf 10256632915856606773254)) (node (lf 1482805) (lf 1026920780799967286) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 1053942375476838454) (lf 14698569923) (lf 14698569923)) (node (lf 17181909238) (lf 1130491477466808342) (lf 17181909238) (lf 17181909238))) (node (node (lf 2214846491) (lf 1035927979182309430) (lf 7453232293481722200100) (lf 2214846491)) (node (lf 175926222913568) (lf 7379472334386467536924) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 1026940568519524410) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195163) (lf 16845881432) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1368199) (lf 3277151) (lf 891817188951375880) (lf 1368199)) (node (lf 8486322024707295297670) (lf 1117010363385823243) (lf 8191264204709729747014) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 8043591158634331406380) (lf 5436416071) (lf 5436416071)) (node (lf 8121000009) (lf 8486529204579442917448) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288473609) (lf 119856968712203) (lf 1071961174314958860) (lf 3288473609)) (node (lf 11879702695) (lf 1117024657037197323) (lf 11879702695) (lf 11879702695)) (node (lf 14027448523) (lf 8633941016587685855284) (lf 14027448523) (lf 14027448523)) (node (lf 141303419363505) (lf 1117015861346893920) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10805780631) (lf 1053936877918584843) (lf 7305649328194964455450) (lf 10805780631)) (node (lf 1396180759362191382) (lf 981890282084319296) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122609976631495) (lf 9150485880549023481910) (lf 122609976631495) (lf 122609976631495)) (node (lf 17248952545) (lf 1130514567479771162) (lf 17248952545) (lf 17248952545))) (node (node (lf 10625756967207516225552) (lf 119856096297018) (lf 891817190964641830) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 810733703289798684) (lf 4765294659) (lf 4765294659)) (node (lf 6510288929) (lf 1117019159478976570) (lf 6510288929) (lf 6510288929)) (node (lf 3162411) (lf 1130534361910591562) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522869) (lf 7453151213295266594824) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 1008911876090232843) (lf 7453376411968333201450) (lf 11476967587)) (node (lf 13490495683) (lf 7379562406379015110684) (lf 13490495683) (lf 13490495683)) (node (lf 15772475619) (lf 963875881829974080) (lf 15772475619) (lf 15772475619))) (node (node (lf 1663115) (lf 3342703) (lf 999873890375893000) (lf 1663115)) (node (lf 90068884532267570048622602) (lf 1026943867054456839) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 936859236700815496) (lf 8265105209906579554348) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9224444022773874507946) (lf 8486511197877514797142) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1812127763) (lf 774704900767711243) (lf 7453250299084138692628) (lf 1812127763)) (node (lf 11879702701) (lf 810742501127651372) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 8634058110177997701172) (lf 14027448521) (lf 14027448521)) (node (lf 2056419) (lf 1130488177992351752) (lf 2056419) (lf 2056419))) (node (node (lf 981870491076804746) (lf 981883684142137396) (lf 7674755346455666966554) (lf 981870491076804746)) (node (lf 2039989) (lf 1035945572240769110) (lf 2039989) (lf 2039989)) (node (lf 52232909905947) (lf 1026920779055136822) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 138001461329958) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3522881) (lf 693629115311538184) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 963880277192015879) (lf 8191264192615101841456) (lf 12148056227)) (node (lf 47833655337027) (lf 8043744272225569259548) (lf 47833655337027) (lf 47833655337027)) (node (lf 1892455) (lf 8855473088855513284672) (lf 1892455) (lf 1892455))) (node (node (lf 139271) (lf 3359103) (lf 7453178237092054122508) (lf 139271)) (node (lf 1351106279510458380) (lf 1035953265466703883) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15772377291) (lf 8634112148975479734316) (lf 15772377291) (lf 15772377291)) (node (lf 69826572574799) (lf 8486511200076538052698) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516339626131) (lf 1008892087766876188) (lf 7453223278585886048278) (lf 99516339626131)) (node (lf 3691421747) (lf 981883685014552628) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 8855473082258443518004) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 1130500272888872972) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 98964502642699) (lf 999903581619077152) (lf 88521223397517)) (node (lf 12684992669) (lf 1080989265095950436) (lf 12684992669) (lf 12684992669)) (node (lf 191321466421276) (lf 963880277192015930) (lf 191321466421276) (lf 191321466421276)) (node (lf 3178773) (lf 138001461411888) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3342673) (lf 7305658325498614562824) (lf 11074117765)) (node (lf 56628540203047) (lf 981902375571374166) (lf 114361960693840) (lf 56628540203047)) (node (lf 127008023109831) (lf 1008892086894460956) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071983720075411622) (lf 8412697192288196706376) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 100065759117323) (lf 855777397084340236) (lf 1433739)) (node (lf 8707655931444491223180) (lf 1117019159478976523) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 900818886352912436) (lf 1695823) (lf 1695823)) (node (lf 1080995317913796782) (lf 9150666044325327929434) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 864785695783780396) (lf 8781559988681230073878) (lf 118207768879251)) (node (lf 169328347742228) (lf 109961363914810) (lf 169328347742228) (lf 169328347742228)) (node (lf 14094467220) (lf 7896071254737473241142) (lf 14094467220) (lf 14094467220)) (node (lf 2056429) (lf 138001461198870) (lf 2056429) (lf 2056429))) (node (node (lf 6375596059) (lf 1116992771199516683) (lf 7453277329477995986980) (lf 6375596059)) (node (lf 17248559295) (lf 9150359765465805717532) (lf 17248559295) (lf 17248559295)) (node (lf 122610245099727) (lf 119855223881786) (lf 122610245099727) (lf 122610245099727)) (node (lf 3178785) (lf 1130517868833275972) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 999903580008464392) (lf 9740205138888510980100)) (node (lf 1450151) (lf 1008926169741606919) (lf 1071965570348023878) (lf 1450151)) (node (lf 4899528713) (lf 8633895976193365557292) (lf 4899528713) (lf 4899528713)) (node (lf 1925227) (lf 1026930674659786824) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 125354526933003) (lf 891789697939456012) (lf 5436219409)) (node (lf 12819226795) (lf 131950724497520) (lf 12819226795) (lf 12819226795)) (node (lf 13893198023) (lf 8265042163909842763828) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011731837136) (lf 1035953267077333092) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 10268876937) (lf 1116987273641295879) (lf 855777398023864346) (lf 10268876937)) (node (lf 12819292311) (lf 1053947876122378304) (lf 12819292311) (lf 12819292311)) (node (lf 1108007568553951382) (lf 8486466144289054965814) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162371) (lf 1130496975696117792) (lf 3162371) (lf 3162371))) (node (node (lf 106113677893777) (lf 125353654517818) (lf 1071961176059789350) (lf 106113677893777)) (node (lf 6644392003) (lf 8264961085922410414108) (lf 6644392003) (lf 6644392003)) (node (lf 123710025113761) (lf 128651317035066) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309867) (lf 138003608223832) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 5682272789415183171592) (lf 1335429)) (node (lf 12013854883) (lf 1053947874981527616) (lf 909820589123387434) (lf 12013854883)) (node (lf 15369543875) (lf 8412580074508629049372) (lf 15369543875) (lf 15369543875)) (node (lf 15772442787) (lf 8855419045659984740416) (lf 15772442787) (lf 15772442787))) (node (node (lf 9887652990688889487364) (lf 3424627) (lf 855765302456254476) (lf 9887652990688889487364)) (node (lf 129204361715875) (lf 1035951068658057312) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362699776136) (lf 8486484153190006341676) (lf 114362699776136) (lf 114362699776136)) (node (lf 15906726061) (lf 8486529212276024311894) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 819740903148535836) (lf 7453367392674450538516) (lf 12013707411)) (node (lf 132504104607919) (lf 963864888458526764) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 8412724202890844700724) (lf 132506252353743) (lf 132506252353743)) (node (lf 1859763) (lf 138001461084168) (lf 1859763) (lf 1859763))) (node (node (lf 1286173) (lf 1026919680415924276) (lf 8781650062872800903194) (lf 1286173)) (node (lf 1116998272919437464) (lf 1008926173499752538) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 122610245066955) (lf 9150639002936354357302) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 137999850078246) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 7305631303900850290696) (lf 2483101701)) (node (lf 12148121765) (lf 1008916276754251848) (lf 891820491110137924) (lf 12148121765)) (node (lf 47834057990211) (lf 8855401011470265925660) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449927719) (lf 9150666030031676768320) (lf 7449927719) (lf 7449927719))) (node (node (lf 253963) (lf 3473791) (lf 8781343810401557757964) (lf 253963)) (node (lf 103915728511147) (lf 1080989262411497479) (lf 103915728511147) (lf 103915728511147)) (node (lf 15906463941) (lf 8855491092258906521644) (lf 15906463941) (lf 15906463941)) (node (lf 69826438324271) (lf 1008926171754922074) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10537345173) (lf 1035913685531148316) (lf 7453277321781414592534) (lf 10537345173)) (node (lf 3691405331) (lf 1053941279052611636) (lf 3691405331) (lf 3691405331)) (node (lf 6107586627) (lf 9150639001836842729524) (lf 6107586627) (lf 6107586627)) (node (lf 16712130743) (lf 1130517865075179532) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638229) (lf 900819990092513334) (lf 7674737335355692335136) (lf 103914654638229)) (node (lf 12886466742) (lf 1117019161626607718) (lf 12886466742) (lf 12886466742)) (node (lf 69825498701915) (lf 1080973869248479290) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326229) (lf 1130517867491098672) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 7305676339897124077576) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 1026938369496236043) (lf 7453376426261984362564) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 1026906485403975708) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584145509) (lf 9150566955237920948296) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695919) (lf 105563317919808) (lf 8781415867995595816972) (lf 1695919)) (node (lf 1433647) (lf 126453166358630) (lf 1433647) (lf 1433647)) (node (lf 7449747535) (lf 1080962874132086836) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 8855464099248444571744) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963853893275631750) (lf 981879282806915083) (lf 6493974574551758274586) (lf 963853893275631750)) (node (lf 846776247694688404) (lf 125354526933050) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 48934106587159) (lf 8633941017687197483062) (lf 48934106587159) (lf 48934106587159)) (node (lf 1941693) (lf 1130525562327777302) (lf 1941693) (lf 1941693))) (node (node (lf 53328528793629) (lf 105557411708939) (lf 7453376408669798318116) (lf 53328528793629)) (node (lf 12953559201) (lf 7896017197248293535772) (lf 12953559201) (lf 12953559201)) (node (lf 123160269340878) (lf 123153758814266) (lf 123160269340878) (lf 123160269340878)) (node (lf 3195173) (lf 1130514570432561222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13490004101) (lf 3539301) (lf 7674728314962298044424) (lf 13490004101)) (node (lf 11879620745) (lf 1035947770123173978) (lf 1071967769371279434) (lf 11879620745)) (node (lf 5973286981) (lf 1053936877918699564) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545428901930) (lf 8855491107652069310536) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14026940557) (lf 128653062103146) (lf 1071933684510818316) (lf 14026940557)) (node (lf 16040583343) (lf 810733705034629148) (lf 16040583343) (lf 16040583343)) (node (lf 16040714439) (lf 8855337974269622157364) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011731607728) (lf 9150666049822886068324) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 32437673631771) (lf 94566456066055) (lf 855780696558796826) (lf 32437673631771)) (node (lf 9076653868811560468630) (lf 963880281621315656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287348809) (lf 8412697182392592056374) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227907) (lf 1130514567882424352) (lf 3227907) (lf 3227907))) (node (node (lf 123708011454609) (lf 128649974464523) (lf 891803991590617126) (lf 123708011454609)) (node (lf 15235326147) (lf 819740902544556060) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 7896107289032050409536) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440941) (lf 5682227753418909384712) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 7305541231908302716936) (lf 286725)) (node (lf 1008911880453030032) (lf 8456192011) (lf 855780697632538666) (lf 1008911880453030032)) (node (lf 15235375299) (lf 1008892084880883740) (lf 15235375299) (lf 15235375299)) (node (lf 6913040483) (lf 900825487046672448) (lf 6913040483) (lf 6913040483))) (node (node (lf 106507) (lf 3391851) (lf 8191246156226359771144) (lf 106507)) (node (lf 32438747504683) (lf 1080983764853276683) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436416009) (lf 8633941012189639344172) (lf 5436416009) (lf 5436416009)) (node (lf 131407411962027) (lf 8265123247394833252438) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 14027071633) (lf 136349643374599) (lf 855768601528057876) (lf 14027071633)) (node (lf 62126769446957) (lf 981870490875019292) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192783) (lf 8412679166894570913844) (lf 62128917192783) (lf 62128917192783)) (node (lf 811059) (lf 9150666050922397696102) (lf 811059) (lf 811059))) (node (node (lf 50031738740763) (lf 98959939239947) (lf 999903581216423962) (lf 50031738740763)) (node (lf 12953510041) (lf 1053952274168889416) (lf 12953510041) (lf 12953510041)) (node (lf 1549304248956297302) (lf 8855446061760190873654) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3318163) (lf 1130496975964553252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3506491) (lf 675614716802023432) (lf 1597575)) (node (lf 1351717) (lf 1080969473014235200) (lf 104465416519728) (lf 1351717)) (node (lf 13490495621) (lf 8043681221830785957916) (lf 13490495621) (lf 13490495621)) (node (lf 1603336999258325028) (lf 1008911878103760960) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 10537279629) (lf 3408249) (lf 675616915825278988) (lf 10537279629)) (node (lf 1053937981793255562) (lf 1080987065200279648) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12175328513094792527882) (lf 8855446056262632734764) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906676909) (lf 8855473100950141190230) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013756563) (lf 864776894657298443) (lf 8191264177221939052564) (lf 12013756563)) (node (lf 132504104607917) (lf 1080958478770372652) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206673) (lf 1008905281033994292) (lf 15101206673) (lf 15101206673)) (node (lf 8121147495) (lf 1130525561388253192) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378261) (lf 1053941278180196404) (lf 8781415878990712094752) (lf 1946378261)) (node (lf 1414162721943142426) (lf 119856969007194) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126021967331868826) (lf 981890277923356730) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 1130511270018580522) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 6272631650169745866760) (lf 2483200005)) (node (lf 15369281669) (lf 1035937872303685643) (lf 108864402554950) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8855419025868775440412) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526599) (lf 8412679177889687191624) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 85772108619804) (lf 720652912099065868) (lf 647199)) (node (lf 97318390243469) (lf 1117018061242564708) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513037) (lf 1116987274044571692) (lf 15906513037) (lf 15906513037)) (node (lf 132507192090831) (lf 8634112174264247173210) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12147925125) (lf 1116978478555529244) (lf 7305793441184017317910) (lf 12147925125)) (node (lf 12282388643) (lf 900819991233364022) (lf 12282388643) (lf 12282388643)) (node (lf 14698602707) (lf 981884780365168694) (lf 14698602707) (lf 14698602707)) (node (lf 8121147481) (lf 1130514567077117972) (lf 8121147481) (lf 8121147481))) (node (node (lf 846764701413228684) (lf 1026920779659116598) (lf 8191264183819008819232) (lf 846764701413228684)) (node (lf 21475369008) (lf 1117024659184746608) (lf 21475369008) (lf 21475369008)) (node (lf 69825364451407) (lf 1035945568885194810) (lf 69825364451407) (lf 69825364451407)) (node (lf 3293463) (lf 138001998397510) (lf 3293463) (lf 3293463)))) (node (node (node (lf 581639) (lf 3178845) (lf 7453277314084833198088) (lf 581639)) (node (lf 15503581351) (lf 1080981567373705302) (lf 936856480538820676) (lf 15503581351)) (node (lf 4899528773) (lf 9150666010240467468316) (lf 4899528773) (lf 4899528773)) (node (lf 8121016393) (lf 8855446071655795523656) (lf 8121016393) (lf 8121016393))) (node (node (lf 3288473613) (lf 109961364463688) (lf 909831587729326092) (lf 3288473613)) (node (lf 7449468971) (lf 1117021359777448042) (lf 7449468971) (lf 7449468971)) (node (lf 7449731143) (lf 8043645206227906461748) (lf 7449731143) (lf 7449731143)) (node (lf 7583965233) (lf 8855491120846208843872) (lf 7583965233) (lf 7583965233))) (node (node (lf 84122774184073) (lf 1026915282369413164) (lf 720660608680460314) (lf 84122774184073)) (node (lf 1396180759362289702) (lf 10201579578) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 52232641470487) (lf 8265042165009354391606) (lf 52232641470487) (lf 52232641470487)) (node (lf 210015244632158) (lf 1130500273828397082) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10625612834976808796176) (lf 117656804573242) (lf 7453250308979743342630) (lf 10625612834976808796176)) (node (lf 141300197630113) (lf 8633886960198017777692) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690018385) (lf 125352782102586) (lf 53332690018385) (lf 53332690018385)) (node (lf 3260711) (lf 1130517869235929162) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 286739) (lf 3391797) (lf 5903624711100845686792) (lf 286739)) (node (lf 2886000675) (lf 963875882702389312) (lf 999903582290165802) (lf 2886000675)) (node (lf 11953940559313576148996) (lf 1080949679992553500) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15772459235) (lf 8634040102376557953088) (lf 15772459235) (lf 15772459235))) (node (node (lf 1155211) (lf 3244399) (lf 8191264170624869285896) (lf 1155211)) (node (lf 58827831861283) (lf 119855828156506) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912455614601) (lf 8265042159511796252716) (lf 114912455614601) (lf 114912455614601)) (node (lf 9224444023324234498218) (lf 9150566962934502342742) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1543675923) (lf 10201653374) (lf 7453205263087864905748) (lf 1543675923)) (node (lf 91882494649641645491191824) (lf 1080949682677350428) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12396716473473078771728) (lf 8265123228703135580212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023651) (lf 1117021358905032810) (lf 2023651) (lf 2023651))) (node (node (lf 85232590957989897477251082) (lf 963869285364187188) (lf 7453376403172240179226) (lf 85232590957989897477251082)) (node (lf 16711606425) (lf 981902376712224854) (lf 16711606425) (lf 16711606425)) (node (lf 6376087579) (lf 8634103147273783115830) (lf 6376087579) (lf 6376087579)) (node (lf 3547567) (lf 1130534359360454692) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335443) (lf 3408193) (lf 7305604282303086018568) (lf 1335443)) (node (lf 55528894275589) (lf 105562176995392) (lf 891809489148756016) (lf 55528894275589)) (node (lf 15369543813) (lf 8855337961075482624028) (lf 15369543813) (lf 15369543813)) (node (lf 125909249589412) (lf 9150611986836148224064) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 11611119757) (lf 3187075) (lf 6493947545257412608012) (lf 11611119757)) (node (lf 24741897609229) (lf 123154363039840) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772278987) (lf 8855464070661142249516) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574827) (lf 9150666042126304673878) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10182836931262867980292) (lf 981870486713761803) (lf 7453178242589612261398) (lf 10182836931262867980292)) (node (lf 132504104607889) (lf 98966247522356) (lf 132504104607889) (lf 132504104607889)) (node (lf 132505178546321) (lf 9150611980239078457396) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523800663) (lf 1130493675819008012) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214830093) (lf 1116991671687872523) (lf 909831589071503392) (lf 2214830093)) (node (lf 12953559197) (lf 1117015863091724384) (lf 12953559197) (lf 12953559197)) (node (lf 794715) (lf 1080969471201902650) (lf 794715) (lf 794715)) (node (lf 3260687) (lf 138000118513706) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 738665111585325064) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 1117002667811340360) (lf 111063425810506) (lf 8412526040113556504708)) (node (lf 127007486189767) (lf 8486511165991677591580) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 9150548940839411433544) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187975) (lf 98966248153140) (lf 855775198061051916) (lf 1187975)) (node (lf 130303739076749) (lf 1080990363466727526) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756332376204) (lf 8486322028001467220020) (lf 129756332376204) (lf 129756332376204)) (node (lf 131407411994831) (lf 8855491117547673960538) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10256777031044682629126) (lf 810742494416699403) (lf 8191246163922941165590) (lf 10256777031044682629126)) (node (lf 169328347856932) (lf 1035927980054724662) (lf 169328347856932) (lf 169328347856932)) (node (lf 14698569875) (lf 1080963973643714614) (lf 14698569875) (lf 14698569875)) (node (lf 2056427) (lf 1130494776001740822) (lf 2056427) (lf 2056427))) (node (node (lf 2214846487) (lf 1053942375476805643) (lf 855777398694952996) (lf 2214846487)) (node (lf 12953575613) (lf 8043555121041219354652) (lf 12953575613) (lf 12953575613)) (node (lf 123710025195735) (lf 1035947767908483130) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244315) (lf 138003609010270) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1630343) (lf 3318163) (lf 909831587460890632) (lf 1630343)) (node (lf 11879637157) (lf 1117010364661170262) (lf 936857580050448454) (lf 11879637157)) (node (lf 44535120453641) (lf 8412526040109193527340) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121098313) (lf 8634103157169387765832) (lf 8121098313) (lf 8121098313))) (node (node (lf 5435957257) (lf 119856969113690) (lf 7305793435686459179020) (lf 5435957257)) (node (lf 12819243183) (lf 1117024658312331376) (lf 12819243183) (lf 12819243183)) (node (lf 14027448519) (lf 9150449850652492824628) (lf 14027448519) (lf 14027448519)) (node (lf 132507191877809) (lf 8634112179761805312100) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10268893321) (lf 1053936880133685292) (lf 7453223280784909303834) (lf 10268893321)) (node (lf 12819292339) (lf 1008911879848591424) (lf 12819292339) (lf 12819292339)) (node (lf 122609976533143) (lf 900819989488533558) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248952513) (lf 1130517866014703642) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223381137) (lf 123151745236999) (lf 909831589474156582) (lf 88521223381137)) (node (lf 5033730115) (lf 819740897981153308) (lf 5033730115) (lf 5033730115)) (node (lf 53332287299617) (lf 126452293746746) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195179) (lf 138002668650576) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 7674512142180183867400) (lf 1106053)) (node (lf 12013838499) (lf 1026926274868150283) (lf 891806190613872682) (lf 12013838499)) (node (lf 125907571876035) (lf 7896071240443822080028) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 8265123235300205346880) (lf 15504007363) (lf 15504007363))) (node (node (lf 1155085) (lf 3482023) (lf 1071931485487562760) (lf 1155085)) (node (lf 90068884532267569981440010) (lf 1026943869403299936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 936859236700815496) (lf 8486466138791496826924) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175177963) (lf 8634085150467459645526) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570224147) (lf 810733703893778460) (lf 7453277320681902964756) (lf 5570224147)) (node (lf 106114751783085) (lf 94568201011244) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101206735) (lf 8855419039062914973748) (lf 15101206735) (lf 15101206735)) (node (lf 2056403) (lf 1130491476527284232) (lf 2056403) (lf 2056403))) (node (node (lf 119857237680266) (lf 1008905281906409524) (lf 909811793030365210) (lf 119857237680266)) (node (lf 1581209) (lf 1080981568514555990) (lf 1581209) (lf 1581209)) (node (lf 52232909840411) (lf 8855473083357955145782) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 1130512369261789222) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8191047997842755108872) (lf 1089541)) (node (lf 15369281699) (lf 963880280480464968) (lf 8781560002974881234992) (lf 15369281699)) (node (lf 47834058006599) (lf 8265105201110486532124) (lf 47834058006599) (lf 47834058006599)) (node (lf 6913024071) (lf 9150620994035402981440) (lf 6913024071) (lf 6913024071))) (node (node (lf 253969) (lf 3383707) (lf 7674539165976971395084) (lf 253969)) (node (lf 1351104630041640972) (lf 1035953267949748324) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478159274122) (lf 8855473077860397006892) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826572574767) (lf 8634085152666482901082) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10537312403) (lf 1026906483658555403) (lf 7305658333195195957270) (lf 10537312403)) (node (lf 3959857203) (lf 1008905282778824756) (lf 3959857203) (lf 3959857203)) (node (lf 6107619411) (lf 9150620987438333214772) (lf 6107619411) (lf 6107619411)) (node (lf 7986667575) (lf 138001461116940) (lf 7986667575) (lf 7986667575))) (node (node (lf 86322065875085) (lf 100064618299446) (lf 7305793446681575456800) (lf 86322065875085)) (node (lf 864795044384964764) (lf 1117018062114979940) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1826911) (lf 981894675969933370) (lf 1826911) (lf 1826911)) (node (lf 3195157) (lf 1130511270421233712) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 7453232278088559411208) (lf 13221601413)) (node (lf 10846928735012479320070) (lf 981902372551442443) (lf 999913479236993104) (lf 10846928735012479320070)) (node (lf 7896134315035445444742) (lf 8486529180390187106332) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1108012517094375590) (lf 8486484168583169130568) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 100065759813686) (lf 7305676342096147333132) (lf 1695883)) (node (lf 8707709976289488486540) (lf 1117019160754192486) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465227) (lf 1008905279020417076) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 1080983765792981082) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118209782161559) (lf 900814492534374444) (lf 936831191771381782) (lf 118209782161559)) (node (lf 12148170901) (lf 117657945423930) (lf 12148170901) (lf 12148170901)) (node (lf 14094467220) (lf 8043645207327418089526) (lf 14094467220) (lf 14094467220)) (node (lf 2056381) (lf 1130512368188047382) (lf 2056381) (lf 2056381))) (node (node (lf 6375596055) (lf 1116992772475125814) (lf 909831589339938852) (lf 6375596055)) (node (lf 106115691323553) (lf 6715425576528734748700) (lf 106115691323553) (lf 106115691323553)) (node (lf 1008928926708973774) (lf 1026943867054456890) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3211553) (lf 138001863344196) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 1071961174046523400) (lf 9740205138888510980100)) (node (lf 11879637129) (lf 1008926172627337306) (lf 936859779073704010) (lf 11879637129)) (node (lf 48933703852101) (lf 900814488306401324) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 8855473093253559795784) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9731940489) (lf 125354527252580) (lf 8781541968785162420236) (lf 9731940489)) (node (lf 16040452267) (lf 136348502573176) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 8412616116499787612212) (lf 14966972619) (lf 14966972619)) (node (lf 1153054011731837104) (lf 8855491123045232099428) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805780617) (lf 1116987274648551468) (lf 7305676349792728727578) (lf 10805780617)) (node (lf 16577454263) (lf 1080969473886650432) (lf 16577454263) (lf 16577454263)) (node (lf 1108003719927611542) (lf 8855401025763917086774) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3187075) (lf 1130500274231050272) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454621) (lf 126450682773515) (lf 7305793449980110340134) (lf 123708011454621)) (node (lf 13356277955) (lf 8412535038512355262492) (lf 13356277955) (lf 13356277955)) (node (lf 141302345490593) (lf 1117024657037197370) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326251) (lf 138004682096728) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 6051207670890045292552) (lf 1597573)) (node (lf 15235080355) (lf 1053947873035026443) (lf 8191264189316566958122) (lf 15235080355)) (node (lf 1646789) (lf 8486367050803601473564) (lf 1646789) (lf 1646789)) (node (lf 8634112179769926238370) (lf 9150566950839874437184) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887652997286160605194) (lf 3506547) (lf 7453151215494289850380) (lf 9887652997286160605194)) (node (lf 783720904639398026) (lf 1035951066443415563) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1663051) (lf 8634058105779951190060) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 8855464093750886432854) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 85770967138332) (lf 7453376399873705295892) (lf 14161191059)) (node (lf 12953460909) (lf 981879286968041516) (lf 12953460909) (lf 12953460909)) (node (lf 15101206729) (lf 8486511179185817124916) (lf 15101206729) (lf 15101206729)) (node (lf 1728691) (lf 1130512367248523272) (lf 1728691) (lf 1728691))) (node (node (lf 18143888236565) (lf 1035926879402246196) (lf 7453223284083444187168) (lf 18143888236565)) (node (lf 32439015923739) (lf 1026940572009267290) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610245066907) (lf 9150666024534118629430) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 1130525563401519142) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 7453205256490795139080) (lf 4630585349)) (node (lf 11611185285) (lf 1008916277022687304) (lf 909834889619652676) (lf 11611185285)) (node (lf 56630151012419) (lf 9150548916650155622428) (lf 56630151012419) (lf 56630151012419)) (node (lf 7986798663) (lf 1080969472141819968) (lf 7986798663) (lf 7986798663))) (node (node (lf 385035) (lf 3506559) (lf 6272613637970259607564) (lf 385035)) (node (lf 97318390292621) (lf 1080989262411497483) (lf 97318390292621) (lf 97318390292621)) (node (lf 13624713357) (lf 9150638997438796218412) (lf 13624713357) (lf 13624713357)) (node (lf 69826438291535) (lf 8486529214475047567450) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10268876933) (lf 1053928081825431563) (lf 891817189890899990) (lf 10268876933)) (node (lf 3959840787) (lf 1080962876816883764) (lf 3959840787) (lf 3959840787)) (node (lf 1761491) (lf 9150666023434607001652) (lf 1761491) (lf 1761491)) (node (lf 16577781975) (lf 1130525561656688652) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914654638221) (lf 963870381587218443) (lf 891800693055733792) (lf 103914654638221)) (node (lf 12886466734) (lf 126454038773862) (lf 12886466734) (lf 12886466734)) (node (lf 69825498701911) (lf 1117002666804314170) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162391) (lf 138000521166896) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3178841) (lf 7453250292487068925960) (lf 1105927)) (node (lf 11745419427) (lf 1035945568885194759) (lf 7674737355146901635140) (lf 11745419427)) (node (lf 8486466157489704943750) (lf 8855473069064303984668) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121016421) (lf 981894678385999944) (lf 8121016421) (lf 8121016421))) (node (node (lf 927837190414745734) (lf 105563317338123) (lf 855780695619272716) (lf 927837190414745734)) (node (lf 3288719403) (lf 1080992560946429959) (lf 3288719403) (lf 3288719403)) (node (lf 5302214727) (lf 1116991671687921716) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 9150612004428334268512) (lf 1974385) (lf 1974385))) (node (node (lf 7896026202252887867526) (lf 981879286095626284) (lf 855771900465643546) (lf 7896026202252887867526)) (node (lf 1499191) (lf 126454038577210) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 9150449851752004452406) (lf 52232775721031) (lf 52232775721031)) (node (lf 140754267504828) (lf 1130534358420930582) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 53330676293663) (lf 105562444922938) (lf 891802892078989348) (lf 53330676293663)) (node (lf 106115557105825) (lf 8043591149838238384156) (lf 106115557105825) (lf 106115557105825)) (node (lf 122610177982670) (lf 1035953265466703930) (lf 122610177982670) (lf 122610177982670)) (node (lf 3227941) (lf 1130517868967493702) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490069641) (lf 3228009) (lf 882780299661443080) (lf 13490069641)) (node (lf 1351817) (lf 1035947767908483083) (lf 1351817) (lf 1351817)) (node (lf 48933166948361) (lf 1116987273641410604) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630361895557480490) (lf 9150639012831959007304) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10805715081) (lf 128653062135914) (lf 7453160227091591118868) (lf 10805715081)) (node (lf 1450033) (lf 85772107989020) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9150485879449511854132) (lf 16040845519) (lf 16040845519)) (node (lf 1153054011597390000) (lf 1080989263351119972) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 50029859676187) (lf 94566456066059) (lf 7453277323980437848090) (lf 50029859676187)) (node (lf 12953510069) (lf 981894680130830408) (lf 12953510069) (lf 12953510069)) (node (lf 66526963769431) (lf 8855419040162426601526) (lf 66526963769431) (lf 66526963769431)) (node (lf 3252619) (lf 1130517866417356832) (lf 3252619) (lf 3252619))) (node (node (lf 864779649611399312) (lf 131948912001035) (lf 7674755353052736733222) (lf 864779649611399312)) (node (lf 13624729795) (lf 864776894657544220) (lf 13624729795) (lf 13624729795)) (node (lf 140752589668512) (lf 8043681241621995257920) (lf 140752589668512) (lf 140752589668512)) (node (lf 3457325) (lf 5903588682303826657288) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3260721) (lf 7453115184498247565320) (lf 548869)) (node (lf 1335331) (lf 900825487650652224) (lf 7453277332776530870314) (lf 1335331)) (node (lf 8338874188302428700867) (lf 1026906483658801180) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181475939) (lf 8265105220901695832128) (lf 7181475939) (lf 7181475939))) (node (node (lf 221195) (lf 3441003) (lf 8781541966586139164680) (lf 221195)) (node (lf 58827831877675) (lf 1080983766665396314) (lf 58827831877675) (lf 58827831877675)) (node (lf 5973286921) (lf 9150449846254446313516) (lf 5973286921) (lf 5973286921)) (node (lf 131407411765419) (lf 8412697199984778100822) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14027202705) (lf 136349643497592) (lf 7453178241490100633620) (lf 14027202705)) (node (lf 62126769446929) (lf 1008892088639291420) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716473473078771784) (lf 8486466143189543338036) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 679987) (lf 1080990362862747750) (lf 679987) (lf 679987))) (node (node (lf 50031738707987) (lf 864790088797028363) (lf 1071961175254482970) (lf 50031738707987)) (node (lf 16711688375) (lf 1080973871933161544) (lf 16711688375) (lf 16711688375)) (node (lf 1794139) (lf 9150593966940080570422) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 1130500274499485732) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3522875) (lf 8191029983444245594120) (lf 1204363)) (node (lf 29140078338083) (lf 1116998269764829248) (lf 999903582692818992) (lf 29140078338083)) (node (lf 125907571875973) (lf 8265042150715703230492) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 8486529200181396406336) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 11611021453) (lf 3424633) (lf 6051225687487578062860) (lf 11611021453)) (node (lf 1417261) (lf 1117015861950873696) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063694858) (lf 9150593961442522431532) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1941677) (lf 9150621006130030886998) (lf 1941677) (lf 1941677))) (node (node (lf 14161240211) (lf 900805696709787676) (lf 8781559987581718446100) (lf 14161240211)) (node (lf 132503030833297) (lf 1116987275789402156) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948497) (lf 8486529193584326639668) (lf 16174948497) (lf 16174948497)) (node (lf 8121147479) (lf 1130534357481406472) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946378253) (lf 1080962874132037643) (lf 7453277327278972731424) (lf 1946378253)) (node (lf 1414162721943142426) (lf 1026943870544150624) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1126021967331803290) (lf 1008911876090232890) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3162383) (lf 1130512369530224682) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 855774098280972296) (lf 4630683653)) (node (lf 99517413499013) (lf 1035937874786959432) (lf 999907981678854214) (lf 99517413499013)) (node (lf 98531217821735768226848774) (lf 9150566931048665137180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 127008828350631) (lf 8486466154184659615816) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 85772108652572) (lf 855774098549407756) (lf 647215)) (node (lf 103915728511117) (lf 125353386295396) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906414733) (lf 8043600170231632674868) (lf 15906414733) (lf 15906414733)) (node (lf 132507192090799) (lf 8855473103149164445786) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 6641530511650192507012) (lf 1116978477548142603) (lf 7453367393773962166294) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 981884784526180406) (lf 12282388627) (lf 12282388627)) (node (lf 14430134467) (lf 1008906378532044854) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161176) (lf 1130534358286712852) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 846763051944411276) (lf 1026920777309929483) (lf 8781559994178788212768) (lf 846763051944411276)) (node (lf 21475368992) (lf 131951596912752) (lf 21475368992) (lf 21475368992)) (node (lf 69825364418639) (lf 1117010363385823290) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326231) (lf 138002266832970) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1122439) (lf 3293533) (lf 792708307113869320) (lf 1122439)) (node (lf 15503646887) (lf 1080981565829988363) (lf 7674755370644922777670) (lf 15503646887)) (node (lf 40136939708425) (lf 1080949680932519964) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121098341) (lf 9150593976835685220424) (lf 8121098341) (lf 8121098341))) (node (node (lf 5435957261) (lf 117657945825366) (lf 104463000600588) (lf 5435957261)) (node (lf 7449468967) (lf 128651317035019) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 8265006135112823734324) (lf 7449862223) (lf 7449862223)) (node (lf 132507192107217) (lf 9150639026026098540640) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10268893333) (lf 1035922479140667403) (lf 6272631660065350516762) (lf 10268893333)) (node (lf 1396180759362289686) (lf 900825488791502912) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 52232641372183) (lf 8412616117599299239990) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249018097) (lf 138001461231642) (lf 17249018097) (lf 17249018097))) (node (node (lf 10625756950164884652048) (lf 117653516009483) (lf 8781415882289246978086) (lf 10625756950164884652048)) (node (lf 9445602264933595480224) (lf 8855247889082935050268) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 53332690018337) (lf 1053968763756265530) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 138002265997386) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548883) (lf 3424565) (lf 855765302187819016) (lf 548883)) (node (lf 6644129827) (lf 981890280943468608) (lf 1071961176328224810) (lf 6644129827)) (node (lf 1459221259681832964) (lf 1116978477548388380) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15369789635) (lf 8855401031261475225664) (lf 15369789635) (lf 15369789635))) (node (node (lf 1269899) (lf 3285391) (lf 8781559980984648679432) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 119855223881739) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455598217) (lf 9150485875051465343020) (lf 114912455598217) (lf 114912455598217)) (node (lf 9224444023324234301610) (lf 981902374967394390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812111379) (lf 10201579531) (lf 7453223277486374420500) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 1116978479696379932) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298454544) (lf 8412697181293080428596) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023635) (lf 1117024657439916144) (lf 2023635) (lf 2023635))) (node (node (lf 120407060603027) (lf 963869282075574283) (lf 7674737332057157451802) (lf 120407060603027)) (node (lf 1581237) (lf 1008923974476496982) (lf 1581237) (lf 1581237)) (node (lf 6107586635) (lf 8855464076158700388406) (lf 6107586635) (lf 6107586635)) (node (lf 3383707) (lf 1130496976098770982) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3440961) (lf 7453178234893030866952) (lf 1597587)) (node (lf 10773348923200854310916) (lf 105561572507659) (lf 7674755358550294872112) (lf 10773348923200854310916)) (node (lf 15369543813) (lf 9150485866255372320796) (lf 15369543813) (lf 15369543813)) (node (lf 1062975421309026468) (lf 1026926276613275712) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 6346382602072256233604) (lf 3219847) (lf 855768600991186956) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 123153758814219) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 9150611975841031946284) (lf 14698504387) (lf 14698504387)) (node (lf 69826572574823) (lf 1117010363788755030) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1243008891726479364) (lf 981870490002604060) (lf 7453205264187376533526) (lf 1243008891726479364)) (node (lf 8855301943827497320592) (lf 900818891721736244) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132506252353681) (lf 1026919679543509044) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523800631) (lf 1130494775330652172) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946329101) (lf 1116991672963498036) (lf 936853186835775520) (lf 1946329101)) (node (lf 12685058221) (lf 123155503890528) (lf 12685058221) (lf 12685058221)) (node (lf 745501) (lf 1116998268757737530) (lf 745501) (lf 745501)) (node (lf 3293455) (lf 1130525563669954602) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221568645) (lf 3211601) (lf 6272640657369000624136) (lf 13221568645)) (node (lf 1368103) (lf 1117002668079775816) (lf 999910180702109770) (lf 1368103)) (node (lf 127008023060679) (lf 8855446047466539712540) (lf 127008023060679) (lf 127008023060679)) (node (lf 1108016365720846534) (lf 963880279876485192) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 98966248185908) (lf 7305658327697637818380) (lf 1433745)) (node (lf 6936768500368374268044) (lf 1080990363735162982) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129755929673868) (lf 8633895980591412068404) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407411994799) (lf 9150639022727563657306) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10256777044238822162438) (lf 819749693805658123) (lf 7674755344256643710998) (lf 10256777044238822162438)) (node (lf 169328347856916) (lf 1080963976328511542) (lf 169328347856916) (lf 169328347856916)) (node (lf 1720516) (lf 1116992771199549494) (lf 1720516) (lf 1720516)) (node (lf 2056411) (lf 1130496975025029142) (lf 2056411) (lf 2056411))) (node (node (lf 6375612447) (lf 1080963973643681803) (lf 7453250307880231714852) (lf 6375612447)) (node (lf 12953575601) (lf 8412490002516081475612) (lf 12953575601) (lf 12953575601)) (node (lf 123710025195727) (lf 1080983764853276730) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277083) (lf 138004682752110) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122313) (lf 3342687) (lf 936853185225162760) (lf 1122313)) (node (lf 1368229) (lf 117656804900950) (lf 8191291226307494019142) (lf 1368229)) (node (lf 5973286983) (lf 9150395803058917769260) (lf 5973286983) (lf 5973286983)) (node (lf 1621357445350457416) (lf 8855464086054305038408) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 3288604689) (lf 123155503964256) (lf 7453367388276404027404) (lf 3288604689)) (node (lf 16040468655) (lf 131950456062064) (lf 16040468655) (lf 16040468655)) (node (lf 14966989007) (lf 7896107282434980642868) (lf 14966989007) (lf 14966989007)) (node (lf 132507057660081) (lf 8855473108646722584676) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88520954912905) (lf 1080958476085461003) (lf 7305658335394219212826) (lf 88520954912905)) (node (lf 12282388631) (lf 1026926278358106176) (lf 12282388631) (lf 12282388631)) (node (lf 1108007568553951430) (lf 8265105215404137693238) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17248821441) (lf 1130534358689366042) (lf 17248821441) (lf 17248821441))) (node (node (lf 106113677893785) (lf 123151745237003) (lf 104464745431078) (lf 106113677893785)) (node (lf 5033746499) (lf 7379517370382741323804) (lf 5033746499) (lf 5033746499)) (node (lf 12986944728738332016672) (lf 1080992560946430010) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244331) (lf 1130525566220091472) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 666607517547266056) (lf 1138821)) (node (lf 15235063971) (lf 1035933476472012864) (lf 8781541985277836836906) (lf 15235063971)) (node (lf 1614019) (lf 8043645193033766928412) (lf 1614019) (lf 1614019)) (node (lf 15504007331) (lf 8412697187890150195264) (lf 15504007331) (lf 15504007331))) (node (node (lf 80999653353768227677749252) (lf 3359091) (lf 5682263784414951669772) (lf 80999653353768227677749252)) (node (lf 129204361732267) (lf 1026943867054456843) (lf 129204361732267) (lf 129204361732267)) (node (lf 110514207752328) (lf 9150548925446248644652) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726117) (lf 9150593984532266614870) (lf 15906726117) (lf 15906726117))) (node (node (lf 10134659219) (lf 810733698323546123) (lf 891817189756682260) (lf 10134659219)) (node (lf 132503030849709) (lf 864785696656195628) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 9150566944242804670516) (lf 16174948559) (lf 16174948559)) (node (lf 2056371) (lf 1130496974085505032) (lf 2056371) (lf 2056371))) (node (node (lf 981870491076804746) (lf 1026919680147488820) (lf 936833390794637338) (lf 981870491076804746)) (node (lf 2040001) (lf 1117010365533585494) (lf 2040001) (lf 2040001)) (node (lf 50033349713947) (lf 9150620988537844842550) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260681) (lf 1130514568285077542) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3195205) (lf 6051252706886319079432) (lf 872488965)) (node (lf 99517413499043) (lf 963880277192015883) (lf 936845485422542896) (lf 99517413499043)) (node (lf 56630151028807) (lf 8412679153700431380508) (lf 56630151028807) (lf 56630151028807)) (node (lf 6913024039) (lf 8855491103254022799424) (lf 6913024039) (lf 6913024039))) (node (node (lf 385041) (lf 3408255) (lf 693631314334793740) (lf 385041)) (node (lf 1351106279510409228) (lf 1053967664244621323) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14027415749) (lf 9150620983040286703660) (lf 14027415749) (lf 14027415749)) (node (lf 69826438324327) (lf 8855446081551400173658) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12147925139) (lf 1026906486276390940) (lf 7453232285785140805654) (lf 12147925139)) (node (lf 3959873587) (lf 1026919681288339508) (lf 3959873587) (lf 3959873587)) (node (lf 5839151171) (lf 1035926878798266420) (lf 5839151171) (lf 5839151171)) (node (lf 16712130791) (lf 1130512367516958732) (lf 16712130791) (lf 16712130791))) (node (node (lf 103914386186381) (lf 100059450884107) (lf 7453367399271520305184) (lf 103914386186381)) (node (lf 106115691372719) (lf 125354527146084) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 1008916274136809530) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227925) (lf 1130512369932877872) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074183301) (lf 3408215) (lf 747672310840082440) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 1008923973335646294) (lf 122058542137432) (lf 10847144907794593103878)) (node (lf 8486430125394151096454) (lf 8855464061865049227292) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1108016365720617126) (lf 8634058121173113978952) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1433735) (lf 10201022475) (lf 7453250294686092181516) (lf 1433735)) (node (lf 8707709974640019669132) (lf 126452897923174) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436465223) (lf 1026919677798334516) (lf 5436465223) (lf 5436465223)) (node (lf 1080995317913600174) (lf 1117012562812010586) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 118209782145171) (lf 963864884028997643) (lf 6051252716781923729434) (lf 118209782145171)) (node (lf 12685058197) (lf 119856968712250) (lf 12685058197) (lf 12685058197)) (node (lf 1605780) (lf 8265006136212335362102) (lf 1605780) (lf 1605780)) (node (lf 2105581) (lf 1130514567211335702) (lf 2105581) (lf 2105581))) (node (node (lf 1318945) (lf 100064618856502) (lf 104464611213348) (lf 1318945)) (node (lf 141300197744817) (lf 7084360458003596869660) (lf 141300197744817) (lf 141300197744817)) (node (lf 123160269373654) (lf 1035951066443415610) (lf 123160269373654) (lf 123160269373654)) (node (lf 3244321) (lf 1130525565414785092) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1188989884648439812) (lf 3424613) (lf 7305793433487435923464) (lf 1188989884648439812)) (node (lf 1368201) (lf 1026940568519524363) (lf 8191291228506517274698) (lf 1368201)) (node (lf 5436416069) (lf 981879282807029804) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545429098570) (lf 9150620998433449492552) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10805715085) (lf 126454038847590) (lf 7674755338759085572108) (lf 10805715085)) (node (lf 12819226791) (lf 136347898544139) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 8486403092794760036404) (lf 16040714443) (lf 16040714443)) (node (lf 1085498367919390896) (lf 9150639028225121796196) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 720660063086346376) (lf 1116987273641295883) (lf 7453250302382673575962) (lf 720660063086346376)) (node (lf 12282290327) (lf 1116998270905679936) (lf 12282290327) (lf 12282290327)) (node (lf 1108007568553853078) (lf 963870384271835190) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195139) (lf 138001461280800) (lf 3195139) (lf 3195139))) (node (node (lf 123705863905425) (lf 126453166161978) (lf 7453367402570055188518) (lf 123705863905425)) (node (lf 13624713411) (lf 8855256896282189807644) (lf 13624713411) (lf 13624713411)) (node (lf 141302345375905) (lf 131949851967546) (lf 141302345375905) (lf 141302345375905)) (node (lf 3375405) (lf 1130534363252768862) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 855766401699463176) (lf 1138823)) (node (lf 12013887651) (lf 1053947875249963072) (lf 8781559999676346351658) (lf 12013887651)) (node (lf 15369576645) (lf 9150449837458353291292) (lf 15369576645) (lf 15369576645)) (node (lf 1876069) (lf 8412724209487914467392) (lf 1876069) (lf 1876069))) (node (node (lf 9887652997285959254020) (lf 3539315) (lf 855766401967898636) (lf 9887652997285959254020)) (node (lf 8633859947400709554314) (lf 1053965465221333003) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 58829174300739) (lf 9150566939844758159404) (lf 58829174300739) (lf 58829174300739)) (node (lf 1974509) (lf 9150611998930776129622) (lf 1974509) (lf 1974509))) (node (node (lf 10403111059) (lf 85765799510027) (lf 891794095985967124) (lf 10403111059)) (node (lf 11879686289) (lf 1026915283241828396) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 8634085131775761973300) (lf 16174948553) (lf 16174948553)) (node (lf 1126035161941164210) (lf 1130514566271811592) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 18143888236557) (lf 1035926877187244043) (lf 7453232291282698944544) (lf 18143888236557)) (node (lf 172627285393450) (lf 1053962169773539418) (lf 172627285393450) (lf 172627285393450)) (node (lf 122610245001371) (lf 1080963974583681078) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 1130534359494672422) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 7674566185375712411656) (lf 1409392645)) (node (lf 15369347237) (lf 1026930675263766600) (lf 107764890927172) (lf 15369347237)) (node (lf 56630687883331) (lf 8265123215508996046876) (lf 56630687883331) (lf 56630687883331)) (node (lf 6912794663) (lf 1116998269160849472) (lf 6912794663) (lf 6912794663))) (node (node (lf 647179) (lf 3539327) (lf 855771899526119436) (lf 647179)) (node (lf 103915460059301) (lf 1080989264223535204) (lf 103915460059301) (lf 103915460059301)) (node (lf 15906463885) (lf 1053936879261270060) (lf 15906463885) (lf 15906463885)) (node (lf 69826438291503) (lf 8855464095949909688410) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 12147957909) (lf 1080949679992307723) (lf 909831588400414742) (lf 12147957909)) (node (lf 12282405043) (lf 1116991673835913268) (lf 12282405043) (lf 12282405043)) (node (lf 1794259) (lf 1080962875072053300) (lf 1794259) (lf 1794259)) (node (lf 16577781943) (lf 1130534357749841932) (lf 16577781943) (lf 16577781943))) (node (node (lf 103914386137229) (lf 981884780365135883) (lf 8191246169420499304480) (lf 103914386137229)) (node (lf 105565935550638) (lf 1080992563630833770) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701903) (lf 109959619084346) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 1130525564072607792) (lf 3211543) (lf 3211543)))) (node (node (node (lf 73735) (lf 3277145) (lf 8781415865796572561416) (lf 73735)) (node (lf 12282290339) (lf 1035945571099918422) (lf 891820484265033796) (lf 12282290339)) (node (lf 1646665) (lf 9150620974244193681436) (lf 1646665) (lf 1646665)) (node (lf 6913040457) (lf 8412724213885960978504) (lf 6913040457) (lf 6913040457))) (node (node (lf 1187857) (lf 109961363914759) (lf 7305703363693911605260) (lf 1187857)) (node (lf 3288719399) (lf 1080992560946429963) (lf 3288719399) (lf 3288719399)) (node (lf 6375989323) (lf 98964502691892) (lf 6375989323) (lf 6375989323)) (node (lf 7584211025) (lf 1026943868799320160) (lf 7584211025) (lf 7584211025))) (node (node (lf 963870386017198214) (lf 1008900880973791243) (lf 7305631313796454940698) (lf 963870386017198214)) (node (lf 30239992635415) (lf 128653061865530) (lf 30239992635415) (lf 30239992635415)) (node (lf 65427317923927) (lf 864791192469504054) (lf 65427317923927) (lf 65427317923927)) (node (lf 1720444884563640414) (lf 1130491477735243802) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 35736342732817) (lf 109960223064122) (lf 7674755351953225105444) (lf 35736342732817)) (node (lf 12953460897) (lf 8264952078723155656732) (lf 12953460897) (lf 12953460897)) (node (lf 1843297) (lf 1053967664244621370) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 138001997561926) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13490135177) (lf 3309929) (lf 7453376393276635529224) (lf 13490135177)) (node (lf 1450121) (lf 1035947770391609434) (lf 1450121) (lf 1450121)) (node (lf 4899512329) (lf 94566456180780) (lf 4899512329) (lf 4899512329)) (node (lf 13355938164155175485482) (lf 9150666034429723279432) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879456905) (lf 131951596986480) (lf 6051225691885624573972) (lf 11879456905)) (node (lf 35737416622125) (lf 864776900563173404) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712209) (lf 900818889976905780) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 1117018060370149476) (lf 974947) (lf 974947))) (node (node (lf 32437539397651) (lf 94567329153068) (lf 8191147086930162090010) (lf 32437539397651)) (node (lf 1499317) (lf 1008916277895102536) (lf 1499317) (lf 1499317)) (node (lf 66526426882121) (lf 9150566945342316298294) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260675) (lf 1130525562998865952) (lf 3260675) (lf 3260675))) (node (node (lf 1008894837687255184) (lf 131950724382778) (lf 909818390100131878) (lf 1008894837687255184)) (node (lf 14161600707) (lf 900805692213379100) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564843680) (lf 8265042170506912530496) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3522861) (lf 6051162634893771505672) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p39148 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x79c0c585b702994de616e808907820ef41b883c31f3e08344034c9381764d8c7d88089019e034c16d82f705da3e7c7e0820d05520aac7c68f3f00a602bc0cd8c9307760f0c1e88f81100e4dde13e8f26a6e3045c0ac480781de4d7403181e50fa61f5c3ec87750efa1e043d387df0f2a201c064825700f201c41878633086e140c01e8fe31fe24a9c7ec4c93819e034c9b18fb101760bb47e082a91f1a0aac79f8053015e0bdc7cf820d05b60d741b98f5d04fa3c9c9b78f81036606e4649536f80c609543ef87750f2203ac9ae8cbf000601c265fc0630296095464ec7c3111e1f92649cf6f022607440318f4704fa3c9c01c80eb18ff052c0388c778f7a25ee456879092b322bc3da40bb8e9e25ec05d83bb07122c720f4c48d0add02ee9b883c326c63ec43a7897b18ee1d3464e828b12ba256405d808903d125ee05d93631f6202243a68c9312f625fc63f8cbf05164dbc1e1937103d3033c06d82ed1f8207a49b9c3d11f014dbe9b18fb119260eec1c48b28a6c71d349b0c09126c1324e9b983c3192602ec3a7808926de3fdc9ba80cf01a6036c16d82f705da3e7c7e0806326c54dbe04493730786324c05d936f26eb0dcc1e0536fa692034c16d82f705da4d5c7cf8fc11ede018c9aa8595269a03949b78feaa6e74d94649536f9fe212e479f4c9381761d3c7ae8c931fee4dbc1de80db05e617747d8855926db4db499fc10b02264cfa9b7cc931fee3d7403080bb0e9e0f0c9b880cf01a6036c16d82ed05e63f047d8808926c707a49a68f81254a3fc2965c0932595324e7ae806101761d3c9a485c31926022c2ca8f6f011e06649b1810b1f624db41e1936f26e30e0c1e0536f811e1d3c0ca80bb019e036c16d82ed1f8207a49aa8f8101ca06cc79f536d80c20eec1de835d05b60bdc0a88f9f0f8a083412a936b8f0a1f9a649c5bb0b8616d43a8874f0e9a1c543858feb01264ba42bc8c930b1a3dbc0ca8199005e12d406d84eb077a07d42ff5369916e22164588884a6cf1f9c06487850f5d4d961b983baa6af1d3c9ab53638e9a4d8617982a081774d747c080bb1ede07447ae935f86e603061e883ba81774d747c080bb016a1d3c04781950362066c0d98f471e7e00fc04b879f0ef2200c9ae8f81018602d406083bd07860f541848fc0a6bb1d3c0e581cd1ede3d749acc08f26ad2f3610682548183030c060874f01a6036c17b82ed05e64d647cf8fc11f623fdc10685dd0bb215645e683bb06ba09543f287810f864d747b781990216047c0a78f5ca6bb07449adc3731eb92f3606180bb016a1d3c1e1935b06123dbc40081cb0eea3e043f581f5051e06140bd8bcca6b71d3c0ca819903ea047c7c081cd1eb94d663a781d503a63d747b79357823e06629aac30926a703244009351915a1e9a9a6c74f0e9a03cc18488010eea1e9c06484d509ae4d1a0f4c74f01de0c2440088070eea1e043d387d901924d247fb85d90bbe07a40cd934d032a3dba9a7c3f70c514d360cd819d033e3d1c79f934b80a202ba9a4c74f0e9a138c26f93479fc64ba47f55345819e0f029a1c4290c514d06389870b04ce194299fd33b1edd4cf6211854ea6771d3c99cc08f03314cde27c85dca5ff1474379481b85f60ef23c6c78d1035087697f881c8437086c10e871ea66b4c44992d3251165029605284d0a6671c8c3b152fba5f62072998c335265f1d1c1a7932d914a4cae458880ca65314fc98f5327905e0f12992c78f11461d1a991c731087215a2990c53f0aa14c7e20e854ea63b04ac1a7531b8256154298cc7670e954c5e3918746a62b4b4401953138f1e20aa987c53d261d4c463978762a61f050c2a8530d8f1e20ac1e3530b878e0d9c984c82b102b22d440a530783c20f1a982c53d260704ec2a8480f829205da3c5c80f078e1e2c417530191664bfe45a880aa5fb0ccc1a7489b91361c2297dc8b511454be60fa8600a5ef1e2c40c836690ab22d442a432d9152203a18dc32d0636037297ac71325314bce351842909914bc63b4874aa5df1a6425984c8a5db1cbc1b242bf84260afc14e52eb8ada15ac09452e9812613cc1fe84b4a5cf058c972c117028d4b8e971909108d6420a971c48108de4202970c30b25bf1f7c96ec8ad10014b6e1d5875ca5b301b422b873d08a94b5e03380fd02de020296ac88f0f854b4e06a80d900654b4610a82170e3d15c639e857100da13cc22b52cf80da13cc22a52cd81261d3479292cb89ea12d2964c17106b2051a963c06d0e961cdc39c845ca58b03f40b481fca58713f406e52c18e1a1c642b952bf89de1752956c587254a4ab295ec0cd04054aee2778530a573110c28492b790764ad6456884c8aef15dc3878570a5671d4430052b18bee1d72957c5f10eb94ab678f85951e494aae3b7875ca55315cc2b8873d254f13b4036848907ea115a952c5f309de1762951c06709da123422b52a180ce04042478080a53f13b42468454a53b0ecc3ae529b8e2a4a661d6875ca52f0bd4150529584320a7243ac8b110e94a4e38a852b8d4e1d7228cc5190a560372948c761251f228c946c8b51165064e0938192a5171ca43a352898a82150c0195287866e0e7a92cd259248e190c8f8528584320bc41355283a50615f42bf8dfea50737ec2c08e06a5034a046b085811add4a062be857f1ac949fe7088e230af6380a93ec3050561) (ReplayFast.packedGroup 6 0x4e849628f6504aa044c9b987e49f6b3c9c05d80e727763e447d0820d076e0b9c03187550ea61d44389870b04fa1bd43288f870c560b4431d82570fc61df44468fb51f761b7c65a86c1276b0a1c6f44fb58e9a130c25c8fb51f72188c33a8eeca6af0fbc2b38448894b039c0468f271f2202ec9dc93bb1f424e7406d9357094a4ed29abc20d05ce018c9ab8780a77b1d3c9c45357a7663d941db82e700c61d3c3f187e70efa1e143d5884101924d5c0e98f751f7e4a949d88fbaa7770bcc9ce53b98e9a021c0448f651f424cec17993b7805a0a929dac3b705ce018c06487ab0efa1f8c9ad835d07820bcc7d0820d0f014d6e031874d04aa2f341038fa105e60a92962c35d01811296046935726b607a69d08f7481cf02ec1db8f271f220b9c031874f27263ccc9b180851f42039c1dd81e9258a03241e080d301b64d5c7ba84a51ea24d6c0ea93791f7e07d42ec44a5841a0b9c031874f27664ed47b28fb703a6190c7df8257254a12947dd5357839607347b293571ea14ed63a793b31eca074c7df93898ada1772962c20d05ce018c3d5877d0fc61e0631d825683d3039c1dd8f3301c60f447ba40e79e4e02ec389870b0ca2039c7dd8f9127264d8c7d0820d05ce018c1ae82550fca1e043e187e30efa1eac3f08779108a3ccc04283b70e9e1c5438593890192038c0708f751e324a940f48fbf1ea209f47c382ad0c763ef42b9856119290ede3a7874d09c213947dc92e91f6d07a69d98f6500d24e4c9b18fa11e6602143a787150e164a940828fbf09ce03240708f1902d24ed40f483b701ba009c015815b254615ba0f4c1690e9e4a949d980690eaa1c5438592c5038e045c02692d703d2056a9dac4e709d613b47dc8fb70cea0fbc2ca84a8a7131d3c9c493b31eca074c0e58fbf254a3dd2073cf9127264d8c7d0820d05ce018c1ae82550fca1e043e187e30efa1eac799808501ce136c064938927663d940e984a51f7d4ece0479356894b021426d87e70f0a21043f08779108a4ec427a84f91f723edc33a83ef09494ec626d80630e9e17742ac856d1f7a3edc2348643088d4e261ae8f9100c63d449ad81cd03aa4cec9bc8f751f7e042c9c48559029d330e3a68cb519761adc66153af81921e9c3ba88010dc20c2a9d6d2e91fc14eae038800302950c3618680c8a7530c243cf93a7915e200a9d2c4eb01b94dde9bb80c8a74722843e04e338e9a38f471b86b71c654e563a987510de94e2e3e0937b91421eaa9bbc7ad26e74b540a5430d8f5e0c34404c78510114dbe0e881d31eb53d56003844480130b843a7874d06124d54400800900c201943ba8f4f1eaa1fac97482910cea3d5a9b6c08701123d8a790c0f301d63c829aec4190c514d6e7b281d11ea14d467b181d11e9d4d2e04681b926954d3645687bca67f01849bd4ff580c200ec0748fd980e21f3e06482f7a6a21e420bfc88f0f9d02ee3aa87530e9a02ec9ca808d02fe3e3417b939b05a208641524fc1879e3e7e1b883ba9f1b05fc7c68f9f0412018c05d82a70eaa1d4c7ec80b501864d747c093811f820b4417983c1077a0d741e192de9fb302ec7ec8fc105da0c741de4fd982fe3e347cf8209272a023405d82a70eaa1d4c3a682fd05a20bcc152802d26763dbc0438fd91f6203bc65f8f809fb30bcc3a69395011a0a94011938b09a603727d8c2df00c603249aa87ab07861df41dd87e306ba09527aec3c31e7f0d741dd417f82fe3c9e17b880786e20f020bfc80703364de47b7939501760b047d8874f02fe3e0465f83d126be036c7ae81d126da3fd42ac856126dd05fe9ca80bb058a3f0413e8f2701d60b047d88f9f041a018c403819b26f23dbc16e8089054e4d749ad83bb07860c249a688011fe21dd426184b90ee61fac7ec8feb051e00f41f6817f002525ee4bd87de900f4e544038f8127423dbc9bb835d04fa3c9c02f80bb058a3f041608fb105ba3cfc3ba87bd0fbe2f347cf83791eba4cfc7a3c1d102953cfe79f939501760b147e0827d1e4e03ac02f88071f021e44038803902e23d1a79fd37706ba4e5405d82c51f8209f479380eb00be201c7c082c11f620b749c59373077a07f417b81b91f3e3d1c5e680391e7e1f7a9b9c80726e54e860d99378a6ef201c0608f80900f201c9bb536f8bba3fda403d39501760b047d8939d05ee3e7c10682c51f820b74044935b07760f0c403535ba72a02ec1628fc105823ec410682dd06ba4dbc9ad52df86124b7c12a539f915a1f7a9cec3c107060ef29cdc2ed27330f3c1de5397915e1f2a9cac0bb27260bb41de80bb079e4e4e3aa87530e9a4e4616a82d901220bcc9c6538b81761d543a9874d0196033c1de832327160b549c7c2d9271b084c152538b814e02ea9c4c74f0bba175c06d81f507794e1e456883aa70b135c03281d301921e9c3d587750efa213441f85090b6e110a9c1c8af0f514e0617683d507794dfe3e981e6a6fb03249a887d2a6f31d3c649c08f032902ee9b18fb1192632fc7c080bb1f820f3c1dd835d06e60dc47ae8f9f00c20834171827904fe09547c68f270fbe00ec0748f3f8eea1e440384cbf87a20ef205dd3631f6202ec1548f8d05563cfc029808d05ba324c3a78f8126ba09f47939379033602bc9a2819506ba0dcc1b88f6f1eba3e7c089820d197d4dee08980c90f4e1ea43d587750ef21df43e987cb0f82)) (q (ReplayFast.packedGroup 6 0x2f449d980bb01ce0b847938785197219d47a28f611e2a3e727a2c08900c6083425282910fc23ca645787ec9e2b02ec79380e701661e1465c86750e9e1d34389870b0b2a330e3288ec4997302245e8874d0e9e4ba49d980691ed63e5c7f481d3041a139c7d880df01de03cc07580e51ef63f9478f8f39196b05a4025848d01011e16370878495bb4dec3f1478597a24ecc170878509c219d4360888d0efa1f8c56e8f9d1967018c2524add8ea61d4437a874f0e9a2b7476684a50b2a3d823c2c2ab05520a9c0448bd10e9a1d3c97493b305c23ce47b58f971f163fa403184a500a6139c0e987e10fc61de43be87cb0f56223406486c101e60a1c3c28fe497a313e49de4785811a1d343a792e927663dac17080fb09da02bc9de819b1fd2139c0e980c9031203bc0878f7b26963d12059c0bb01ce3c9c3a987510e261c2c32c878501661b8437a81db8e9a4ed478040b383b61e140448f271f6a1c2c3898659276602ec07382e10ea61d440598f61041a12943ef87e10eea1de440087ed052219d47b584b90df23db407986e326e502ce3a98bd103b63c9c38587130cb202ec073875101661be43708c7899471ab47654c79815a3c52059c78503b602cc7938fb50e161c4c32c93b30176039c17080fb09724e5465186e11e2a3c4463c4ca38e9e1d3433a85911d8931e67cb8f1f094a03ac9704bd183b61e1404480b31e4e1c2c38986592766039c05d87530ea21d3c3a68c9b18f232cc65c8cb5051a19d435c86f901f612e47cb8f6b030a060c7d88bd101de03ac78892ad1ef5076e3c280891e4e3ed438587130cb24ecc05d80e705c21d543a987510e9e1d349c9935f038a3e9479482ab01ca326c63c8cb3196a2f4414686f90306330c7b08f5f1946076c7d84f2981123cbc7948f2b094a03bc0e593669f4b1d3c26984db09ce139479b8fdd1fc20aac2ec8cc38a4632d63a68cb319721ab466147859e4e3ed405d80e705c21e149e68f8f1f4e3c5c27280eb1f4a3cc465a84711f594ace3d388ad0f393e963c293cd1e2e3e9c9e7846d08ce3eac2618fa48f0b4f340598f270e161c4c32c93b30176039c3a987511ec61e140808f110dc21bd478a4f21811a012c0574ded8e9a37b43568de69e2b1d3c7638de903063172788c0690eaa3c44040816902ca070a788c755009601340e3478581763e9c0598f270e161c4c32c80e70ea61d4437c8fab0dc639d42348fac81673c9c7da870b0e2619649d980bb01ce0b843aa87530ea21d3c22f878527264d8c0598f311f1e3d8c7d380e509ca32d478b93c50df23eac3718ec71bd2060c62e935f038932d601b8f5500ea095c3c880110eea20ec22240b3a7661e149c9845f1e4e1c2c38986590176039c170874d1e2a02cc9e1851f1e220aac6598cb90d5a32d2788cfb51e5e3cdc78884a509ca3d52059c74f01de03ac0728f2b1e224a940594f15a58a03cc0728f3a8f0b117c793870b0e2619649d980e701764acc9e6936d279e1e1479092c48f0b12e4170874f0e9a4ee43c280ef01d63c547898f1f255a19d476253b989c213947ed47859f6a1d3c3a687851f2a3da47ed84a50cea1f8c6f38ec50efa06149e84785a7a612943f38f550f0a3c7c42093b8a7a71d3c3a68f611f2e19d41f78de71d8a11140c2884390861e1e06487870f613d563ef87e70eea1e143c888411ea94f3e79393cd1f6a1c2c3898659276602ec07382e11f1e3e9c78b84e501d64f3c25c8fa907de111441d88410eea1e143c887e700ea001412b53d18f5603229e7c7530ea21be49e553cd85e64dd29e5cf2105c21d3c9b68f631f4e3eac78b84e50dc63b1c6f48185279303243d387ab0eea1df43c8883f1eab3d5403a52b380fe4f1495953c7914220fa959c0690e9e1c54385837326be0f040af92b301b617642b753c5891e1c542a753c388be1c54962848f0a9d4f063ef84a4a77f0fac252844527631f9c4368840a58b02247da870b0e26196417087530ea21be47b292c5094a1f7c3f187750efa20043d593730dc63f747b68fef09ca074c06453738e9a3c046f4828706154b1604482e10e9a3e647b08f9d09b61b8c0e98f011bd2032414387af1fdb20241854fb580c601947ca4f6581120b843a7874d1eca136c3718f011d8e37a4143830b10021dd43d387df019212940c28f609ecb1d3c7cc8fdd094a13943f387851082111422383ef0ab23f9427a85dc816703bc05983b7a6be3dfa059c0ef01660b841db84a526be3dc2252c20d04ad0ede07980ef017202cc3f3878510820edc9af8f78876f117c222844707d615747f6848f1fa9039e79380bb1f22018c17383b701ce023425280b101be3ed403493b327763d947d0820d26e6012c9628fbb01e23dd40b4808108be4ec47df863b04ae1f9c3c28841277e3edc2238fbd8aba3ef29dfcf910c761d3c3a687130e164ba47dc86510cea165476253b1a76601a417380630e2e4ec442087850fce4d6c12b835d0c8605640af8fb7022e4baa9d8c3b700c64ec427c84f51f6e3ee432193b987de1112962c20d27663d949dc87e10fce1de43c292c510823efc27783b700c61d3c25c8fb90bba4ef42ac8fb70c860fbc22453b985ce018c3c053739e3203a49af8f74a58b0edc42284b91f7219d42ca84a69f6b129405a80e701763c9c7c882e700c63d449dd8fa1041a3ed478c80e91eea) (q (ReplayFast.packedGroup 6 0x3e4c9f1c26f04e63e241548fb2a78b0d749ef82a727b63e8c04493c505520ab47d98f3504fe3c6c07c93b31ea6023c3a7874d03324e84010802f1eee07347fa84d301ba12d417793dd9f8e13847e753db811e1d349ee53c5811e0a9c3a68f89069a09f413c8f1b1f664f1479a82ab1f46084c15153c581d64f649d98f5327ae3d0c08680e7278a4f6a9f0c35d1ece4f7e9e983c0a7bb0a8c9eac02d2675356e10382a299d711fc01e8074999f1c4c3a9874d0c5633ac6ad8d8d0456333a675c38306fe33ac1158e28867b0e841d1833d066e0cd41428271a7aa4e741538f671e364f7479a93b31ea603d479081b31eee07349eb8f4300c2052c3de87c3115a223c3d987e527b62f340228f9304e23e229eec2ad05563e2413d8fb2a7ab4f547b393df1eee4e8479a80e127b94f7e07493dda7b2017c03887910f2622b445787df0f6a2f347c993db1e6a0ab41558f8904da3eca9edc08f0e9e4f5c7a1812d033606529ebc08f0e9e4f5a9ecc08f0e9e00dc01c8f351e864f5e08c81b5032d4f569e983bd0e9a333e1c1838f199d4e769ce93d385f60bb400453cf866e0e829a5c0f7269522ce45a88b326654f163da88af0f254f0e3a787510ea61d3495284fd277b1bf436b40b3822602ca9ddc7130e161d349dac6550db54e9e27880dca72b0b7416f8f8ea72713f42ec538381ea3c829bdc11926753f6e0348fda861b1d3436986db0dba134c1865373a6a24db617d939ca6a30bf40044fdb86e605627dac17507a203f40fe4f4b866a3f6a7a4d3731e92072c7a54f4f9ee6072c0e68f6327663d3a7d8c29101924e0c3f64fa5915a1faa3bec77d1f4a3cc27c2c09105e61d3415082a5054e081c7d84f1787860c3a56ec0370131203656e8bcc8f1322843f147819e2e3e2a3bec2af05563e123bac7d703b722843ca40e780c62032059c06101924e2c0a840099e4e02ec3a7874d0e261c2c07382e101661dd43c08f971e9a3ed404992e900c219647ca84e527763e3c044800907760d740ed8f71197e036c25a802f26763d840e8811301921eac3be87c102a215642b385dd1f39076e04484e500c20b843a98751039a1bd4370863903b64ab2004c7811e4e1dd47cb80bb01ce02cc9dd8f8f01121d343a792e91f2a139438587130cb23ed47a687890ea61d441e183d11ee2073400486f5050e1b8431c8de89fcf03cc06447818176039c79387530ea21c4c385878126a13f6e1a6821d07413d7e45a881c9e2f0a9c15493631f513c562388fe69e030fdc26847898eea039c79380bb0ea61d44389870b0dea19447ed878898f31d3c3a692e91e291e263a7874d1f2e4ba43708f950c723c023bac0bb0eea19d43c480e71e4e3f6a3c0c39507120eea3bad36d0f12018c05d84e10116039c1708c7926c63d7c9bd8f73039a03243d5877d0fc61dd478b827d1f0a18ec10482568eeb018c0e680c90f561df43f187a70eea1e4403880050f014dee05d80e70f123c9c3a987510e261c2c1e883bb07124d4637a86510dc218ec5dc4f5fa6c6037c07780f301d603947b98fab1e2e3cc41e8806702ea012c040851d040931e69b6878900c602ec270808b0166039c17087550ea60a9c9c98c7905a209f478b86e101d64ab40e6935127423dca63cd393011a0a9c9b687890176138404580e71e4e1d4c3a8874d0e261c2c17982a5197e00b4103933b26e63ec40778f5f0dea1944370863b18f14dce0e681d11ebd4db63c480bb09c2022c05980e71e4e1d349b68f4f01220bcc15082a5197e0a9c01682071e964cec0778f4903963ec29b6c6751fb54d4e3f692d7a74e0c2a7edc7530ea21d34389870b0dea1944370863b1e013e961548f2c9c67013496b480d807201c23c4c0bb1e4e039c0598fa51f1e19d47ed8f7107a20eec1c5837f0ea61d443a687130e161bd432886e11e0237bc7858d391c66197419a83c71dea20b43158789044a20341a64fdb81763c9c07380b31f4a3e3c33a8f4d00c2138404582e10ea61d443a680ef039a03243d3877510021bd4370830f07860eec1c48bbe9f4b3d3403084e101160b843a6809105e60a8415282a7005a4cec7b081d1197e3dc4788c0ef275d02ce9e680b28ef33e5c3218fda816702cc79387791e223e947cb52c5915e1e7a956d35306153e9679380bb0e9a1d3c9748fa49f6b03cc0728f9909723cba7d6c4b90df13c567ee84b91e6d1de69d980b31e4e02ec3bc863b1ec11de605d877901663c9c78886751e2a3e745e88fa58c723e5278ac7530ea21d3c3a685951da21abc37a8ecc9e2302ec31d80b2996b1e9c3f580c9030a0a523c7c78f11661d8a3c2c4090a9d1de69d9936d016602ec07382e11e4e1d3c3a68f8f1ec6018c3218fa725d22f4465a8fa91f5e13840e9859501921e9c3d487ab0eea1de43be8801108a1f8c3c2825506ba0eec1e1830f0d5e1aac76847858e9a1d3c3218fa725d23ea42708cb884b3014c05740b3a76602ec07382e11e4e1d3c3a680b325d22f443c293cd1f1e3ebc7b18fa909ce022c65a806317a23ebc0e98f1101924d543d583c30efa0eec3f1835d04b132d603480df01de03cc07580e51ee63eac78b8cb51e613c465e88faf0b2a074c045806327660a9c78a80c901be03cc07580e51f563c5c7988f21091a3c4278ac08b00c61ea43d587790efa21143f182571973004425147858166) (ReplayFast.packedGroup 6 0x36647ad938585f63f327adcf5b1f9a0f041de835d07864c3465f8f7e861f1b741874d9983060614043805f1b3213fc9c282db05de0bec17a941d1f46505c7d980e1006e0aac9598096a70b3664278874f0e9a1b5c9c2942d812612d429393cd804a03729c2c5950512061c0c19433279a3f1a6ccc0870e9e1d4c3a6943f012613dc25a83e907ee134404a8d9905b60beca0e9385285936663a9874d287e024c3a784f7096a0fdc268802501ba03e46cc543f8b2a0a240c3818328663f1c17d93cd87820ef41ae83c3261a32fc7bd4289851251247e6428985125124a1642898b2a061c0c18185010e017c3a7874d0862138c9e6943f09fe13c4a26941d1f8e038401b8093096a0fa404c87a10f3e2284457877b0f52004c14480c8a89b13c4389870b0e9a0bec1e086db06f21952a1fc5950e9e1d4c3a6944d012613dc25a83e907ee134404a944f05b60beca1f941ca89f1d4c3a68595289a024c3a784f7096a0fdc26880690ea21b5c06e80f90df95136a248fc6a897149c06e53cda79a51147d1944985f64dd29e6cfa9279a3f1aa23c0fb05b15116048874d05ea0a94018874f09ee12d2a21c63326cd510627887130e161d340488e3105ea4ed2a1fc087270b03b4236938485ef032401d82f6a87b1d3436b864b1f6e1bb47ee543b9e7a12e47f7541d9f9a3f2479a859528393de67d78f311f56165425c8fa898f33f8c7bc93b909b6067c63c5439a5d23f1ca1bc675094d50d63d880c8a8673d6c2ca8f56a86350bc1728fc50c963f3aa17d3e91f454d1e3a7874d268d50b63a7874d1f8a3f3497485951f8d50ae7d182e51f9d50a602f814ca84f19d42545425915a2134285542383b62142325c74d0c954f26239805f27914ee69dc8fe309ba3faaa10c2a91f45507e3d380c8a83b12e47e3541ba7fe3e8aa0cd2ad1f460aa47c454178e9e1d3426f84e31f8e50569748fc4a8273f3c1738f92a75b4eb47f454118c8612929b3d36704ad503e33a8fa2a81b1aa4004489991622264384540380be500aa05c7cf00f150261fa8454a80f017c03c54058ab2177c2eb5403807601c263fc0e905be31faa00c6330db53f6602f8fd8a7ff0b747d9464b8c961b6a9fec05f19d54fee2398444a7f311cc2214c7f80be4eac43687e704aa00340028c7ea757017c3cc87c527554d262739348a7ef066c0f353f5a7461f329c6c86d0fe53e1e3a68f871f4202449c653f386e631ea9f2c21327c94fc610982d4a7df045c7ed42bd811a1d3415e82a0a5674acc06453ed8f52032295ac509256a1e9a9f5c2ef0de54fa60488e30a7cf38dc1e553e58e9a024415c82a2a7c71dd40f253df83b61e829e9c2ed07794f16044828ea75f0ba41524e318e9a38c29cec1d526660e84989c8b7103f22c440f530d80be03a40e681e502964b769d187d6a5af0a4404b8f118fe621b43d14259811a03e416282589d2b07e43004e37914e20ba3c3c78710a538c610c82f10549363643687829a97032417bc2f700e527e637686d690c322c4430481da61a2072453c8a9114d25b63d780c88fd73d9c9d98f5284e30cd41a7419584e227e49ce93df27663d4c3f58f77039a01847d9896d0eaa1d3c3a68199032a008401781190392352c7d18d8d1c623f3c71b84d309c212d47e34e3785ba02247884e319eee3d4c38587510e9a1c546cc84f109fa13ec7e48fcd0bfe3f142bc85e90ace3a526ccc7510ea61d3406e86d701f61bf26c6cfb31f460b7404480ef12da1d3c3a680db096a3f1c6c682f91f263d14106863305221b443f686dd25ad36367d98fa305ba02240778fcf09c24eba6a5c0ad27b51fae4b693b31ea601847d9874f0e9a06640ca93a1005a00bc08c819b1e6a3d0c04280e5007e025c3cf879d115e22b43d488030fd6352c15280db05b60bd425a830b1f9e3f1c37184e11f92032495281d51f99352e79a80851f663e8c16e8291041a082c7c9826f1f1132ae7d987550e9e1d443a683c307ce06640ca93a1005a04640cd8f351e860214072803f012e1e7c457880306120b6c16e82a51f4532163f592dd061125b63aa87530e9a024404682d512d931ee1e783ba93f309c44fc83cf04e227e4639d3d3077927e67b3871304f21d4c31593b30e2e1c2c139837b0ea21d344fc8c7b18e636341908d990cce1d2c6cd4c7b98f60bf419b8cbb074127e63a6871304f21d4c3158cab04e61c2c6428e2906420c4c71b865b13f238c265dc3c526262072655c31d072e0ca465d8cab0cce32f263dc74d18f60c84189874d1bde1c4c385875304e609e43158ddf0cb6379c4fcc6510caa13ec36b4271a73a27e41388d4b1ecd36ae27784f50999352e9d982fd0e2e1c4c38587530e9a09cc13c837b0c56352c6ef93c51b560e5c1948df10cce37ba9e2c2a727b64ecc1e28f531f463e4c41682e306be4cac9e249f984e24e749ef8fb30e9a27e46d5839516bd4cb6996834c93f30c0c17f82a727b61d344fd89f91f464f8c1548f931f12083413e82951e361fbc9ec88a10f2a01c29efd39d1ecd4f5e29186f8999f1b74369433d8e5a16f43b14271a73a4f7c19e881d116a20ac1388fb304f23e241e28cce84e34f7c7b393b31ea60a9c9ed8fa3050a0cf440e88b510160aa41558f3527ae3d0c086827127c30cd41a653df867a207445a880b054e0d7419b93e127be4f6c7d18285278a)))) (q (q (ReplayFast.packedGroup 6 0x2b747bd8f7705da513a56ec74f254a4e047e4417d886202547f48fcf09ca021c0c08e3100be0a246f3883f11421eac064817d030a072c41d88ad0f3a12747bf8add1ee5379e27284310e9e17742ac805f1bce0fa41f78f4f0ef23c542234f4f8e9e1d34797c093096938c616d93992825379e272874f0bba156402f8443089211c43218f9a830310c404a8fe91f9e13943a782890bb2177c043805f08da379c6f781810c8638c47c982e5270203240e58f708303017c04a82890e9e17742ac85d90bbe10c47f48fcf08da37bc272870b0e26196404381811bd938c6218874f0e9a1de43218093096a3e3c01893ae9bdb13946f68df3888e4adc2874def89ca4ad26f3c46d086202547f48fcf09ca1d3c14485d90bbe17742ac805f04b70fbc95c4181830a032416d82e7288d025614484f909fa02547e2800901b60a2427c9449012b0a2427e84ef012a3f2400480db051213bc04a93991f91025614484f5012a3c9c2c88fc6812b0a2427e84ef0ea21d4c0c086f91f9e0254172846d09ea13e4269808702f2017c389870b0e9a19646f3867504b603240c28f2b1be61abc6f74de780be3ee43bc8f6484b71eac450883f0f4e22b4426846d00be1d3c1f784450886190c2ac8f910bae1b8ca024181851213d40c0825b1f823f1a12dc25b051213f47e7809509f213bc3a887530e9a19d46f98e311bce1abc3798dee9c631c4c385864e84b7060414484f501b6060c0c385911f8e0f041de938106ba0de41e18f7b261a3d5a0c0c289012a13d406d818104b64e647e3425b851213f438584f90e2619647e780db0e9a19d46f38643288d060614484fd1f9e025417284f509a6036c043805f030a03243d588a1107e1f8ca23820d0c86111412d93cd1f8d025604a93e91e4e3e8a04ac28909fa13bc3a88753012a1be42368fcf09ea13e426980db01aa05e4389870b0e9a19640c082a1054e38c40c28f2b1e5b190c7bc8f909e5737b46f44e319086021c02f8f2d1f721b8c956484385c20b9c7c8418180be01bc7d08f8f0c864f2a04ac09527d23f047d14095851213f47e784f509f213bc26980db01aa021c02f87130e1619647978f81012a060415e8fa31f1e4e041738e311e9e210a0c0cf3503024e040e58f2a812b1d4c04a84cc9f031d347d487791f8e0a846f683bd064a37a2797c28909a6036c043818503063e2c7c08181057a4e647d14181851213f47e784f509a63cc40c08f2e9f170a2427e8fcf09ea134c7d48f9703030b9c0c04f81806e0fbc04c87a10f3e2284457883f109e3e2a7bfc4310e9e1c4c385874d1fd219647cc92a51ef63e047b886751efd3e667f28ff10cea3e627d5c74f1eea4a947dd4f738e9e3eac9528f73057a3caa7d5cf3b057a3eaa7f4c7130e161d347f44f9988621c4c385874d26c63e62a2fc7510ea61d3427f84db268e517617c93bca70b024c3a7874d096a0fdc012875305d63f5c9c280dc9fab11c42338fd48c970be4325545b8a461bf23bac0790eea07aaa2cc05f2885515e371850aa8ab017ca1dc00700e950162ef850ea7cb18fc2524fe985de4ed27c5c05f0e9e11b422194050a113cb6043805f01921eac450883f0e9e0fbc7968fe901b617742ac8f8b08853fa604887a7115a1e4402f874d054a084c7c1803b00ea3e2e2388f9a9e5b0fbc048805f01921eac450883f0e9e1d3432184490ab2177406d82a5040e4d9a0c0c091010e017c06482890e9a0ba49f282bd05420a941538023040e06047968f378e9e1d4427c85d901ba041c08186009e5b1e9c456879d010e3cf479b4181810e017c06487a9115e1ddc3d388ad0f3a3cb401d8f8b1f2e3cbc1f781809f17017ca2a4f2d8f5222bc3bb87a7115a1e74043805f1f163cb41f780370303060404b4e3180be1d3c1f78643089211142ac8fab09de17723d7c2f528010ede3a887530e9a0bd436b8d990df90a263a7874d051216347f492e91fc21ebca1d8fcd1c624dbc0e583b69c633fdc71882e509ca021c02f820d28ab190c9b3543b81c203b4a1d4f798ea21d4c3a684ff0dc61be46fb86b71bdd1ebe144858d1fee1d343a78fe925d23f842728faf1ef21ebc7e64f798b1a3ebc7f480eb1ef20ba47df53638cb23dfe3218de6857b0ba415e4e319e4e3e723d7c08700be1d340488e3105e64d8c7ce82a507820ef415382e7040e0d741e182550fce1f7c43688ad0f5e2004064830903963efc9c08f7e83030604009545385563cf2a28cfc11f91513e7eb93811ef951269cc8fc4a88f4e647c953cd86ba0f027ebc0930e9e1d347eb538581f213427ebc4eb020e4f3425a4fcf81763f3a7bcc0930e9a037c07580e101da3de4152802301ba13ac7dd82bd1e753cf601b809a851f017c5e64289810e017c3a7874d051216347f4809325d213dca2284b51fc23ebc1f483f71fae00f423393851fde12e479e80e11eb60b6c17782f91f7e3e74155820d051e01d4a19c1db0fdd3d6e04984f70e9e1d3425a80251eb61b5a9c2d38509ae03b43a686d70db61b74319850b256e50caa1fc0eb09ba4f227f4c58d0b223fa2222c4d500be0fbc222543380be11162368444a85b2f343ef8f55061f22b43198801061e1b4a799c0eb01c23ccaa0ec74f0e9a50b26ccc74d01220a940118d989eb7024ca254d998eaa1d4c3a6809105420a9406e8213288d0a260c181870512) (q (ReplayFast.packedGroup 6 0x254043805f0e9e111c7e68ded09de072c3d885dd282620f42ac80c91f8a1eac5e888a11ea61f047a44447800e3f240838095010e017c3a7874d03a6111c3d894131f9e03243d488af108a20f47e2806d25d23f1c4fc80dd05d21de24fcc74f0e9a0244a078a82907b3f3c7c9874f0e261c2c3a684310c86196453d8a7f1d8a373476580dd0d5a0ba47638fa3062e0a1c64d47b18e9a0bbc4fc4447800e3f247c9808700be13ac27684f11f8e3f14a098fcf07de190c06487ab114220fc9fd42898e9e134c2ec809502f21d549dc8fdd097212dc952851d038a3f4463c8fdf08fa3092003c0070512134c26b84db09aa1ec49a342899f26001c04a808700be1d3c14485dd0bb21ec42ac85df28263f3c718874f0e261c2c3a6843108da111c321865910763b2c76288ad0d5a21342874289812a021c27c84fd09ea3f147e78fc70c860fbc1448444894320f44578844888f017c2368446800f0254043805f0e9e1d3425080071eae3f347c98fc503a601b49748fc71796504c06487a70f5222b44578791108a128c1f4801128aa117c7964bcb8e9a0bbc36b86db179618cc7d1848505c63c527abc74f0e9a136426a93ac9e6f040c06e4f2da886115a78ac05f01921e9c456879100ea00149b34bcb8e9a024415082bd864e0372003c4a1012a021c02f874f0e9a035406d84d31f9a3f140e992e909f63f1ca098fcf01921e9c3d488ad115e1e7442284a3000e0af43bcd4371f450af63a682bd05423cd4153809a89430254043805f0e9e1c4c385874d0862135c23684a11fd2504c32c8fcd1f263f3c0e9864301923b2c76287a70f561ab445688a1109a20fc28785bd088f10c4221844707d20fbc7a787791fd5128623684d708620254043805f0e9e1c4c385874d1f9a3e4c0e984a11f9e504c32c864301923b2c76287a70f561ab445688a1109a20fc28785bd088d128626b8095010e13dc7e383ef051218fc2224289907a22bc42284a281673cd415e8fa2812b0a2404a80e901d603b46f6939b1f5502562508f27179612849f480b3012a1d3c3a68fc525d2192ca0d93dd1e292f2e2508fc105fa025405984a117960baca1e938527ba3d5a250c4a11e5a3cdca064f49822650a279bd39b1e5b128435480b30e9e1d347e28f4925d24f72250cfcf09422b769b68fce89430a2404a874f0bba17645e58add0166177c2ac80870e9a3e4c7e28fb31bda4ba45e883b7272a072c7e38f531f463c542508113041a50a43de87c3115a223c3e987f103ce060c14a4add8ea21d341778add0dae1bb43004bcb816602545e58f371f9e136c7968f271f660b8478a4f2d812a0a243a785d9179613fc3a882eb1e5a02540598bcb1e6e3f3c26d8f57a8623c5279bc4ff0ea21d4c3a682f90c961b5c7e283bd079e1bf25e5c4ff051202545e58fcf09b63d2479b80089e93504c78a4f378e9e17643a88f2da702180278ac0b305121d3c04a85dd0ab2021c02f8e319f8a2f447a9811303a237ce064938b02992f2e27f809505121d443a9874d0f622f2c16d93bc97970a2404a87b109fe02cc3a7874d1bde3f145e592e909aa3f1a6f7c7510ea61d346f3c2fb27792f2e0598289010e017c7e28bd11ea63f2c0e8848328151ec627f874f0ea61d347f482ef00da4ba479b808d099902ce144874f012a17742ac808700be02cc3d88bcb1bce3f3c79384e51f663f2c6f682e108e2072c6f94de788621d3c14485dd010e1c2c3a887530e9a1c5417c86d70db63d5c31986fd27863d6c7a48575289a3ecc9ff943f1f8d2f2e3d880b3012a0a24043805f17963f3c2728de7108620fc45087ab0192072c0048ded8e9e37b25e5c7b108621d3c04a874d1c6237bc26e8bcb08e2119c78a8fcb012612d417d83f70dae50747e94bcb812a10c405987b11c6237bc26e82890e9e17640bc87550ea63cb417d82f51f923ecc7e38fa309724a9479a82d5038a3ddc28e819f05562f2a796c431277538c6389870b0e9a0b6c9da4def88620254389870b0e9a37bc2388fcb05f64ed26f7c7b108620a243a780950bba1564043805f1bde37ce06487a70f5622b44508791107e50ec2214def85121d3c0e593bb05f637b67e492a51eed1ec6059874f051202542ec85df0bba1564043805f09ae11b46f693e91bde3f3c7938fa31f660b94371850f10a2214c4508829107e1ec422380c9030a3de26f7c2f91be537b623684d701661d3c14480950bb2177c2ee8559010e017c12d8fcf108637b40c28def019137b638584310e2619647968dec84b711b426b805f1be60b6c17d82f51f463e4c106817d08860fa41f78f4f1f8d05f63a6883b108222b4436884d0fce143c12b86dd0c661b42059c4310e9e0a2404a85dd010e017c385871502fa4e1417580b315ba096c7e793b91eae0b947a480c91eca38c47e34f4982f2072c7a48f771ee30de41e04f6587de156402f87ab114220fc9fc4f57a7d21d3c2ee870b0e2a3e8c718c3c106f215d212dc2eb0e9a1b5c3769450816705f4175874f051202542ec938527d2177c2ee8559010e017c26b846d1be63f3c12d8fc71f524e041e082e51ef60d741bc81cb01663d5a12dc05f012a0a243a785dd0ab217642ef846d09ae096a6f9c4d70e9a1b5c36d86dd030318cc6f9417d88620254144808700be3fa47e784e5030238c46f3883f11421eac06481cb02fa) (ReplayFast.packedGroup 6 0x67c612428984b6030c3a7874d06224d240c6cfcf09ca13841db818d05110ede3a7874d27590c4612d80071f46134c1db42f785ea366212dc00704b600240c0825b8186001c04a808700be1d3c3a6831105ee4fa4a0d80c90f5222bc422850f0ef229ec3bc850f01860c44043805f04b6001c17b93e9283603243d488af108a1e9c456879d012a3f247e78bcd1f8e12e4a298f348ef350bc17b450f81860c44043800705ee4fa4a0d874d05f23f2427886db0c9618cc9e48fc4894f4a9c7e142f7894e030c188808700be0bdca0980c90f5222bc42280950e9e1d347e48fc51f264ba47e3850f254e3f0c1f684a28a1f03243d488af108a18cc65c9366894f030c188808700be0bdca0980c90f5622843f184a71f2650447e744a78e160bdc38984310cb2504c061831104b60254043805f0e9e1d347c98fa31f9e02443218ec526ce3b2c10386ad05460a9c95642f781860c44003808700be0bdc25393ff01921e9c4568791051e3f147c9820d28b24a9c6758fc2894f030c18882f71e5a001c1db8fa28623072c6f6883c85ef0bdc00393ff010e017c0648f930f5622843f1805f27c90bde218828f28823e8a147c0c31f91096e003828f00120a3c0c0c6a915b9030e00387510ea613fc06184d309ae136c26a934728be37bc37e84d50e9e1d340c0818da5d23f1a0c0c4d509ae136c9a3874d09a61b44389870b0ca9030e0038181001213fc00387510ea6060437c80c3012a0a3c25382f7051e13fc00387510ea6060437c80c3012a1d3c0c6831103a2096c41e43118302504c14784ff000e1d443a986f901860254043805f0e9a3f3c7c983110dc60c3c0488633255a4d9c1538d5a85ef0a3c27f80070ea21d4c0c086f90186025417b84a7a7d20c463a7874d1f9e3f147d186e325d20c4217bc28f09fe001c3a8875303021be40618095031a13e441e874d0e9e0254061818109fe001c3a887530df20a3c0c692e92826036c06a808700be3f3c7e386e31d9a4ab433a82a705423e8a0c6c7130e163f8c32c830e8303030c27f818105f60f041b88007031a37bc17d83c106ba021c02f84fd09f63e547f082df03a63e14064880d1f4d06367db84fb1bdd060606184ff000e06340c084a8831b030c3a78181031a074441e8fc504b74e247a9418d81860a3c0c08007012a021c02f874f0e9a3f147c992e9076e0b7c7e38fa3019208343d49459115e1b6c36887cb108a034c06786dd255a0a9c15582a91e6a3e2402980af0336129c143818c830313ec7e240c389fe001c04a874f0e261c2c3a887530e9a10c412d86f901863c9c7c68659061e0c347c8864319463b12061c4ff000e1d443a9825b0df2030c236809500be1d3c7d982f7107a3f3c2ee85d90dc60c3c2ac85df03010bde12d850f27d250ac00382f71f65143e27f80070ea21d4c12d86f908620254389870b0cb23f3c7d9830f8dc60c3212dc0c309fe001c3a887530e9a379c00384ff018612a43a7830f107a17742ec85590bbe096a254c7510ea61d34a2e430f88da001c043805f061e4ffca054445915a1e4403c430f851e0c3c16f8f92861f030c043805f0e9a03247d1944505ea50043bc428f800e3eca061c4ff000e02543a787510ea61d3406193e9051e3c9c37c8fb3061e20f47e78fa309ea1b8c188cfc70cea3b32187c00701864fa41478f271f6650ac17bc46d010e017c06487a7115a2134a2b8fce851f030c06d84fd051e20f47b8936e851f030c06d880709ee036c2368007010e017c3a68f57285e030e236843109fe001c04a87130e161d443a980c30df219641478fcf061a1b8c17b8fb2861b1d3c3a68ed51d9a1adc76342f780be3e4478a86431ea90a3ea0988431f19030e06d846d000e017c3a684fd051e030c0e9883d1f3a3efc1de83c107860d7417b942d1f5d0bde06d80d50e9a0a941508207054e4b7a147c4fd01b6001c043805f05ee0f041ae828f1f3a3efc16f80c9101a3d92147c007061e0a0c147939505c63e42147c30f01b60bdc1e0835d077a0f0c27b846d000e021c02f80c90f56228441f87e306220c341478f96861b021c02f80c90f56228441f87a9115e21143d388ad109a11b404a874d07de111425484430c661564369830d0dba0a1c28785df17950c4606d805f1f720fbc221856726ea3d42187c0db05ee0ef41e184f701aa11b4003808700be1d3418782a50542084c1538f651ef20b7c7cb8f83007601d43c88795115a228441d8805088a0c443198cce9ef3036c003805f1f723e1c1f7803b00ea1e44456883b1f7a110a7b2c74d01b6035423683bd07860c3c15082a700be03243d588a10fc64d5478ac0db07820d7406a935b1f210c3e02f874d1f423e3c16f80c91e2a0c3c3d342f781b603542368007010e017c3a68f651f460a941098f931f663e2416f82f69ee71bf43694f6589ee036c2368007010e017c3a68f57a7fe03243d38779115a18cc42686d30dba142a4fccfc91f9e041c7eb89f901b93d267e484ed1f893cb627884fb1fb938c630085d89b8315d42ee49f993f23f1a64dc64b1f8931e6046809309992f361f7942697971d3c6e98dc90b7a370253dcfc528723f3a41ec1d31f99001e13980068ef31eac450883f088a3f1a003d39b000d111e1718bcc800f02543a7874d000e3f24083844709a61ec49ee883d2829111e0038fc9020e))) (q (ReplayFast.packedGroup 6 0x21c04682a705524d2c8ea911900a6039c0578791033622b43e4818a8fcf0fa421e85590c66134c3e1d22b0f7301b422e47a7a3da488c8c0920920da439416f8087041a03ac01b82ab0f4e0a423d8c5030f5f48f492092a724951eb62ec85db0a8a16a23d3c7f310da1e8c04d479d905221223bed39b00350c3628f84c8831b22b43e4401b831a006c7e393b3011e1d5438b870b0ea601cc13b827d06f60c349d0817526f20b640d893db06b63ecc3be8cab0e161d443a5839a893f228445787dd0fc6200c1178257061f196c185430da7660c3c03981790fd63e4c7bb8fb31f120734077933b04120b7c0458179032a00bc08581191e860114186936704ae127c3ce430d811618cc31d863f1f9e3f1427d92a3061a3f223cec0131b1a1f9a0a5c10d0295096e047825a894f1d349d744a58e2a1e7c2a7430f80c2018c7a6401b8036001c13b8f1a85ef113c2ba401b80363d9a0bec091252d006e0c6874f0ea21d4c0438fc71f263ecc17b81d700363f3c9ee817d254a37b437c80f3094a3f3c7c987130e1607447a98bd10cb23f141878643030a3caa252c0071e3609f47c4820905be018c3ce417d894a006e0eb8f931f66001c78d801b1bda3f2c0be827d1f1105f63a784fd0bba15642ec85df01e6135416f8063010e082418681d11ea62f447e283ef08d205f4221430d841203cc26a82df00c61d3425393670f4e18cc45686d10db6200436e82f528420c2a00dcf93010e20f47e684df0b2a001c78d80fd00ce1c4c3a9874d02ea09f4186879f1f8618bc3d6809105ea5104152848d003602023d6cf891f661d543a787531f460b44154862319311e7e02792a0861b3ecc0038f1b04fa3e2410482df00c61d443a9874d1f9203cc9b38633061a0bd47b9430d9f6603cc7c48fa305521b9495642f7831a3f1c17b8591061912967e68595061b3f3c7d987130e161d443a986f50ca21b8418642f79f663ddc7c982df00c6001c78d82f709fa1e7c080827d1f12082425284dd1f8a1eb436e87b0894b001c78d827d1f12082427e80ef03960b7c03180870e9a4d9c3d784a48f6303bc0e580071e361d3c2ec85dd17a2177c2ac8f53022605343de88ad0fa620040f3830b0336067c1538f211e691eb627e81cb00c61d3c3a686d10c6617745e882570ab23d4c3f3811310da1f140a644a59f4603bc0e582df00c6021c06484a501de0b7c03180070f5a3c6a252c7ab11421f8c27e84a48f3f13f43a787511c610bde7bb81cb010e3f3426f879f09e20bdc0038f1b09e23ecc077806305be03243d588a10fc63e8c25287ad84fa5062252c2df00c61d3436e86d10c6612923cfcf770396021c7d980ef00c60b7c7e684df01921e9c45688650b2a3f242f481a10b651e7631d93668ef33bf432e8f068c97018c12b450f81221d543a9874d271e0a8225ac0f309b20322254c7ad0191129e26a8fe68623041c27680dc84b7041c27780dc83d34acc04d41998e9e1c2c38a8dc0831b09fc039409586320372039cf1b000f01cc00380950011060644787b8812b06040034073a736001e003805f0e9e1d340398f671f661fac04793b3033207a4016802f0216096c7e392e9096a3f1406d84d309ee13ac27a8095054a50ac7e78fcd011207540c680c884b7001c3f58f670e9e01cc0f493d9032a022c12d8f9327d23e8ca0d86751f9e0c447ec81d5039a3f347bb84fd254a12a2188c4d309ba326a12dc08b000e1fac7b3874f011e066408c8f4326f2066c03981e927b2039c3c988af0f3e096c0e68f772742026479a425b80e63ecc00387eb1ece1d3c047819902323d0c0f480e70f2222b43de87a705be022c085805f0192053426984df0ab217747e6418d80be1e9c3d588ad114221343e0825b1eb206347f7425b88da515a0f4c0e901d607a47994073800e065402f874f0e9a01cc7b387eb1f9e023c0cc93d9005e0c4404482e50cea3f1c97484b51f8a134c27584f504b63f247e6846d03aa352a188c09505d23e8a175c7bd115a0a3e3d9812e818b1d3c76585bd1d1101ce00387550e9e0bbc059825b1ece3f2404793790332008408c80c5000e1fac7b393d900be134c27b84fd09f63f1c7e68fc507de01ca062c0c501b90a2606494250f4d096e00380e901c203b47be8f3b27423db20c6c5670299031607c8103039101ce236856700e6110c061d3870f2102ce27887b0812b001c3a7874d1ece3e8c04793b70331001e00380e901d602540598f7500120bec65f40b3a736025600380eb1f6602cc04a800701da030c7e4874f0e261c2c3a680c500d60bac7eb8fcf13f23f1c2768f490cea193c31c8ec4818b02cc04a800701c203b40618fc901be1d3c389870b0e9a3cd47e7808d09723f1c33a8ed11502031427680dd06323b343578cc2818b3e4c7e7874f0e261c2c3a686591f8a190c76240b3800e03ac7d9800701c202ca061c00701d6030c27887b11f65030e00380ed1f91001e00380c300120604061c25b018a4d24061874f0e9a0632062c25b09a60a3c062864b05f23d6c7e284dd1f8d0316147828904b6031406384d300be1d3c18894171f263f347e285dd0ada15647a9811328521ef43e188ad111e1e443f28071094a00f431984a6876f066c0fe4311851e096c26980c3012a05e43aa874f09ba138c7e68fc70bb237b495284b9096e14740e28f351faa) (q (ReplayFast.packedGroup 6 0x3d123c0c781003522263a792cc80eb017c03a407180be01c203bc05f00ed0626043818884ab018c12a409b810a026a04fc085013d0a4604482908317021c0c54097810a025a221c06508851126032844882a301840a8414d80c205320a7c061029d128e04584a28133021404c409d810a027214ac08905290a4e044829290fb22a444d48599152216240cc8a9103121de45488768ff322c43fc477b91421dea439c8a110f91f7645087dc8f6f22843db4835915a507a3b9c8ad0ee520ce41a8832904f20d44134813906a204a3ffc8350ffd218e439886290b721cc42d4883912a222243cc89510f11e0e45a8782910322d444148299052224a43fc829110121be414886e90a720a44294839905220e2436c86d112121ae436887e90cf223c435485f911e217a3ecc88f0fb11dde4578776906f22bc41b47db915e1f6a384c89f0e11212e44e87088f07225c38445b390ce16ca274c84b09d1004e3c180128eff1dfc009477b8ef6004a3bbc77700251dce3b98012998703a402f8cc29bdf017c0e580eb00720674661444780c6111a6f6c11300c23d1a6f3c7370e950afe04882be9b8301b494f468d8e9a1a32135c06b04d50a9604882a4853b024414e429f81220a7a150c0910541366604892948547024415145a58e9e1692348c74d0d21169e3a785a68b531d3c2d445a38e9e168a22bc06d08ad057e034815e82c301a40b0408180ce0202057c08d015d0576034815c82b701a40ad468f8e9a1a3a349c74d0d251a2e3a6868a8327023c0c94191811e06420cbc08f032d16ae3a785aa88b301b422c445b80da116a22ac06d08a9363624e877c894f02442534d5b82ce4fba6a5c737263133ae1fe92ce990b01ac94247f3800e3c923f6c0071e451f460038f1e8f93001c78e47bd800e3c623d7c0071e251ea637086e5240647f412bc2fb274d032603384d301ba0bec90184db09ca1eba05cc25723da488c8c0920905be021c10680b9235a03bc06490e50556067c14887f310da1e8c04b803700821f4483640c9a44602e48d69181019241b40739119096b059c6514159990a0a42073c0ef021e067401c80e6819305b405c8ca3009601a407a808102b2057c09091ad2412488c3e5918101de072c106808705be018c1488f450fda22bc3d480c9249e4bac3e440c9819212d4271924b091a490205cd209041a4604043922305be32d488c80b921ca0394155803f03464b5a05cc16b196a44648c080b920da488c0348159003221140cd8cbe82d31a8c3ae40b981ee021c904922300d205a402580810f7a117c16f8063017203cc925879f091a48f4920863f277d333e034816b02b1330e9f18070997f03ac01c810f01cd32e680981a3200d32d6034816326e11dd62f684830ee932ae30c80329947045c64dc06902b12f462619210979b03ac073c0e717971e4c3dac8af0f6a04ba56ec2b510221ff644a87fc950303ac0734a7b898a4ac24fcc76b0df90f8e1f1875d0d460e3c126484581ee023405781fd108a1a9c432c3ab05a121263b792da908b03dc04680af03fe07f435382cb2555210e02580f51e42051c1d7883f8d4e0b4241ec76910771ce43a5449f80c61fbc24f87ec901b20340cf819d2139203686181a322191fae13e90c8876f123431f91b886130a443f687f3115e21b440187a30612025c1e183b68fc70aac15490c88fbf09f48b682a90c7e3d123e0c5e924011ec63b783ab0a55095e12b91ed2446482489f91810f6246b408981d1010e1f2c07787c08f970aa43e847c1841a0b7c031806705223d143f787ed0c66228445787c10f52200c0a680c90616156422084d32482116c24686e524951ec604387cb21ca1ec43e8c27d23a91ec616f8087041a0aac14887ed115e200c3f788a10fba039402087b11e891f2e07e82df00ce012c13e81750f7a475404080f30552492c7a2848d0f9318fc92047bd809603f410682df00ce09f40ba91d501020aa47a2863f052249043f6848d115e492c40186e506151ec6185865b045d1ebe8fe848d23f11e9e90d8563242514062f992be888b09f48e542578f4e47b49119181241241b489f850102260744075820d010e0b7c03182572232111412b911900c6066c0dc91ad00f21e560e880eb0f2a22843eb87ab8b5a079a03cc0eb00e200f491e80790986492c241924c84af044c0e880eb041a021c16f80630072039c3c888ad0ee61ef43ef8cb50026053412b84d307d210f42ac924100da1172280c11303a203ac106808705be018c3e491ad0a02066c0ce9119088b11147a282910c661fbc3f688a1115e1e543d4880300e201e4064830b007a10dc3d8444581d6083416f8063011a0a9c15491d500a602bc06680d101f60d6492587af11421eac06484d724821f4422e8559029a49343de84830889117603187cb08ba1e4431988ad27811f4601887cda5e609323e5c07100f200f422f940924791ebe03187950f821f8c03c942904ae117c23685590c66116c920450182260744043806303161f343e588a1115e1e543e087e30f521f5403880792852095c06481e7007a10d431985010f5d1f2608981d101d6083404382df00c61f247a282910c661fbc3f687f3114222bc43687950f821ea43e880e7280601c403c814d0192062c88c91d5006a117c21a84d303364b249208021005e115a3e4c0f701d6) (ReplayFast.packedGroup 6 0x15842b1908d20fe13bc2808ec50f71212e4258f1b256208124fcc7d1041a018c82582a9111e27e43e5901293f30b7482582a905221fbc9d1863301e642243e880b50112043c022877b07d227e40b59023029a156421f907f164713b43dc49f987a2037c0fe82d3840a06f453d416f80f205bc0dc8fb482df03cc0b782a904fa3d348ef416f80f209f40ba804b01be02041e88fb502de08140de830705a62c8c59288b58d320fee28e89f885a70b4434d86a1177d05be1e88fb516e62c5c0de81598d360b42021c0c905ba01e41fd8043218640f415588b51ea5010e106806305ba02240ac90070556223c14886330fde4e349d187890f4609541ae816f196a408c0e88113029a25b42ac844109a641fc3dc83e907ea004c021907882df401c65c82d3202505667a8827d02de38cc07e820d02b20f0c0fe819b1e3308343f18f5705ba0a444478f191e66127c372804921ee1e7c8774f519ea209f47ad4f6585f613ec06e4f5b841a0b740ac83c30fc60a443f7878904aa0d747da81751e3f2c8c0e3875b1e0e1a3a0acc0891e3e056415590c89ea309f416742d3807e025a167c2d30eb60b3a1fdc0c900f20fec7ad903d1ea6083416e82a91e3e0a441e18f510fdd210e07a80510102210c08e931e9eb7083404480f7269606e41538159078620fe0b881fc87f703241fd883f20793d6628f86fc9eaf0b749a98290907f4434087883f2706066c7968f5384fa467241fcf5304fa20fa796c20d05ba0aa47964f53841a0b7415382cb05224674022849e89b302241e18159054e4e0c1d681c287f7032403c83fb09b1212e02980f7059606f405744d9a026043c07b806305ba02241e8884b054e0aa48258053015e06f47a9816b03e2408c84581d11eb23d5c3e88f5b09a613643d6908c9eb720d4254884d25aa1434285857b02993d663728f579e9a42227aac6990eb93d4e3e880f7041a018c16e8089040a3c6c53d875d211217d484681d309b24f447a8c78910b73cfc12a484b87a2043c106806305ba022444782910fde3ca49c6878910060954185835d109605ac81181d112da1ac4783908e9097083416e82910fde1e2412a835d1e52200c18587d101ee07f4102819b037a216c8258f1b25623c1c84486e3211d0fee03c80c910960fea7a6c4c30aad3d2637e8bbe9e8f111c64e8dec9e770bec06e484b809603dc1539383037a0aa410682dd07a209f40ba8781040a020453d85df08be477c372851110a21e2412a8cb306ba18ec78391e287f701e4064820d05ba223c14883fb05ba3ca4401830b009603dc13e81750102212c087885b1e331b9431f91df091a476a42dc7ef0f6e0114097484b8dca18fc890848d22390fee0cd8fb4841f216c42540c987f6467c07780790192415410790d10556067c01b8f249e27076ca0342938396067401c8cc2841f03bc16e8f3b222201446ad913723fe083c149879b890e501a149c2a701de072c3cd879510a6066c05780fb23fa120c2f68775060a1442107c1cb1e32083c3c88071280e00f42418f12841f044c9a68fa5112a0a4c14887350ab60e7410783650f1a1c227a2c48323fd1e5608981cb0f2206343ca818a8f9b01440a380af005a03ec3e647ab80e21e443cb818d0fb21eac0c54f4387a60eea79ec20b00760a44a1980709e7703bc0ce810f179700e4222cbcb00e103261fd919f01de0b7403c80c921a20aac0cf8f3308893cd634d82d49e6701041058f11812e3c4414840c9a33e03240b68173226e4444089819d088a0b74154820b1e5b011414887ef18ff1edc09740c9809603d407781cb010231fc06491109e3f0224154820b02b1032607a808d05ba022413e8d5b239644dc154820b00c20a4479480c927d931fe07782dd04fa472c154820b008a0a443f78f290fba200c117830b0c4631fa1fdc07907f63c7a793c35d06e637b489b4f1fa1a203941558f1f23963c9c88881a3007e025c3d081db04fa01c482a4c7f8dca31fa793d0d11e3e472c07283d11ab605c413e913720aa00dc79380cf1e570ee41ae8f149e4f00dc07282ab03fa066c792c0971e471e84790c1db00e13c7e07282ab05ba22d6020820b05224e343d188b48f5320cc1e343fb81821ea403c43f987f60fe438f4f1b859a3c6c34c8b23060a2dca78ec1d310693c6e34f8699177d3c669d58ded271a4b541488797000a01c23d4c35d1f2e0dcc3e5913722221ea482a80eb00723c560388c771bd93c4e8fb84c323f93c1e17d83be8183030403c47cb82e21f2a766c81510153b162a585a89c631f743f747a980ce03dc04682dd02ea09f48e582a9041601143d482910fde3ca43ee8803045e0c2c31180f318ff47dc3cf91fc80f3488c03c92088f9f1f3c54048b5834e025a458c793258a0262456c7a1013102e62ac845a80f347b403c801b01720d7410682df115a0a4415590e480f3488c03c9208915f066c057484594f614c23e5c0510372211203cd1ed0f96006c05c835d20da111c9b5879900f11f2e91191ed003602e41ae9209041a0b7c22387e11e521f2c14848ad8fde1e2412a407980be01e2454c1d3267d1dd602f877482b30b740ac41e9810a07a2450c06326cd227e0e8939c913b07347fa45718ae215ca44dc4df26ad225e941927e829707340a5431180da0c4244ac1cd2851224e0e68c7e9123021479e488f85c6))))) (q (q (q (ReplayFast.packedGroup 6 0xa9c28580ae8d63134c10686b087a7023404483d30bda25b441a938d0fa60a440f382a7115d1ac64478f570c661b74358450b837e13147b844e59e860f0c78d875c87a7134c26b84db20fe423c0368f3a82ff356c028817304fa210c0df819b04fa020407781cb041a018c16e808902fe12341e9896d11424e3414882a91ef10f4e16e820d0396142c14882a90f0244cc8ed84c51e8e13943ae835d23c60f4c783450b833603bc10682dd0fde1fc43c487d904aa3d740f2417f81de213422f808d03960834031817f0a15213610682dd0006044c899816f855205ba285c0ef05ba02244b68835271a1f4c426829103ca0aa4182850b23bd05fe033820d05ba134c0bf82910552477c26d8f3b23c505fe03380ef03961fbc3f893a302fe1f647c048fb85523d5a26ccf7b11f603bc0eb820d05ba13648098f73033a043c796904b00a616e414882a7015e070c1d68f7307753dfe0f38f7598fe1f5a79fc14d27ea062a2dcc1cb0fe21f647ba44d9811a03bc0eb820d05ba13640b685b905220aa413e8f3f226516e603380ef0396018c16e80890fde1fc479493a30f1205fc3ec93ed1966134c3198f7f1f0a067408781e70316177c2c385b90c66019c06e82fb1f0e05347c185590baa49e27c3c63b22a53e0e0a685590ac617547c1926a9f0b448c87e8113029a15642b1911d1f07123422d4f7f83963dfc0ce810f1f03079c0c585870b72177c26980dd05f63e0426d85ed24f53e068a79277029a15642ea4f7f89a6448426d8f3b224d23ee47d8f7b81ea033c1e08f7386ba0dcc7a390229e2f202478b8f6c91f702340eb820d00c60b740448f7305220a9c1548f7b1efe412c02980af098a070c3ac83ad07623df447d8b73060a2efc37a85171e753dfe02580810f3e4e0c13e848d23b2066c88791db008e043c1f58181825e06043bf4f7b854e075c7bd904b00a602bc7a4c1c30eb61d641d683b11efa2dcc1828f489efb1a44306861b04993dee0eb804b01024e0c13e91df03861b943ad87591eb2478430085ed17553de631f91da9ee7083416e87ef0f1209541ae80ef03961fc43ec8f73202606747bac1e507860eea7b9c20d05ba1fbc3c4825506ba03bc0eb84d9077517061fa87b8818306e441f40438192083416e804301d617040608f75218503062e08043019201e406080cf020a3dca7bac2ab05224e343d188909ee703ac16e83d11eda1e440389407006e43dc24190f89edb08349cf825506130d741dc40c18b82010c0648079018205c4106830907a2356c8518f3f9e7e3d1a7b3c48721f13c4e075820d05ba223c1488f570fde198c78940c18b82010c06480c101d6083403182dd011205ac7a982ab213a428c87c810f00722a040e88791106a4d349cf877309a6053465983e90ab2158c31987b921e13d4e10682dd111e0a4431987ef03b63d4a060c5c1008603241068309213a03041ae844726d61e64540430981d60b7404482ab006e0c22425c5870336062a2e0c84b0086032403c8f6d1e9a467402980eb00c60b740448d5b225e07440898f4706ba470c7b982a71eea03ec8e08f670b813dd66ad912f015e066c0df8f749eef130c8db4f759e8e0d7408981d1000e083403180890b82470426184c5236e1d7401e83d300e23c1c3c891c7269a4e7c41a877309ca053465984d307d246e42ac86330f71170608981d10906501c3c8934d031a20d40a6818b09a617027b9c20d00c6022444782910c661fbc79481db27464fb4a03814d09a6117c238855908b646e22e0c5c10ab2161c2ee91c48f9b0d643e682cd05963dc67a1875c9edb212c0218f4d233a014c064820d05ba01e4886810f150200e43c88793273e3e944ac825505220d74153812f1ecf066c9a280ae9097010c064884b00f13d6e968824c9d8b13ec1fa84569097212c762805301d60f440b8816b1eb64dac3cc8a81280e3d448918483098644827adc0f701d6083403182dd01120954659835d0c663d4c3c887931f4a256414882a7015e0ee40cd82fb1eb6043c01c812e9eb706349a690fd224e07440898835029a062c26d84e70ab2161c890850122493d4e0758a81280e3d44891848308e24484953911c9d8b3d3407b80eb041a018c16e808902e205ac65f8ec5221e44cc0cd82a7021e2a0401c81d1015e1e443b98835003a01549a6939f09a647640a68cb307d6156431987b923b53d460758a8100e200f488d4f4d81d60b741548f3c909703dc10682dd07a207f40cd81b9197e212c42dc791273e216a425c0f703fa06e407580071502501c42591210906448a65fcec5055232fc8874f1f8f06202a762c0eb041a0b7479e8291221e1fbc0ed8a809973188c11746b18d62423c4fcc2fb0db10ede78c8080860f43dc79991de82df127c1484043819201e402180e502de430c803827d01ca03cc87b820d05ba0b3c3f182910fde1e2412a835d01be0f447da8175040a2c5c78f83071c6614a4592416f808603cc05a80df019205bc81e91c11ea6083416e80890552223c14887ef2746018c1db817302da443489791c3021e01140a6877b0ab2158c1f48dc123710ede02583b7010105be079816f211227e4153934b1e9927e603c80c902de27e40799089016a037c10682dd111e0a4431987ef274632e253dca7b040532e63e883d10f96404c087884b02d6408c845814d0ab2) (ReplayFast.packedGroup 6 0x2340b6806f019e0efc1e18775243505b641a8791280e120c90d40b9a2ee043c01c80b9234606745e640b98172486407d803922ee043c075808705be018c1e8935f2272074478a8a8106ba1e449a6818d106a05342ac8f07243e139c90e85f30a02212c10140b981d645dc04382df00c6023405c91a3039637bc54083c30f2220d40378151819e0ef205cc0eb22ee021c16f8063011a03dc037935f227207443e7406f8a76135c036921280931fbc2dc93a306ba37b2001c15101f606240098079009203bc037902f04aa441c0288d5b225a073400182a7015e066c261918b007a01c43cb87d903ce17ac8ca406f82a203ec024818900261f4403c817f02da01ba001c0ef041a018c16e80890522223c3f78f290c66076c9d193ed00e2501c2698003007a117c21b84c3228e496c05c889482db356c02881cb01de03ec78982a7015e066c26184c502da451c9fe87970fb2079c2f5915082db3c4c02882a7015e224c1ae81bf1ee101be206805303ae03ec10682dd1e260a9c05784c303863d441d6885a80930124037415182a20624009807902da40bc22d919282db054407b840f01be062403c817f02da356c22d81cb05ba453c93a811311260d841af84e980c6022424394070f224d349cf8835112a32cc2b085630ab618ec31b887d09d113967b6879082db05b422dc0df019e0b7424286e5280e1e4478b8798881f010c8b0415182a206241068063002601e402480ef08b640bc8c98255220e01446ad912d232a073424185ed081e501c1538797015e1f649fb445b82a201240c4807902fe13942818d5b08b60a9c057819b01de07948a79151090a1b942f69407284614420f2c0ef03ca03bc93a87950f35116e0e580ef041a018c16e80890522223c20787ef1e5218cc8a781db27464fb40899407112a134c21b845f0ab2116c9334503839603bc0eb820d00c610340b6840f054e02bc0e1875b0eb20eb41d88f7d00c6083407781cb02da103c37e850501ce448a0b6c0e7224101260c4820d05ba004c021902f22c23d340b8816b22da441c8968f5300a600e4540810d054e1e443c980af1f4a25640cd804882a3062400987d100f201bc0a8902f04aa441c6ad912d112607347a6835d22da1f340cd81bf02d9095610682dd00722a047a687910f2645b49cf8fa512b2014c12a8cb305220a5439982a71e960cdc05783a1033620840968819021a0d9a0a8c06f0312004c3e8807902fe0544272c05100a61032207c2dd01120a447ab87ef1e52076c9f68503280d10367a68cbf033a443a0a8c1511ab6072c0778f4d1e260a9c057819b037e05b48ef913303cb12143ca940682db03bc0b69407090a121c93a416d81de083416e87910f2e4e7c3ec825503ca0d74272415183ae3c4c15380af03363d2465f406f8312083416e80130fa201e4021902f22c20f440fe87cb0336441c9b28039225a04347a68a810f221e4c7d2895900930a547a5812c802701e40a8801323d2481c8be804902e64454087806f234e067491884c3245211ec023827d025e474c3dd86231072103a024c2e3009603d4040879f04fa117c246922923a648ac31180490c7e0fac2068cb280df3ee407a83d11f6a05d4169401382a2012c07a8067011a01e400991e522ee0b7c03791a3039603bc283817302da444c90d9139033a043c13e91cf041201143d9921d09de037417d921f0c760b7c32587b50fc11ece2f3856103ce4b740a64781a5c2192a358c14d269a1eca283c0810f3e09f422f848d2422473c90980490c46082431f83eb0c9610363f08837081901be7da817503721e7c2ab401382a2012c07a808905ba0624031820d00de141c8b086b102e605b48838781232a44b40868291039a1fbc9c693a3029a15642b1918d1b8209f41f4916d008a004a358c08104fa12348b6918d055218fc447450785ba012c07a817501021f7c246918c831303248b8415181ea019c0468079031247a48be9207245e018c1718087108605440ba8173234e445491881cb01e21f4a0a8c08d00ce03d4421917d010e481c171820d02a2469c0e580f10d6222820a8c0f50096020422f920705c645f4033808d07a23ed410281b90bbe4d9488a913b021e07443588cb30fca1fa496a88531086141c36f923505f603741dc84fd09f60d74919922b0ace0542421c4d309b6037417d92348d6318ec31f92351eca48aa0c4c0f500ce023403c86b123ca45dc90c806305be021c079853b031205d40b991a32226486c0e587d3833a17b4144c83526fd06260799177010e0b7c031804b01ea019c046808104fa117c8e786e50fa60a9c05781892346072c144853b89a6136c06e82fb243d06260cd82090dca03cc8bb808705be018c1e882052696177c9b291130a2244e4087804510a2213c0e8877b0f124e5c0c482550c96062c19b87330c6e14ec94388270e111f4e10482df061620143ee87890c9618fc909848b2422012465c46b180de45c48c9820d0d611e06154827d22d91ac6079827d22da142e37288fa80df01bc0bf450583ae17b43008ee5060a388226ccb73060a2efa1e9c50503cd05fe06480791ef601e4064804309b2356c02880ef0396083403182dd011205fc3e890230226422c1e990890a1625b49e8938d27460a440a682a70ac202bc84681bf098a13bc95787ac8a173dcc3e880510d62)) (q (ReplayFast.packedGroup 6 0xbbc22e92510ada139c92743d783460262147d13f051e044c1eb843b84f247521ebc2e3041a0224031803b28061e449a6939f106a1dcc0a68cb309a60fa42ac843b0c661ee492042c5854e0b1479e91d487a701bc00183d307ae09fc1e782ed1ee60ee221bc60d0c51103e1ea82ed081b0ee41ae8f4687af09fc817416382c607f21e9c16f20d90a3e0e8913e81cf072c8d6406f800645c40b7905501ce43448f6828f01c200dc03743b78de21bbc3ae428f8336067c0d1919f2222040c1ea883e83b717cc10140e7800603e4046816f20aa017c8b880871f2e4794147919f039603a41db91ed05da039c01d803d0072472c8fb911104b20b1426381bf0eba130c1eb91fd065e3d14375940724061e4417284db1069039e07481cb00be021c661807107861e443cb81db269a1f640f380e7226e0c246f640e780d2037426993d105ca480c07380790f8247f21dbc0e901f2066c0ce82592222472c02880af054e3cf417291ed24060c7440d428f87a605bc82a917100060edc0dc9111021e00e4147917107be4d348f682ed1e4e0ee21e9c19b076f000c8b8816f23da0f54176905504b2472c01d808d26be44dc8ff81d102263cac07691fd076e0c4403b91f90f22158c9a6814c876f11fc26191f686e71a7c3ae436184160a44718822e84af1b6436b82078c261a420f2c53d263d062636280dc82df09fc001412d90521fa2090c11702c1039e034825681934b143ea409f85be18ec37086c080f30bec96140358c1a1a42009c6130ca9001627c8454800701e4001800523d245f490390e1010e004c8d381cb01c6027c8328037006a44546ad81892275027e87091e905c645f48d3819f01c6010c13e91d280870ab47994013a40e45f4870801320ca038401b8035222a356c89d81d1040d00d60d1810f006e03842224013a40e083417190e104fa3ed48e9819b00820ab4148938d0f46027a002c00300f2001416f804301de004c8bb90b3041a0aac14887ef03b600d4817803700e100d60779177041a0b7c85982ab052209f48b68041093d004e009803521ae00dc0cf80ef00df22c40384049866a0e7a01ac2df041a00d401b806e806b039c84e8d5b21f20b7c07781cb2146044c449835f06c213a427f81a103c9004e077803521ae41740cf827d002601048e7401385be09f48e78209055e004a01ac20d01de075c16f80630092032401a816f025a04040908d5b02e6428c040819f04fa3c620b7d007204600fc6ad9012825b03bc0968d5b21460aac0cf8f3304fa44ca096c0ef03ae04b2024c20d01de075c16f80c9006a01240b78101024205cc13e80810fc60edc246888f033e0c1e31f90f082430b7c40681210fd600fc13e910e809303bc80382ab033e0124148416f841a03bc16f827d0fc63d5c0b7819f0dca0c1a0b7d0f70a164322096c80d024204b401f87ea825b075c40681cb010e03bc84e912105560a447ab87f11e521f641e993ec82430aa479980452139032610680ef05be01bc80387eb041a0b7c0b7406f81de067c1558f108087001416f800300f2010c8bb90b322c2083415580e505224e343d1806f112240ba037c27d1f6a45b40cd8f328087001400180790086435c8d1806f20ba00dc1e880e51f520b7c03887930f324b144ac886b019244e41b9816b1ab6333c0af9113005a006408581230242068c096809706960a9c157839b239e1d0c39c824d0e3e187c313860d2422136423f86dd0ce1032601b80710f2625643c8934d07a2021c03181d102263c540a6883506ba032490c810502da444c0b882050be6486c2b0921c82db068c09740c989b63c1c90f406f81ca0b7c13e8fb5239e066c10482af0082004e04b87a10f461f743c48809045e0c3c3254005a2e203248f2400380f2004c3e8800323d245f4903906500de469c002816d245d102e2768454859b0d34149d32b04ab20b41e2416d81d2072c0b680710f262564103913b1ab64454087819d025d081e0438189822606220b6c03d02d90626171820d00c601c43c8934d273e20d43b9814d0fce32ca002c0e9039602340c4913b1ab6001488a418d8bda079a002c03901d2072c04382e3052601c41e18791000a033c7b641898226021c0c4803d245206343c88485280d06361718063269a4e7c41a814d1966134c26b85590c661704915418985c6083403180710f224d349cf88350ee6053465984d309ae0fa42ac818880df45f4903935f0f9644ec88a803900dd05fe0a692d50efd01be04381d100de044c1e882e3041a018c0bf80770f224d349cf8f6d0ee6053465980db07d2156421f81898c661f0a0bfc4c3246211f4914416d898648a205cc0f7108901be1e880f7011a48bc002c0ed05c6018c03887911eda20d406b88428007004c3e88079000647948bb905d00c60b7c04380eb0172444c6ad913903a2044c3e591a311260d74037921902da473c1ac80511ab644e407582df00c605fc3c887930f324d3441a8837101205342698189040e00440028255031a1e9a12ac24d0986187c908847f0815063615382cd06161b74370921f05f627e436b86450d2106262ac84d3273e018c32586330882484c3dc92a707d2484401e877282ff4ff45e8416d80c60824a01803b113a1e443c9877709a64d349cf83e9029a192c2ac843f0c661ee4909406f9ab644e48bb81d1010e) (q (ReplayFast.packedGroup 6 0x22c26f883492f703940778ffc92cf1cac3b042b985d20ae449cc2130539216e8de9245245a216c1ef83d1244123ee33586671ce923e633086650cba39ba459c8b311450dae034836a917b181c31248b1898a4a2a457c53d0ae90dae036857686c70d8c380836a90530b7416f90ca8feb20a43fa486b819e0efa430c3f50a9d216e17683b88f4331fc3d048518d4618a2427c0e1006e030c0cd8098909b024417980dc90971a643464125824a4ce2422c82d078d210e0308df29083016c019483f8c2a20e639f871e906f034406786d68c6f13cc31b480d8dfe1d7a3ffc2870d5a483a2e2c5c50d721d7a3f8c0ad03911fae2a285a48fcf1ab43b047e38a9e1f7e38c86288fbb14fc2a747d38ece0dca33ec6030cf91ed634a875c8c6f0ff422b443b8c6e2b4c21d87690fb910ee21d85b90c6e1d2c56945b98e1e153a21dc7b5025618dc56987d312ce1a9c3ee87690fbe1d7421d83af104227d42dc899e8fbf18dc569870b0e951f7654e87b50b6224e409d88f88fa71f4c3da47d58ece1d723e9c409025610a455987d3133e18dc1c98ad28fa70214044822b056a1fec196887706a21c1431247cf8d3a1bf23e6c74b0e1a18aa3e5c81306991eee0eb85fc8f6b4c8453e8ad90aa214f43da8a6110c61cb42e188bd0ec518de31b87bb0aa21f2c29e8a450afe29823e5c6370f8710742ab47c1896605ea3ddcad90f76229498b47bb90c218dc2a887b595b2021c04585330a7e14f453e8a610b33170c2cc47b38a7e15523d5c53f085215523d3c76d06521bd23d1c53d0aa51e6e3b5875c8f331dac29486008f2b0ccc1b3477f8a7a15423bac4290aad1dce20f85568de30ea43ae46ef896616a2375c1f10bf518de31b8a7d0a7e153c98f8429148a19ac5594671885218ba324c119032118de09585af1272050c4cf89f50a23144430ec8210b730cb4138455b8b6a169229dc6ad0cf514be306868a8a23021c04483a28a1712cc2d145078e8205542b9450580fe126a281c2f307791406452874689d31db43ae44e58282155226cc6110c1e00ca269c53f0b4510ee0438089075e10ea15ec3170579131671b83c6893f040c0fe445d82860d6a159c3050565111e3fe8822888b1ffc15a443f8852153a21dc9f5133e103e19a83a4881b022c04483e88803229c3a343eb89de14bc06e43e98c0e19f21d3c337074d0f7617983c087af018c42093c726d64f44005864a87ab022c270883487a7023407b80dc83b73c0479740c3820a076a03ac0c300e90c461889060879f184c345431185c241d2169c5d3059315142d142c5823e064214ac6a7099d032630986d6812f025c06481e682f715142e685a282df04640d88190806b1a5c01a40ed8552082c7ab40c1815a071205bc61b195502d632286490e3d01de29f85a880df187438f403d88020ffc38f4003800601bc01e80df016e02d47d4816f20ba03a407680e12346486486b817b00ee09e48e74077a22600e4046820924120bb4188921308e618fc03b897b0c9502d601e80b701be01bc00183d3000e03a407680e1016a45848c990b30182441c0bdd34b0372131416380b914f50306046803923020bb41ea83111eda46343c8807708ce130c8c540b5807a0f4c07080e9016e01bc00180b5218603048728d5b081e428a060d09d21ca0f5417680391eda1e447b38076816b00f41e980ed01d202dc06f806f000602d414a80c1238209e48ce803b02f503061ea80c0852b02d401e83d301da03a40038003235a4d2c0dc82c9058e492c1ef81712562080205ac03d07a601bc00180b501d24e0417683cf27e61034897417b85da0f3c0bd847f1eed05ee2728076816b00f41e980e9235a00f41e9806f016a000a05cc3e507ba1d7205ac0df01da492c00383df016a05ec0b582d2816b03b49259119021e00e489f843b07be083405880b5016e018c05c801d00aa48f423f80770f224d349cf8773029a32cc1f585590c662c8c92040b9800e02dc06f84c501720a540de875d0de202b41974295816e037c05782a709860d84311923c8173001c06d82ef06260c6492880af0c7606f465980b926d6117c3cc807682c713b422b40e78a7a153a021c1b902c500f6001803d0086039c8bb82952226356c89c83cf05da09e48e7803b1e550a568bb83cf05da0a549f99138852b00e479540e7807a4822021c03d000609fc82e403d80de000c1e98043007a0bb41e7827905c61394a018071006e432201ec03d0f224e7c223835d18f500f6a018071280e00f413c91d9090a130c8ef4043a30201bc00180e701f2040c87291ad033e0b8c021843a851f059c0a3417b87be05ac0fe40e787a601bc171820d00060a3c07390e5006e01c43c887931f4a4b1414a817b0131039e07382e3041a0b149a59119021e00e403887910f263e944ac829502f604ba147c00300de0f4c14783e921ca00dc03887910f264e7c962844706ba0f5c88c8cb5235a067c04c43e9800601bc1e983e9051d10f6177832f0d3e1bac3ae43e985c60b141f491ad02920bf421e911900a202bc0cd843f088a10ea22dc6990d211116171820d28061e449cf8fa5088e32cc14a8733073a0d9c220d309078910fe66182790076475221ec10f007206743d543e9811a01a4171820d0112018c9a59119021e00e40388791273e20d43b98cb309a60fa421e80dd2482) (ReplayFast.packedGroup 6 0x121c938854f0a7a3f4254ac6571f5e2a9c214866b15293fbe4528feba6564bf2558c485090e49b247bc8f700ce01b4558901091ef23dc238877f225231de06c93210bb925d663b889491ef1dfc47b806700d2402c80b856311cd23de033901900d2402c32b88f7201a405c2348563202a17cc52b48f780ce01a40eb81768caf019c2ef88f712ea405c4ba85df11ee01b40338657210525d62ef8faf01b201b403485810af629a42bb85d912ea4c8232bcfaf12ea195a7f1c46520f531ee1d98c7a8caf23dc7eb8faf00d6019c848909320ae119431f907d096e422c7f186569fd3182c3154fe78e321c342ba4fe587aa1e4244ec08b113925d62c08907027616c44a248f792ea23da4d5c73d1f6d25d6243847301b201b493885db0e7a3eaa47bcad11fae117c4d580d9019a01b4239848711ee49b48de85311f4a3f9247bc0e908fe121c7d7806d24be49b426190f3006e01c43c992c5013222440f08975120e199447b4975854e01b400a8023085204fc12691dd12ea19941ca8a169fcb05c47d384e904092b462398ad09fc70fbc26e80d90c66176c2ec85590b0e12842244ad180da2ac6243911e8caf2b4433584291561194e32b870d0ca51e860d487a09fc33f848af81a321813f860d4819d216115a638387010ad13f5e2428fd69fbf1c8c3af4fdd89661a2a7ebc46b1f5e01b40338fd70b0217b42bd8a69120e40ec7ecc1710efd3f5e235806700da420a7eac59f0bb13f4e35380ad09a13f4629f85d49f9708247ca4fc98bb6424a250c4a1094520d60e888349f8f008499c4ac181ae0f341df49ab81b2019c3a785d90fe525d64ba89ab04562b027e2cfc51ffa068c8144fc5835206747fd47a18f42026242bc87510ad3f0e3c582709f831a7431442cd86660b327dfc7391f6d3c7e78f834c9f6701b403390950c86420a7d7cfaf1f653eae06c806d00d2176c7d585d89f7b23bc470857b11cd3ede0368069115d3ece1cb8fb301ae0e2c1df92569f673ecc7db83991f6a01a4036914d08e223847ddc06d00ce3ee620e84969f6f0e5c7d98563071601b406b83bf248d3ed6036806900ce424c81385632109032632a80c90cad3ece034806d0aee0e644734faf81b201b403485db0bb21ce47d5c5450ae93ea67d2875c9f4f033410283ad03fd3e9606c80cd0d3e14c27d1d3111f430f147cec833117d1fc61d987f09f3708947ccc2fd05013e5e3058654841f1cc4107932287af0b7c1eb4f9585be22827c9c1d126153e4638c871d04453e3e61b857d189503d610482e70c95012e02580f501013e3600e8025005600c47c5d2890aa53e2696984568df7034406786da8b3b167499c46f78dee1d5c37d4c938b0e066c0c18c9320610b4e25582d29e7f0744089819d1e7d3e1e1d981c50392046499c4f858ed63e0e29186009f0301a40ad802701b93dee5a6865d16953de629e8f778e821c7a591c4971646126a7b9c7410ae53dc629f85f30b4a05bc9904f6d8966133a7b3c60b0c513d963a0856e9ebb1d5c25684cc9ea70d0c09b835a90f700cc9448551026a04c40fe442787661a9c05682d4882b10542138032840f024c04882068f971f2c43d4f5181c200dc0f44f4d811a0244352824905ad3d2606a80d30126024438687370d253d1e6f685af12913d1655580770b5a2a2a7a1c093011e169a79eca870cce29e279dc0d307813cce34e875c9e5b0a1c1cf4f2b86521bf256cc08d011e2b62349c6910d261a5436c4f1b8d861bd2465c2430c550f8e1f18cbf072a232a73ac69f1ce93c5e43c88109e2308fc1674e218756023404883251b8123f6046808f038d0f8e1f188fc9bdb0eb4046808f1c410bde39e82f691fb0e5446c43e39c6237b41ca838f075a2a741ef83d111fa0f8c0468091240a0abc86943e3872a0e3c1d68a9d07be0f4447e8091239a0a9c00b8029075a0f8c54e48fd854e024c0468017012200a41438f151e02093401a88fc9bdb0e541538e31002e00a478b83df07b6231c7958f1b1e220f8c6f64f2b87a202440478f1b22e53c9e19693e09e3316449044f17872a231c0138395002e0e3c0a382a7012602340488029011e330c1438f271e2e3c6447e88cf006a093447a822b214d3c9e1ca8f1b80ee060c4764f1985560ab40d4915b04f2455a78bc08d011e425c15582ad220609e487f4f15855a0aa486e4f13914a4cac9f04f11811a023c15682a921593c0686382ab23a139d6049808d0a46133271bc287198702446618e37033e068c8844e37998602340489099033a42f2718c0d301260f0400d4e2183ea07126f9c1831bdf2a2c03bc093011e01da6f6c08d0122023c8539167055645a2530c3af14c132fe35383ab011a024465f4dc18d420b526adc287074a19e4667c8831045330e0468091011e42ac8ac81a9220132fe18e82d494c308ec16b4a45811a023c5228a6082cf009c0b081670efd32ae3948caa948b291488581a3217d32e697b88b894c329848ae4c7f98fe0d9a655c3670e8e31fe3c688aa98f710a41264bd18a6213320b3c02702ce326a5e6c093011e2dce2a285a895b30eb40f781c495a71ca419b834f1d9a0d9a559c729066e4c2a54ec08d011e071253ec87d117129ee21180e693d716bc4f54a61a20a06a48574a45833a067c84d49f98dfe1c0c2b449f58ea2267e10f82210e3d20d6089884289bf)))) (q (q (ReplayFast.packedGroup 6 0x3e94298802302960aec15f42c380723c8215fc0e9007201b403387c900ba1d741db86e908fe01c43c88793258a131c86f90f521da0b7c25b83d521e10aee06c80cd08be14c47d284c3097203a401c806d00ce1f2402e875d0dd22b44173847f24b63f94038414b82da01b4012806b0296433c261847f23e9052e034806d00d644d408680e900721e82011c16d08fe0b0c0b6802501d200e4036806b0046433c79184c680470b0c0b6802501d200e403680710f264b14263802321da12dc0a5402381ae01ac0338023053a0afc15d8280829703a401c806d00d2017403887910f264d349cf92c5098e428487890d5021a22540a5848705c61754659835f09be14dc1f9820e858705b401280e9007201b403484c309720b0c038879312b211fc8a2810d025d2b4623f926287db05b401280e900720fb479087d687db177c0b6802501d201b401081e703360fb40c88fe087db130c165c12b0aad0b0e066819b002a02bc0ce80e9007201b4035806900ba008416182cb032246348b59175231245bc89583ed280604342ea879282db0094568816c8d6317a47eb44c78352131a2eac089041a1dda263c0e3013106f634f862a83171d041bd416d80ce01b4034812b00424c840b69005031640b40cb81b3098d062e0959321031606f43bf8a53030627920dec77f1251062e033806d00d2408408681d1029a1efc4ac939702da4014095819b025e062c0239077097a41fc2ca9085037a131e0bb877f11cd06f6263806700da1f2406c81bd0eba17d43bf85d482db019c0368069204204347e3902d03a21ac40b64ad1804a019c036806920421564841856115a242120b6c03f02d92b460958c76959b1a9c0574aa78e1e154254dc7190aa929963ab84d0913b01b4035873d0ca91e1e2358fe28a1b1e1c28647db850e4a1a32bc6af12cd0f862db8a6e83331c9c3a34025804a22820b8c4872295026e243922c804b026c0cc802502e10f5e06b876f077d05c6239848700da01ac034805d245a452c8fd88f701d6075416f84b7098649a487984df006e1e44038409b87c200940cc85b506d6117c04d83d71f7a05c4237806d00d2019c3ed43d780da01ac034806700ba419c841902520ae138c0ea84650c7e41f425b84c32116402444d80e507ad026e0cc806d00ce026c8418069204a159c03590570fda16d41f0889d06d6119431f907d14be1304329875d0dd21da4532409b833216d41f0889d06d6195c260846f00da01a403387c920421d742b087690ed6026a54ad3510f7922763ac8aa70bf90f860368067113900960368067004a0f8444ed01108de405a1f0cad1004b066401288a107c21d642da845f01b2033413c8aa70bfa14c4376847300da01ac03488f7096e121c8ee91bd229647ec939926909ce0b9c44e43e18eb216d41b5845f01b20334036806900ce2a9c2fe85310dda0f8484187dba04240ec2b085e714ad0f86035806d0ca616d41b5806900ce11bc81290571f66159c52f4025804a228201dc06d00ce11cc971402583321f6c1f0802508be036406b80cd076e14c413c832f0ed217dc153803b08e629960cc85b506d601a4033846f204a159c04d403b8b6a0dac036806900ce00ec84190210ac2026e532866d14d100ee03688f70986121c8ee91bd21e603a401d940327be026a47bc47f090e497a3edc0250b6a117c3ae87db0bfa3e94450c8a108e63632450c06d00ce4b8a3edc0250eba035c066817107be08142fc83b7045f1a9c1974199833211cc11743d9804200541d783b3028d0f3610688a0845f06640368ab111ee2a540cc8a9b18f6001c036806b00d217cc7da914b23f646f4074847f24be13043ae822f245a224c1ae9245079a3c1c37a865324e618ec3708acc845f01b41ec827923ba00ec036806b23f6035c06680710f221e4c9cf87db045e0cbc37692730c7603d2117c209054e0aec11792150cbe3f461718cb29f6b121c0cc4f9985064a1a54dcc7b000e01b4938847d0906498493785fd154e2a6a6c6c06d156131ee239806d090e49c42f88ab0833301b4033819925c52a9e0b88021002a0d5c0dd814690531a843ae419980da019c0cc882912f7420c461c46520f920a60cc865780da019c155c46f1fe107ae1dc906a83332a5447b8aa70332195c25b84c309824abc1ab81eb0556230c0108015004631ec0a342ab8cae23dc54a8aa7096e130c26081eb03324abc1ab852301ae03340108015055620a419783b3028e230e06b806707120ee4461846f20e1230e036806720d520a6036806710510aae03580671f3107ae2f981990556230c0f5419981b201b4034819891870d640108015255e0eb41ca8146855701b403382ab255e0f64414d06308de419a155c067004a1ef20f5c3c305fa07ac1d582d883d70aac033897b01ae01b4034805d00460a7446188291b1a3ed4824901d206e412c0e681eb09ba4df27dac0412752026a0f5c1cd03d53636035806705be0b74827482980ce25ec036806b00d201748028ffd200e3fe441481cd09ba4d52155c0d700ce008c153829d05563ffc154900085570aac1579044954f01b4033909308de421254dc4c10eb9009606c8067004a3d3c3e8cd8d0fa12a5654a84730cae3ebc5538fb50cca2a6a7dac0d91356295c2ed8fb4952b2a5403680671fa2420c7f8c47b20ed3f4654a80d900da) (q (ReplayFast.packedGroup 6 0x17f281bc22b20630ccc1a6502f8ece1bca810cfe90ca609b437b501d844a3fa280cc6090d6e19da80bc2730de9402e199900aa02b3c5c1a8501386420b42808c2fd05a140361338654a01708941a644eb89d613dc37c50078e7a193a802c491009e1262800c4f70db53ffe3d488be9ffb008c51d4ffb86664cb27fcc4b709d6153c2a08ff58a7e3cba263c4c70aed3fc627585309fdf03447974fe584e20d3c1998d489fc707845d34fe1863a0a041ca808091ff0eac47f4fd7830630a27eac13500653f26333866b19f53f16333866b18593ef679784eb09a13ed65d38fb38b022e027d4c5bd1d0d3e9e33386691cf93e9621584e488031c8c200416f82de17f27b7c0231499281e0118a069ed700b401782a501b63cba207c179081d3da601693389ecb148406e4f638ed21d727b0c7190c9d3d662a380329e9b4f9c3a34f258ed617e2791c72f0ec13c860958179038d3c0639c856e9cef22240244e6b843a0122202c405269d366611082130c5536362a4803299671c64386856e99274c043b04c7b883e3d9a63bc1050a612f2e3c592fc95a313dc36b4ac18c162a02558c72b0d5e1d7a461c22511852a0639b864e94af0cb41a949e59dce16ec76749898b7649624acd28d262124a6207821d27c122ce45987468cff182435b867e91ff0c7416c48fb8a42108426848f99fde4a2a47bc53b0d5a23be44188bb0ec123160f088b0885b10b4125862e91870bf416c48c18cca3b62456c81f250d22860118988913708fc3184895985e199c61642f1847e18aa10cc21905e20a92448c1e11c752226989876090df0bd436b485b8e5e4cd204bc0e3012d213e78a8f008bab018c2ea478788e61e1a414c47311ed1fb632e88fa8b3314d42cc47c78d3e3d623d0c0651135038607088908f27001c444456b810e1d343a7808b1ed64ba47b480891ec64fa47b094451ede1c4c385856a8a5f1a5c2974791875e3d32398c2f11b311bb60428089127a244c22289348da71ac44f846d184fe1bda358c0870112103a2cec4fd05ea03722b5c6430cb210ea26fc22b0569135e26b89630d2e25aa26bc6a50d362ada222c40d0456111444544c79eca32d2205c70f0e950fce08b877e87db183434b862a87bf199c3308ddc87b71cc4393872d1e110f5e33486630cda3bc21ead2e308e62ac21afc65b0cd2199c73b43099ce223e47354211806e0842175c56b266d049e093859c859714fc2d242c38c2e00ca15fc3f5081508be3b686f88423038479241a9824e168499c404381ee010a0d1c4f51fa905c634c861909621a2a0b6c3b3029f1dac414414b842209aa04cc6d101b61b4a012c055015d008e011802508e601a4033846f204901c6095877e80bb16947974047a64a1d7a01fc7e10c9500ee0e680ef108500e606b80cd072a0cba012c02308e6008c012812b0072158c01d877f14ae160422f80471f7900ee011803908d200ec012856302564c843bf812b00d2019c4738a5302ee07c44948c9313c900ee01280390046158c095803b007e01742f981f106d624a499085af14a501763bf8a570b02011e1cc8a68807f01b403488e70aee16d42f980468077158c095806d00d2019c0bb88e70aee16d402385cd0076130c7e3803e808f23bc7d78581120d00fe09580671f8a0704462403b91ce04ac3d14039804a04340118067007241040e6803b09ae10d426e9091029a422c3df84b7258a41f402384c70972402201dc067004a04ac034803902ee4104011803b06ba41c401f846520fa130c80481a9118a2b040e4403f80ce0094095806902ee4104848814b11de0f5c300403b91820734033810d00ba234401d937701e2038c8488171201100ee035806720ae0b7c1739067212a228437688ff071619b44834039804600ec03387ed0046009422f80d9019a05b429880390eda0f6c7d4403988be03640668025004605b4298806b00ce415c08682030336068c804803f0072156403887bf0f8a4b149b5809901ca419c37690951f6609e407a904c80e3019c06b8071029d00e60338023019a00940b6820301b2068c804819b1f92009401f810d00460bac01c41a380ce05c626188c282db043403380210bbe17cc1b5909303aa138c2b3803911ce1f1c0f8886f1252172c2c381972066068c2ca90090972422a04dc70f0e3a0dea038c30920e100e60ea85670299008e011816d00da01c404d82bf004600940b6803902e201b455882cb096e121c075806d00d601748fd822f24d20b7c54083d10f221e4c962884f058649c2165c48721e50b0e0ea84de82e301b40348170857f0b2c01242bb860a0f2a117c06d248901c603883df01ae033434f822e80e30f7c17e81d700da019c3e4845f019a2ac415f82bb00e207f215dc3b305750afe06c80cd25620edc29842bb80da2ac41ef82fd03ae019c3e480d7019a0cbc1db85231f4e01c61c4848700da216a01cc06d1562130c47b402382da0094011807100da00e486080e1057622b403690c101c20b0a15dc06d03363f84010819080e301b4242847f2376130c8da402380e2008a0a5c5df0d61008e0a5802302da0094034806d229204340748bca8297008c012806d0042066c0ce80710322463a038c48502d9008e01181cd02da0094034806d01d200e423f914500e2130c3c990a1258a131a011c16d004a117c06c80cd07da) (ReplayFast.packedGroup 6 0x24c96f50ab8a2e42aa7bbc74f253e3dda991c7bd26e6006a98ec4ef0bb54c36329924119d549660c79258a6170ba41504f778a8a3dda8a5d24122954bae17482ef0d1946ae02d8628a25f44bc8d5411f823e326a971c1c526f6072296fc3f700654b76086814ca5b70c9416c52b3a56631ba96bcf4f00351e2e3c5834ca45b1c642d44593903e22642c983a087b70f6c91652cf9f560daa966d14d0b51115e27c8456a5931cbc3ca48358ace20d2961c11300754afe8188ecd0f2931fe3918c7f262d4ae61439260a56f1cfc94f871ea56b37642de8dc6a26744dc89952b399ba0a1c69d52a38d221b1c14e52a186820d0c019529f868a0d1c01952978db61bda94ac81b0035463e391918e808f1c8c02352918b7a3a32942c18f0b514a0e3b1931307452ab67a9835b068200ca1f0caad07c22a3293fc7410a920d1c38f5279a51200cc09a8550a4ef02b4266488991120e8a8e0d1c11736170c5c75273974a49be2db8b98a4d70e7c9898764a4d3206445c52678236047438f526381a208120f6c1ed01b9498673593e0a4b70cd41998d468147028c0e252598a9a1692925c69b0e9a2122908d21109993c7e3948f1ea4674ca491952418e7a194291ecc9b0ae948de39187291b3d48d632e86671a6548ce20e851d263e155c2a092330eae134426481b9259617ea919c6010bf206e496584caa45f008c4aa522d8e563a9a915ccb7045634d2914c3f508b1488669e866919f948763038676a437197c78252198b6a4c42384c22b0e5e40dc8e583331026162438452158a3a1412909c3052249484627a81daa40f3e743b052038e6e4bc2900c0d10bb947fe292851501b947ee8fd8e9123fb4c145d351fb8afe47ea3c7c5b50f1d47ee72f919f174d47e62be8b90a02b08ac80a88bca3ef19ac67047858f0a22f28fac541224147b639e871f05871854161430d8d3e107418651778c2e45da8f4d3930c9d41261e2851f209122ce39188b29e571a7c28f8f2a88030cf420088b89e3f08ac78f853304560ccc1a6881110f247963c2862490ef155420487cb8f9622f2382c877065a0d4c1a6812b0e0a473e8e78554a2bb0ccc8ae51e38a8215425c6c57d171947869448241882e1552119c233048200ca8efc73f04ce18542258654a3bb1fe441651db80fe125a079c0f30dc60b8495645018e521402195c32b0a5a1bda8ecc72f0e6a3a62433c4a910ce172a78fc3331e3d3e861828fa0a3ab02a40e451d386661cd443e480d901a19e28e8c6bb25593c5e0738f170efd473e2048624a3974c449809030a38f08ac859515d845645728e2c4170a9d47062dd85bd171923be47791b78c0e19e28d3c5ad1d7d468e383889899cb16b4672519f883a442a7b2c5131ec946762b9857509f217628c9c0d10bb5463e9488746a31b01540e3518b8d5a3c8a8c4c72b1c8d45f638785a8a2d71cf48b5517784c21952316c60b0c5945d62279006a2e31cfc8b5516f8d3a3fa28b6c69d0c6145ae2278654a2d31a7480e418b82aa062a8b3c04f050120e63058838a2c30914318515d95ba0d328add2e90add456630486b70cf1455e127915386661ca41b25151996a4aa28a7c4ef095613228a6c4f50bb52f460468093019603545e848e1804623828a5c4550ca5452630882350c5d451e2be8ceea28b1824355867884cb195432782650dad342e597857b16611f7e2a787570fbd34066808d190b6e342a680c5bd0b76340289fcb350afa2cc289dc66d19ed33e669c866d19f144e6679866d1a4144de2be858116f544d60658205153944ce5bf857f171d17b689992550bda46ca899c5e70bca46ba897c5e9246d44b68d892530bd2495a7decfbd099d44ae07d8530a2530c141e251278e464cba884c58122124c145c2511b8e7e099c30586508e0f14cc383911aa24b3e843b051238b863f7a890c6550ca213ec22a511f8d4631ea88ec12b265d446e98e8554a22b14f421f51138d463d9e2148f66a2231ab433b86ff0ec13c069c184949cf714f47804e6d9cf6199c3368e6c9cf73bd43358e7aa12f0c1484b510f80a202ba886c8ab2515442e09d8556a21315f42c08e48a20f16c46314fa98b763ea2882c5b117d5440e25e8556a2031cfc30b871ea1ff3b042d68edc9d2f170c2dd8e96a1fb43dc75c85af18a143de2d685b1188d43d687a8bdf0b5e343287ac5ad17bb16c45ee50f386664cba878cd830b5a35ea60cd3051c89305e60b85ad183143be2f183c6a1db4a242a750e1890211ec237925ca1bf170c74850cf8afe3a42859c32d10ee0d448598624a193388c2d88c1ea18f14fc21f50c38c2208d431550c18d3a3d9a78bc40902563c5a85fc73d0e3d42f63358e689e2f3c5c45e50b3881204ac2aa50b19a4616c45f450ab89ee1bda2f0d0a30bd61784853c3c71f3a4c42851d28b1162228c2f18958a14304ac990509d8a7e426e02d80570aa9406635b901926d2259a84cc69d205d3cae3b68f2aa12f08ac1664f619ec215ba1e5c2fd0795425680c93690ebf1adc395875e8a030ccc44c8500a12707845e5508fa0ca4002844c5bd0ebd41e62918f24a0931aa48244f179e2e0d4a832d3eb0df9418e39c9318a01b182c39f900ca0bb08ac7fdcffb2515415e29185fe8797075c1e550558a461bca04ac32b0129413639e844f0add412e28f86f2a0930bf437b504583f2))) (q (ReplayFast.packedGroup 6 0xa3e29e877f0a9e016414745078a7a141a9d7c77f275701642a753a989fa47c299bc613266d4e963518630a7431b0c1e752e585ea0a92962ccbb250d4af62fc81050bf9004e36b80130db14a8e5628979045626ba8f8c2fb0dad47be089814ca2b7499c0a3512d875a0712893c99f05394476842859520fd065e2c3819688df11bc23990329fd74de43d74f2989120afa147c117051d3c9639487271ac1048e09181608c4f189c5074cb987661a6c7b14ab1966a2cc42de8b4094fb30c461385bb184906363b4860081e303c40c64a6f8bda44b2534c04d25c921fe07e820489e713cc1fe87b88fd318ec07a87e910fe19ba52fcb79175e07845884a538d3a1e9a46dc69711b50da6030806306d100fe2ea803e90cb1a84432477ba7461dec29b92dc9437045c0ae414b85f2052a507c05b049910062be840093af14a479249c98c2a114432a49c594fa1d8a4d8c74f0fa9267631484b72545265e30986508df70ca43b6916f0dfa1bd4315863109e2183436d86fb05f20a041ca804f091e02024c6c5490ae925d6965915a92471cbc95f491b8e5e32e49884915811e04149d2490d817207f204ec3ef09ba019404581d1286a4fb43ce8f29258a128c9e281830139241e6b185ad1ac9239e0ea856125b9110e26e83ef08850886150829d04421a2a437c68710dd0bc634d860d05e1236e306868c919b4f0c41643e18e4e4cc21bac12b0f6503ae29f93b681b33fac45b4021866a449a00aca3b0e1e03647d78739002a4c0c9d9401581b21ce47d783e12642036401080150732051a06cc98d1476233406c85b11245036651d80eb120e15f49e088cd147603ac483858101b21d0439e836b0bb20dac2da87dd11b60dd44e489bb0846271246dcad714a2108c468c65d158d0dd6035806726223e8c45f82fd10660a041ba8225239523360758907131a1c3c46888cd260a236a468ca3b0afa4c0c47348cd920e1d0439e836b0b6a24344688915133a23344cb910a91a34c14468491580d6019c48a490da60a2432449d30104e103ae07588931f5e241e51d870f0b6225149818906922b3e8c7cd91ca9127263407580d700da01ac2da8893122a1cec39b8739077e297c922863f23dd24561b58a68912703ac51d855927560e6451d855927651d7e51d8a271f5e1ce448a40eb931a03ac2da875f11260dac5044893931a1d7c07588931475245650488938b7a28b23afca3b01d6178c39084c50e8d0dd6983891481d728ec4c687210e1a03643a388a3251a03ac2ac891b0e7e176c1ba8a17145a1d7c55880471436288435486950d1616b42598a0e86eb0d743908747115620cc035806900ce0f1c1e2837523e241cc449914292371c843a388a3251a246c4d893111301246e51d87210b6229bc4c6870f00d2019c98192bd123605dc199911c81d7263407588b3145903ae52980d7131a0efc3908747115620cc45188150046019c45989d713620ccc1b39071265e04341e380eb12ea501a529c8b314a529be459890c94a71d04537498d9476263452985ad1519294e9d493a1275e28ec2be8a53131b28ec9d793a1131a15f42c087dd083a28d24c6c98d275e1c849d4890d070a275c19993b8a7534ea445993aea787207c9de53c1804628d49dfc70f263d294e2d68a52a77b0cd41d053a98b6a28ec9d083e127661c3c9d453b9a1424cba9d4c02126424ea42d253b7883a15524c6d3af14764e844c6857d080226c29dac179279d0f8651d83e10b7a16ec52953b3921a16f447353af872e0e5448353ad88463f029d5caf50b7a29a29d4c13b03214e869d0873903ca3dba9d0c73d00464e840f28a42a7431c3c2a781e5004610a432e8a3e938b19744e249979142108c32e899687931db41b940eb81d603a41e44a3b80da019c0118fb914754e7e19b8364a73b0a0c168539b8d421db419286f4a733267c15253378d2a4cda9cbc0ad052910b6353842c8ce31a8c3384f6d8d323db29abc6a526ad3e4e0e58f929153021c4545395839a4b72191c323062a03729c7c04d01014e3631490c308294e2e1d7852aa7130ebc3ae5387876614aa9c2c2ef1e6d232e30588caa5eb16ec98850658d1a1cc432c4ffd8d3a3ff41d882430c561c6c22e4ffd9ffa4006214869d0ed6148c83286f3218218a4264860d20013ff69b5869d21864bd4214935d0c6218a411287190e361c342aa8135270200cc03480d7077a4dc47fe5381811a024c267537f811e024c2d4497b905225ea9bec1571fcd4dde0ab857508ae15ca9b9c7590df94dc6137837aa68716b47334f43811e024c3d68f4286330c6436386f6a5eb1a743b692f526854dbe39f826722414d76307935ca6db0a1c0244cd98cca33629b5c69d085e45829b4d38100350f6e39183daa6cf0eb40fa81c8a6cb16d42fe53638e7e19527fec8a1140e3dbc0118a5113763ff48e583331ff6179c3c5535f8a7e150c99c535b91fa04ec89a53578c2208e431552919d2e4a4475c4f5d8a2e3d729aac547080d4d4e16b82d9062e0a92996c13b03e217f40e081270aa104ce1d881c9038a04cc9964c9399264f82158c28705614d462e687ea8f7b4dcc3de534f82764c829a4c4391d5d4d1e141817907454cfe15483c49f1b106c7c653378d861a3299ac2a900914cb60478032a64b1cc4986484f8eb20722157c84f240a434c15791cca5bf) (q (ReplayFast.packedGroup 6 0xa1c36d80d301222be41de844884eb0e0c04e42738d3a1bea0b0c0e5013a000c01a80d501a602440b0838706520c745728ad514061b545768979050e1aac82f921704ea18fc8f3416184e6000c04e838b01ca09ac190897915aa00d4572809104da09ec0b08287140509ce001809d01ca09ac34e84290c6109ae1c58ad501a6032c1978aed0d4a08fc3318631083e293a072c09d201a000a04ec003013a03941f1860b2792034c065832f04f245ba0b0d05b0c7e413a072cf3b0006027413f803501aa034c36d826b02c241fa04ecf3b000600d4049808d0122023c13984e315ca059c501906b20564164801906d20c2407c1458287051a039404e44e3800609cc01a80d501a6165c36d826b0c6a1d9c34e86f484d7034c001803501aa1b6c014826b09c64fea31ac0d301aa1b6c5678adb15961ab483a4597806a03540698ac10dae1a742cb4161800600d40b08acb09c718fc27145978c161cdc32a826f1fd1123e3518fe884e709cc24742af811a024415742738c6a18f413986a30b2d09ce718803501aa034c049808d012200a404787570eb21da43b382d50f5a1b5c2d38ac104d619d4579897f15d20c1413946758d2619d44b0896913122572349c0910b562b3c2248ae08ceb024418287ff244e2a842dd8a828c7b0e6446c463587c627741f1803f0d46254c01a8a1f01aa034c04980910b2e1d9c5188a2504ae1ffa2cbc27d0f9909ce1439204807f02340488f108007000c01f827304fe3cec247c08d012209f416782af12f109ce1cc80170196020413993190e1e3d242a791cf091e1b421cec093011e45f2139c2730732005c06593bf010109ce0698e3101aa032c049808d002e0244047874b073209dc3ab87690102004c3d6868f0b4e4fca01fc38b007d07ae54c85ad14f100fe562803f15da196c56a873f04ce09ca01fc003158a024401f933715aa197c527807f121500fe0018ae5007e07ac1bf839c88931adc907439d940609f41bcc08d01220de419082ce86f302444bc92a3050e47320f5c3c301a60ef201fc3831455000e001803f03d60e2c56a41eb800600fc0f5863d0c7218d4224865f0cb60e2c5278aed1e562be450180d501a6024c048808f077a4164836902b20ea259c1ce86db116e0de444c87190b2e1bbc545444987162b12001c03f03d6138c31f800308922b2c06983c102c1112604980910891000e56d89cb0e5e034c014826b01aa024c04680830122023c35486db0ce6000c26e83c107c628649039003205641640e580e305c60f32271c0d3005209ac1e0905088931a64347437981aa034c04980910d25058606980d5012219cc36d816120b219d483a4161812641b201fc0d3007e058439f83c084e7035406980c882c311240b08273029200fc0f580d306f21c642bc83c10716024c0478a8b14da159c846859120690de632a803f01a60de2224c03f01a6024c04785a90e1e1c6432a837984ce0f02139c27300ee05860b080d50bba1cf44574161807e03540b08bcd0bb212841bc8ac487df067c0f343799cea2bb43348a4f0a3a12620b0c0d50126009c04781610bba0de4916936284e709cc01f80d326e909ce31981eb0126023c80d90272046165427183ef0946211c9e384490aba409201fc1eb007e0e2c0b38272894303542ec883d0bb909ce3198093011e41b481584a1203e09cc83944a18e6e4bc404980d500564b5c04787ac84e70fbc26e859509421e8201fc63303d6035406980cb0126024401f873f04ce0e249b1871b06f641b482c90511f0213741f78fd10ab24ec201fcaf90c6607ac4ea872f012602340418091011e0104515900320da40ac82c84dd100e26bc199803f044a1e2c16691cb257e038c16e8834807f201c0489059011a411c95182cf02ce09cc01f48078722242a020c38307c500fe049808d011e400c836902b203e414482383ef02260b8c1068041007d16ae4b88ae1050e27fa0f5caab03d6201c9bf8a8b011e40b42d58f0720d5201e069870f0e321954403906a9e0f034c50183bd030637b44a44aaba7f22aac0698029072e0e2c13590530c7641ac783908695572b1432f865b149e2bb43e4c093011a147c34f84cc8b572be43e480d50126023c55587ad011e40b40499085223a16f45458a6d0a8a16aa9fdd0870c76414a9fccad503d7034c1cb838b03d5473e06a80d30dae352c36d507f806a024482d809320fe421c33a8ae515822b2a381c5330e06473a3eac6a10fa92a6e2148a9b0ce13726017854b032306442d44c05980a37249fbc5b1180530162d785ad1809312662485b11d754fd660b85b10b5e38529f9d31f083a15047de53ef83de04ec3f84295882e12bc14a45cf8956173c2d143158d4e0c5419191ff0956133201ac091012600d29f6c4291fa63fe49cb53eb875e08ec1685207a40e0f1a9f4c8cd078d4f9e32e8bb8a7cb48d469386611a554f8e0fa85fca7634ec422453df903e4f3a9eecb3f04562ed29c2d3850de549ce36586f4a38347049398baea7b31cfc1bd43a5866a0a1c1d250118d36184c34648ad915a20b22cdd287078a0a0c80844038806166c79753cd8a7e15449e5c6490b51092635282491fd14f2611f86a50c554e1627e9384a78b0a0403f839aa7871d6c0e253c18cce31529dcc53d0e8205542ba53b38e9e1d727efc5bb1fbd3dfe08681cd1efd) (ReplayFast.packedGroup 6 0x18749de446188c241f4236926488c3118423390908c5b01ec24d45ab98b616bc76145978d420c849f544e3a516364a250cf7b16a111261da875c87731cdc1c3c6c3132d0e062ec821101b90de6080938e812f067c04b42af99e609c46db41618e5a4622099c47724d9000e0ff800281cb14f485f401f891218a2001c00301ca04cc00f866b02c109ee11592b882c3024c1868630803f04cc072801f064205841d98378803f04cc048801f266e1f241c041eb90660f1200fc1eb13360104072801f0712259455c80d3012602444f983b9050e3c6413d41eb8722007a099c003055e199c0ff81eb0266039400f85af233e24da157c0e5055e007c072808d011e11240e081f1070d112609d801e81cb01dc072438180060e045208665156907ae001866b0cda2afa099c0031496199c52040e581ca000c04981ff061a29e43358a3881cb000c2248a870cda198451c911f14fd007e0f5801f01ca01dc4c940e5803e165c271800300ee19d4543866d0cc228e43168a7e803f007c2cb84e3000627fc336866113c6447c4fb401f803e138c0f584a0803f007c2cb80e50f22000c27180350b56198409986a3119504ce046808f038224ec5658e3712d1007e27181eb01ca007c046802b002e00a42d7863d135204cc4a0463d8b5e165c0f580e5000619b4330863c8ceb090c2cb463d811a023c31e89191342262c9e18c7a8c7b050c493893b048618b6211862c83ff1a8c0ff459789c6165a2d5c08d011e07044a085ab1985138e07281eb09c518d694592fb250d180e046809114c1138e00f808d0056005c01480770c06138c099892f0b5a18d2271c9930b5a39d44ca41eb89c61f240f546359cea24ca0f5c4e303d618c403b8a388c6316b473a8a3c83d7138c1a580e5000602340138017011e19ac3188077028e4f0c73a81ff03d518c6046808f038218c449b869d03fd18c603b86038b6216bc73a8a748b4f108c3f145978006240c336866701ca290403b8449011a023c2d78937278610749c044e38006240c33686670696039447a808d004e005c04784e3028e4f0c0ff44e38ee623920ffc4292701039600181ff09c6165c0728a4b0cca444c567459780ee07fc2718a8700062afc3358a4b0126023420e84cb0a3a0e1a271c1ff00ee000c049808d0cce19b433084e30892290420e84cb0a3a16b454c44e381ca444c52340e58d460392250c0031352199c33686611336262c88f89a088933cf400141ff819639d410281ff0eda0eb40658093002e1a7c186875d0102006c9b487bc855b005c01482ac873b0ec40a188fc870f16b45524381800619ac32e8a4686f316bc49b42af8b5e250201fc08d01223cd2001c03f00063d12156c321049909ae34f904a84231d3c06a8f428007000c06a802b004e005c01482111f1207943dc4211842200fc001826b072e03540158455260a4b1c13ac759226909ae1cc80d50056000c10884550e6e00fc01380770a7a467414783811935084604680771bce1d5c10393f2807f000c06a802b007e20f490187b8807f39d401f409d86421bd201fc03f12f232fc108403f842237b44a48a03007e09ac04e8ae484d72bb457c80d501a60234048808f0ce60a1c35686d722f2069c86d421181a60ef401f809d14062b9457680d501a6024c0468091011e2be436b86ad24a243ac3ff918712f216440d38a8b1292169c1d981c50d4e17cc266409d8d32081a01fc00301aa034c015808f0f722b549a88a8b007e39d4576865b158a00d457286d50d563d1c0698093011e0efc9288591230d00fe73a837f011e000c06a802b0f724d445458ad501a60234576865b158a00d457286d50d5602744bc823f0d4a23fc01f409d8c1226bc501809301220cd41438d5b0b22487a001c0030726201a003c287250e4c4c7914003813a000c0038389121500fe352823f007e3fa4135409d8006001c04e8a2b04ea2bb44d789d501a6280c1dc8211055a0bf41e28df311990ab64d78333011e0ab46f9917a855b0234048830512f20b3c112828d9e9606843c542118006001c04e8a2b13aa034c1dc827515da26bc0488949051a0844182842712f108460468091240a0b3486e8f1504210a3651589af01a6032c046809105fa0cbc16683b3044a1a9c16b42758006001c4d7809d1456034c00b802904ea0c8450183b9051a1a7434a824d06f22b92146c9d5064225e417e809301220a3454582ad050e2b9401a8691158a180c3848af8855b0bf4962428d8126024404785a90e321a445728287258909ee0468091011e42bc8b982ad1e9509d6001800704ea02743ad89af13aa034c046809114060ee413d82cf076608944a48df31e9509ee4d78093002e02444bc82af044a3df48188ae510160a1c7af928684eb000c003809d13aa26bc0698017005205844bc8a0307720abc112824d206200d44058ae503773d7c9b64161811a02446e0409d813a000c0038ad9129216bc6f7409d8006001c020839a800f009c1c583990082034c06580170772001c0a381fd148a231a003c38b073202340478007038204ac03b84a11cf6244446c88cf11da235447482710b86256440540078082001c06a80cb040a20f43b4874b0e1e0e742ee85f90aa2153c0dd84c12561000e04e838b0005039620f93808007000c0b0803f01ca00d406a80d315ca2b544bc82751406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fe437e491d8ba60ecc1d785b103ca2f642c087a88ba7151478a85a50ba616d45b983b326fe3c642d889cb123a12cc0f28c0b17fe160402386a90d5a0af46064f198a8a3c542d285b51e324ccc19a88b7265642841a74f198a8a07946db866b087e375278ac3b30c924c82789cc690b623baa788cdd91e0f16c46074ed1a5f64a2a75dcfc924410af63ac875b057939063ac883a857b0af437a4e379a362f840f08ce88c8f1d54323837a898b131498b49a1866e26849884df383ae3f0a6f7c6a905fa1bd2499c33325923e8c1e392ed069e4e5407782df1fda1f1200ac5450efe00549dc8933167618da6f3c0ab028d3726344871e9b831ce41478574802b15149bf877f02de00546894b7597562dd40f08b0c91233ba44488c6486db0db41dd489391264cca6bbc2251e9506760ce83c69ab74ccc692416fa6a217340b74d3b8e221c5c38e93989a733f1462b4c9da79e0e7c3c38c9d1fa134c638d87110e2e1c744cf821925ca1942694c7290e4635da68fd2911dad344e098813d00652b362658acd09910fbe0e583ee99f31cb48444cc3895e372265cc76f208929a63b793e293471a9c4d1493b8eda24ea41ac6a7106905960b28a688c4f1d3465c4217842e189a432c32510c9272639e89c890df13dc4374bcd8d422f3221bc697086d32fe34a93a0994314f49d74c9b8e9a1c2c38980990caa13ec3a792e923e2006a26dc6a126a503ce26d80f298f71cdc3284be58eaa4b8a5c6cb8d17452f361d592da96770d1488048fb8d3a4082050c0a111f52bce7208e5d0b7a394215fcceb057e1332574c05726290fbe07183ee8f0f07448f74475891a0de60b9837888c31e1c2308ae908fa11d48404ae9a4ba120c83b446188c2497a570c7690bf12b6e0a0813505852b6609f877e908f211c68f85ad0b62344c5f2934f16752b3e350929c95974c7c38793188c231a8c214935d1f821c6430885551f4a3f5255fc42922152ae640c83648427084c9724ab5875a1db49d947d587661f52555c1e1214d2a9634f93b295431cb41e28f9d0ec5048e09181210aa12a6627e86d6951b1cf42278f6083d707ac45549a3883e226a423cb3b134634e41cc8d3b19f2211c333911f1a512a1e3ee84b709a52a0e283877f0a7a28642a749a3934641e253fd39f111e4a1a53cc5411196090253ac76b20ad269621490c093471a7c3b589a3134a148c512860088c311849364a6d9dae060c6344a6194c23c1435b8f0a94c31ab43578f028d573c2478786ab1e19291e35184af0832133a522c73d0ae929063098617054928f697282ce947318349d68ffc94631a443458a2b85ea1b62512d3850df9287e0448fb0858b14fc2e6935102f60fdc1628570943317e48a885fc93ff182c85f4103820608124fbc575022e48f21a8c33506a127ce98483648c5f1a5c31749e3866e22624eec7ed0e321bba3d4d317116622ac2f187a893ab154409585eb1f85272e39189cb0ec622cc45f85eb0f51268648d88b7117e4cac40f8833134209c24e5c5b50bc61fac4d4c17927d126861e38f3f0741266e7899316932f3c9c44349958b024c5a4c9c57d0331262e7418e690afa393a4c4c6690cce3a0a4bfc76d0f6925c60e681e692d31d9c04e49658a7e12cc9e58554921b040c486429f8c1a1fb4351862f1eda084c02982c1053d258620f93a489eb13d4466403d807a11524aec0cf03f9110e35691b680eb01d422140cb8196080a4a9c2872289250608e8f588cf319e4667839e92770eac49bc6a1276524ce3248b72925f1dac3da4927a5424b5c38f43d78d2212f416b4309a5223baa14ec30907ae0a7433586651ddd0a761eb829d1df5246634c8fdc92231c2c3d8429d8c3e0f5c90d417180620a7415182f502e1240e34f879a91eb14f42a0936e8f6b1d343da4415a71a430c26c841522c123b681893011e451b1e3b686a1064a1bf20c4c6c70311235621585548e4b0ecc0e141bb83761c8c3928ecb0e5236043938e8f11aa239622782670ca5235639188d51d8619ac72e48d58e461ca46c0872522363b2a0ddc7250e461c0475d8ecb11aa346447286c31da223b48b782250f4232841a6880b0376374a476c7231d861c8c54887251d961ca46c087271d1e2a343908267139219ac72e844f0a5245dc32a900526fa00ca474c3210d42516a472c7231daa1c9476587291b02099c39187251d961c9c74787210cce19b47618e5d089e3e5a46ac7230e520dfc6c048cd87ee3cba465c02f003a051a463c51d09a11b7e36f86e1247111e620e84d088c3118423c908281771d349d480ba908f34c43308d38879b0b8c1e6484182f216a424e9018906b1d3c9c4445d87621172403c0ef25591fd61b385612621156e9e781790ab622ca3f6c4b308b50a7e05780cf01f64bbc14f47cda3c200ca3e4c4c9099e03ec05740a9815210ac26747ad8d4e49da3d0c6a5047e3fa200ac015259d13a61d684e886bf0eb41f3430986121fb41af8e7e8f23026436c84f70d211dce25686da8df70fd422a467585ba19d2317c60d0c5d1b5634d82d88c9b041c36a401185ea0042323c6470c9a1c7a36dc699079d1b5617793a68da3184c343865080231a1c152400f801e00440a68c9d0c951a4e1fc88408ceb0aa4185463d85ca0a443fa86c0880713d420143cd81120f32318c2a9111d04b6096864a8c3b) (ReplayFast.packedGroup 6 0x207c40c8365193a0d9a0cfc2a70ab203cc04b805f01b200541d983af17b216bc678418b875e1d643ad865d0cca33ec67a8177847e0c848b686f526ae0fb43e784c314790366394833715a60d3c405932b102a3d7c4169153279e0f1c1e282df1f26044c077814d193a1f14063c6611fd9017e04b80150eb2017c41e803701e60ecc1d7875b054e01c406c818b0efe14f40738a190b6a4ccc85388b703ae4cac30080c70cda199c0bb8a7b1fca335a0bbd2fd19a5031e2da9333117e20cc45c8819116e4cac7d182fd214e075c0018559018e24cc3cc86f507d6334c3658cd881b337e466e8bcb25fa075c40585fd251a4862063cdf719b60364988409781e60ebc02f83b3002a20f40638097033e16d40bb807111262fe42d78d7e833f1d642fe81d700e23f0c0bbccc70b5e2f5201bcfbf006d05ae0eb90a6806f26ac01b836b0b6a0eac02f83bb00d200547e3806701e6177c2ac83b3075e0e6c011816b02ee04ac2c1885d10be4d343cb819f1ede2944450889313bd067e2ac8a7b0f32067c0e88ad711a22bd20e8c02300d2019c0e88fa301de501c80f8787205507464da8981112627420cfc19f214e03844da419f95de2bd43338ac682d7017c1d583af1fb20e6a02fc38900bd03867e183c710564a3499980fc80bf017c00a83b3075e0e2c07040fd9a2e16bc5f440e18e8214f4650877f0256051c08b85730b6a038407e8893023504a637083c482372e8c085c5af161d03f657d85af1665038e4e58bea81c3275458840cd8506404202fc38b002a0ecc02f89eb1241017e1c4805e81870a5c347405f875603f4061875900be18042da8741002a0ecc1d787550a7a32843bf80e7051e04ac465840901c21e7c457929f09124a9c41c861301c6099c32393d3050208940668b65266622dc7368875265622f41a98cd6819b37442d78c0e81871d047db405f87660eac06180cd00be07f2074c1570251030e08581f7075603f40a883b301861d041d787550eb21d6c29e8ca10efe039c14785751196038494f8a250c8e03a408d83df02d5062e6e985af182105ae6f4865d1bc1046e6fa8deb0cb6378a085c3b307560e240fe40fd87660eac3ac83891239038693f8f79028e038494f40f387560ecc00a883d01e603f40f29115182619ac60d40fd8b5e079488a8dfd0cd6385a079cc1f0b5e3872074c70d1f6e14f453d84d9022e15cc22b8fe681c71c347db877f194214f416181170ae63f9c2e88645057903861fa93b881bf17f40b5891c81af01b424c8a0680bf05543a0806b00da035c2ba83bd0e3a062a01bc05f006e1d647ec8600818f35142d78bec812f36042d78bfa80eb08c411e8032806f017c1d983af07560a9c14780e7096e1d6454185f30efe32842ef8173098615643aa8075012e4ee41dd8036812f04c429e855900da4a9c063836d006f439c0e880df204a44c401b809681bf1e1c9d187d707de46c203ac4c30c9204c48b29195216e40cc071803700ea4a9c03680df06da460a06fc53d0eaa031e00191ec80eb40cc2ac919108de01d202fc01507660ebc1d587590ba632843bf80e7028e045c08c805f018e130c08590b7035a4592063c60112ba0ef48c1405f87560ecc15383af002a174c3bf83d901d225743ac8ca1028e045c08585f90ba20f4c1de81d1005a232c013887b01fa3cdc043811b0a7a177c3ad883b144a031c06f805f03b6079488a829d0eaa0394520901081bf1b6426e8a44818f037c3aa875b093a031c41b82570db21a1407240c7a1ce067c063831124a603843d28853090a142202fd231211649ec93a805f01e5067e0e881e909aa067a0e8c1d12281067e8aa909103a2067a26ec755016a1b620f4c087033e4244812906700c21b94286419f80be00dc0f4925282174a942f540e98efe32840a3811b022e042c01380e70a7a15643aa87590c0212dc3cf84c3108a4a9c05a91ff05b603a489891c32082431403081d109ba3d42074c087033e072c85290f921f6402427080e9108521163bf8ca1028e045c29e884493ab16bc5d244dd8eaa137427091bd239202d495341e989aa07a24e5c5af1a31247695e81fd0bf9174e1d987590756174a422cdc1115e1d041cd45eb8a7a4aa42a745d3962220f457f8b0f098a22cc0b7c1d726c903de07b81fc802b1d6400a816f0efd008632e8d1a802b00841d583b3075e005452f9321025617ac588891d0b623f0c6ed401587560ebc1d98e411e2a2dcc0108f130efe04ac00a85d30bd730842d88e248ba70ebc1d985d318a62fac6088bfb04e20cd4394932b265e17ac42245d3875e174c48ec5b11a49174e2d88ddb1b1209c4405932b1ebe20b49e781a1078d00862a28f150b4a2dcc72083ab07660ebc01090c90ba624742a285b1181e27545f4491d8b6a161c2ac8d231bb226846c38bad002b15142a783f70eaa1d640f280148ba72dcc2a28755075e0ecc72085a50b6a3c442a783f7264204ac2c385590eb2079425e85d30b622fa44d08bf9002a2c3a2e9cd2318a23f0c0d081ad216d008648e85d307560ecc01085b117f90086850891d0ba60eac1d980210b0216c40f28c12804324742e983ab07660ebc01085b117ad24761d583af0ba63c546d385450b4a16d4990812b1126339a2e9c5451e2a16942da8b73075e1d643ad85d3123a356c45f8833096607941e2913905fa)) (q (ReplayFast.packedGroup 6 0x96a18dc0230635037601180dc8067008c01949f380464a2232ccceb0cb127ae1d887b4922b008c05687f11fa64e5c48a81c693bf0f1414182fd084d275634f929893a3184c83249cb8b6239424ddc31d119926d66dc86671b7526ae0f887f093031a9c05682d692d335a43338d6a92bb02b40e349558d4225a24a2d2eb01f303e419747c58e3e02de01180b689b71a6c3ae4327804602b44668317064e071c3e285170f5a12b42558f6909b5250e3b592fe80d3045c0ad4023928601a40114943883a008a499c76f25f123863b687ce8047008c1ca88e080db01b41ad463f828618fa450caa725e118fe22e806d8e3a1552033c23b08b9008e011806d00ce3ee4470436b8d52463a12ad1f30c7e4922035d33f250d01a60368067092d008e1c4802280730ecc168402380463eec01c8399149900e67dd88a11f76008c4dd83330e5201ac0338039050208948188ffb10164a3440a8a5126221fd42da836b146900e603482fd04f209547dd8023137600e4499932b123a4bf2499c023147e008c036806b00ce1974521865314a21aa4476822504560a04190895491430e44450403980463eec52480390cce28fa01ccfbb004629244dd80690722228401c8225047e48bc490c305059900e67dd8038923b04ac54d40398046292403580670cc20a0401c8a428ac7158c8a140398f4200e2468c2fd119b0ecc05686a705b122763b5875f8d424e22034c069145907ce211843681af246438c850a80d307cc06b8a3b00d228242de8faf0802289a034c06d00d20dac7f38fab113a1d7a45ec5632281035e50380670a3a035a44ec89d0cc2285a0f9ca2103e6147c50341f380ce035a051c1f3014522be02c918c832714fc0c9487b9cce19a477448618d161a4417a912690bf0cdc19a8cc890a733ac29747df88461f7c3a548458d5223b241cc70f267920de6fa86691b7920767368ef71f4e3c2a3e2c08f01b9160e68085831a1904ce23281328f4b304c0c18dfc8f2f1c9c69445638ac6159c2b092448ac7491c2b192568a9715342a5478785ee151c6c6454b8a9600ca3a2c6a7118d1ace00a82d481bf1da42a287390b9a037c2b940bb8176006a355c52909210a4610682e30521191e34d861b05321a32322d2c124811676048859c8ba7021c78e45839a4a170c6814519a1be3b7a286d28b251e3c8a284cf091e1e13de32d8efe89c3022416e93d089bb041c29844d5a2662e22237ca610d550fbe044808521a90fae3b585230dfa133407c802484671c742a08543046611721efc1270c921542172c55d0ac244f216dc7110e361942012c4cd004a132204ec7590eb6027215ec22527c109ae14c822281e709ac3ac875b01e60c84a2d40f387660b6c62c8943181e0eac60f83af17d2005461e82a718ca0b941148c690e5a0af4405932b251a3d7c41687610ec61f9c02483c7078a1ad435981cf01e50f662a785570a0a0db62a1814685cb0ecc1d78be9181e005461e82e518d10c462a18de685cb4f84405928d0e5a3d2c3b181790b1a16d41658c4685b710a43ad889a851f10fc38c8670841f15ec29a85b7041d09ae1d98c5104d61e8414782da857b09c409587c305790b6e1d98c5918ca43dc99482bd8cd230ba147c3b3128a25243ac875b06421bd437e86c90d96512a135c3b318be43f41d99329185e0ecc32f90c718b108764f983c683fb16bc68a41bb83c2060c071419f8b6234720c5c5b11669007e2d68b32802b025c00f80150766390487e416ba5fa08749e740e3903a4f3a04bc01f002a0eac1d9809727e9036629e854f2772062c2834097802a01c40b58097033e038c2d8827110163d7c358932b105a4a34153855901b2007c33681bb0e8a07f44498fc3277a0f143b081cf03be060c02482dd09ce29cc95641fd9b120e245d741bb802a01c40b5809701c616c499885af0375038e0cf801f0766038c0b58071012e09c440988ab033e007c00a83b3132a16b4624419f802a0ecc0cf85b103ca16b4612419f833e007c1d981fd0b5e29ec61341fd833e007c00a8a7b1ca1067e00f80150766067c0fbcc4b03b716bc75841d18d8609aa0cfc01f002a0ecc32e819f189a16bc759419f8006067c61385af1ca1067e29e873d1476039c3bf8413084a113c8bb8575022e00ca0c5c3f508ad05be29e877f27722184689416b803e00541d983af21e903f694f80330c363de2079c0ef143d038e335866518961e8462640e18b5a2c12063c5af160d025e00a83b3003e301202fc4f71199007e038801e806f1d642fc86010b6a05aa00fc09701e6017c19b883d002a15641d983af003e03f41a7880b26564a3440a8f5f105a4a1c9e786b114da1cbc7e1876126224b241e284e705ca4b0a00fc09701e6017c19b80150eb220f401b855907660ebc3ad82a70e5203640c580e302de207c9e780c703ae0f1c90380e1156620bc2da8149103217e42bb92c106ca14a4227801f0c7648d469340c780061ca419b85590bfa18042da8519266603847d1891b05b603bc3c387c5018e07420b7c759105a22dc1e3816f2665062e153855901e6025c02f80d9075e062c33686610cce33dc3d08cf483170a9c2ac80f3012e017c06c818b0e520cdc3ac83af033e19ac0e881db266616d42fe81d7078e2acc416882f03d3207c40c8c9d06c9076e69787a11a6d074619b88b71172) (q (ReplayFast.packedGroup 6 0x22cc45288a30b6a207c3dd8969279e12ac3d247bb9b421eec45849079b7e30c44838aad8b6239a2483ce0518621c0c1e380e3105a060c9958e5d26422e2c095813f25fa33fa454c81f03424f3a434cd6d17de354457f88690e060f1a434c82b251a340c99945cb866e1ca41e390a7240e2acc071821d105a19742738561113e060c40f85cb250e21a443ac7891fa11c0e0eb8f848ab7207c64e44c59b422ffc4628db683d707ac1d680550eda2bcc262855b0e0615f467b887526061c541b948758eda0eb43da91090c0e44dc3bf8143165e3c7c2d68b1912762df2381c39516fd156e9409305168913163b683ad0f6a323498b88a3251a241c556855b11524bd43818969262e229440f8cf1133641740248225098a322a381d31711464a3497a8337102a1c8c1b2824f231e22943b683ad0f6a25a435488750e46395c30386b713c61c0c72a48a9866e4c5c45188150e460d94127918f0d52229443a8e630c0e1adc4f18e610e0622a4679470382861c0c11282db08b92ab66dc8db7071e2ab449d85ad1b69241e3b68aa5120d32367398d6d1cd20e3c67f905d192216b449d8e5c8ab74c5c451928d114a207c72f833d25ea391472985450ab52bce0f58a8380aa262e3b6872583ea3e0a262c28310c907ae02a8cd90e4a262c63a81eb1bfe10046fd930516cd07ae19b87291a021314646813b260a4c0c99085331a1a2a0c0f58af30b76170c7214d0da6060e741194c8d89aa1dfc095814316fe2cbc44985e71f8513160cd84c498eb308402a498b80aa3364392898b1b6e10046d9930516a5262e3b58a5116a51c966df8e731c0a31d4392898b260a2e2a392d28b116222940eb881f17164f3c09d817903861c941d88c9120ba33fa63ac76b14a22e2a454d32b103e40dc9f09287191a089414186a10766404a42dc3370e52205c45b939f06ce19743b0824f029231d473044c5866e4a2c42d850d098a32ac45288ab09ce207c419928707420f1416e88a89a0716d483c45718aee15c42288636895722c445981d7095533d61d980c099b301546b68c211aca10045a293051ac130863b58a5119920e6a255c5b514e9015602a8e831b7a12ac61785af1cb616c4733898915d306445c449b5850e23ba4c4cd6b1c0625a4405833707be06ac5c4834f264204fc67e44ab895601546de8d6b1ce23a0c1c78cfd131212ac02a85ad1cce1dbc5288b88895701547018dbd1ad60cdc7388e7f1d061cbc2558cfd15d2396c1ef896903ae202c41593e1069e0f14536812b0dc21c944da876095d333f46de8d6b066e2ba4726930507352ba63978a738b8614d40f549b582f24f7c45b49899cb625a440593e1044a26ec5364969a51a3d7c98885b51a1912ae02a813087bf429c071816b8b6a05e416541318286293c610405599b201544da898912d205ac75d81311129064629f876f032104c63338b870b5e04c472c4191997207e41ef86010b5212cc7fc416b80aa336467a8969131226d45c08ae9026314fc99087dd025604c40b58893032205e42da83f7095612cc02e40559312015453986671a0639942008e4b1a274c145c34d0da76a0b2a681c76f14a22e1a539ca731a03397c2008cf79c8a4c145c04a738ede29445c04055936a25a44c48cd900aa199c75d83370e460e6c09d9305269e15447258e590a66170c0f5c9c50c42472a02ac29d000633640f5805517da29cc72f4055873604ec98281f10aa229442ab870f0e32150442780552242098451640cd819a0122454c0ef1151336666c866707222e1a66cccc915d24c8409f8b8088870a1c2214cc9873a050c610435f8ede07d41af43cd866e1c8c286928b1162229445188ab10b6073c40f88151066139c9438365078a03bc1e641eb92d226247378e010a1a4a2c37081ea998f3f5c7294c758d5219124b4c9691acd262673989891d011b3e36686cf01b91b9637292528cb319641e74c53933e0a8a4e5c5af13950ea61d4837298930ea44814c25876a0dca610c2330aa1306609583e0981714f45204bfd93e615425f6ce711f66397a5ecc5af1cb12f5e2d88e6697ab30a42d88e5e9667304c2d88dfe96232fbc57fc5b11ac92bd65ff85b11b6d0fa614383e8848f2fbc2d78d62846f2ffc2d78db480db0ebc2aa806d0a861504123823700650c7e189831f01b92bbe2d78dfc85f3033c17c808105012ba66148adb8b5e394a56bd3210aa2150c99c81c695a7105c0194ac7a0624bf4112812b07952ab66a18c7520ba334a553c99f13012a0e8a38cf294e715f460c43cb8fe20f2c4664a6d94da33f24c0c3b3130126d64da8dbc91eb1c6447a4a6d8456323a528d32d027607c42ab84c30c0129362d88c2e8047008c7c5459d804616722a5c0230a951e1e011878682df008c0b740fd804603f2524c02315d108ce011823280eb008c03a4a458046344a521c02315b528960118a248c23008c3084095804602524a0c02312810b0e01182c29483008c8f649278046249a0c4c02303111a4e01186928c9b008c32647cd80461f3218ac023062928fe01192b689b3008c26c438180460e0251ec02321d90c8e0118322882b008c20a41ed804607b251dc02325bd28d60118f76945b008c93c4a2780464a82510c02323fd285e0118aac9413008c94f4a0780463d92426c02310990f4e01183d280f3008c03c425b8046) (ReplayFast.packedGroup 6 0x3ac3b5836b1606146c37b82fd0bfe075c7a64b1199a619ac66b404784ce16d402386a90ca613e4581490d86962bcc29a838301d61dac588838911ea1544465936f0e261a7c4864b1184ce000c47a85510a9e290c5884b0384ce1cfc9a082db007a194a57ac07914e92436255890d1f092bce29a826707c20e0c07585290ed617e499485dc94db025425543e18d92113432940eb87c203ac579837f14d92bce1bf84e494db26242008cf30cd6346a4c4ccef0cd63412272ccff0cd634ba075c3e1071203ac1bf8b3481d70f84075838909ca26241bf85b117b526261bf913f15e5139620080eb87c203ac1bf8d2481d70f84075837f220903ae8ef873f00060dfc27285ad1a321d3c29f80eb14861c7a1f0c3e107122da44c483e1071210045b6498987c20e245bc43e18712262453683e1172219ac5bd43e188020f843358b7e87c344cc47a855102560f846ea4adba17a3b7a536c389131229b254cc5b118b529b65db866b171526261c485350006477c4c48af514da2b6c61a85af26523a12536ca990e8629b42d68b8c95eb0e244c485350afa2b6c58393290b5e2e6a56dd1df0e7e099c1c3800315b629b43648f2f0619262629a8989154b4c5c45588332092463a54cc5b1160526261c4898914be0f1c41788a703322e624c4c535176e2e6439f8267070e0664452888517862b6c30386a90cee127418648959c3e16c460d485b8b0219ac867453590b6262429a485b8e8614d442d866b154a199c1338a9915ea039c44a82c517b12a96552874310b6199c3358b951cca16c444a4b95953214d2552caa510b619ac29a86671a252a96552853590b6199c29a865d07122ee25bec5af1b9d14d642d86670cd60e2429a8b8696674ca4599453587124ca429a885b0cce2cce2d78ba096234dbc1fa93628a6b216c29a83890cce2e5229ac85b0cce0e24586885b0cce0dfc59e885b0cce19ac5c387270cce000c8ef8a6d15b62e8435485351622448c5e34b11916e2d84995833527c2188444c4aff98e64b5a272c71d141210942724af386d62b6e133873f0006194453ec7191153290c2a84893975615f45ca40fd8e9a03f242dca7d1152224c579885b0cda2bfc0cd80e7058a2b6a57fc8a9112619b45798c2904ce2bd64e48741000614f43bf8ca1148628fc64d865095e7224c54cc44f0e82000c13391df0f4a23948bb861326fa32cc0198a9900f60bbc24b805b0501224e4498a7c95df04dc0194ae98b5e3afa559c5af26523af2449c893071219b45c04aad983616bc70b489391264ca41c48b090b5e2e72149c29327c1224e44988a994fa19844e5489394fa0e241bf866d00062cdc5db8b811722477c5368b9d16b6170c3368b81112621d609587c290b721d442d8e1f070a2e9a42dc87510b63b6c76f91fb115109a61349362954b113c39f80030a7a039c3bf904d084a104c5218a3523d12a0e9828e9c90eb21d453ec3891765227e001889e94db1d3c20e853f16761554526cfa5026a00ca43ac66110ea272e1c48bb093131d0c483c1e505392346524855490eb19b442d838911a221d45c048d18e86000c5f6857d1722227e44f87a491534c5c45588330252463a44fca430efd21d65db8401231e2e4435488e490d316c462b485b90b6315c603866d18520dfc6258be10b5a107462081e50a7e3e3c61b8c190aa9216e3dd85b10b951eee2d885af26523ac23d2c26722e1172e72f866d1db5156e22793b887c7250485f43a98b623982157c225130108de119855483f30894468405583d204c402a8c2f17ae30bc2d78ae91cb5015602a81310eda07a41d681f91cce16b45528e5a83f32a0c098c1e903f2399c52681e903f2399c7418e031b7a35ac7388131046d091e97a85bb116e429c7d191cb103e078c0769286846f33f42d68e5b07be178c7d191cb05fa08944668a6c83f307a47418c75185e07e46de40378a4600da0fcc5af1312396a098c1e9026107ae36187a683d307ac02a81e90eda091c0fc855b046e2bd44e5874f12d24c84405812b0b620ea415742378ab601540f581e9048e07e41f182370b5e172c3a7896903224c84405812b25fa312459745cb8eda172c34f85230e0728947c245cb99722df211bc23703222d4a2adc1eb03d20e5458044c58eda0ca4255c69f28b507e602a81e903d630c45568b8b03f23e12123c1eb162207ac0f4824703222d120f4c1eb00aa21a448384ab098a2bd459987290b9607a42ad81e116fe1c0c2da85af0ec6394445b9321265604ac09f82ae8e07156c0f083370e521c0c9e78821104e207c40c88bf10b61fd4721470382f2060c1658e508ab70cdc39483c7214e2acc10e882d0cba15842ad41e9866e1ca46138af30802179c3b1891b0cba22dc0f488b88b9730a472f81e10f75131698b88b3098a229445188ab103e25a441993cf14fa060c6fe93071ca112ae434872909561e942e58c130e0616d42d787631bfa22dc990932b16ce04ac09f92fd19c11c0e3b585fd0bf23dc457745cb8ed6177c394870310ea172c0eb85fd0b6a1d8c45488b690eb0cdc2ef872915e6075c2fe85b50ec63e8c48d865d116e22e4077889f103e20640f3928706ca21d43eb4af3866e1ca485392071566087432e85b50d5205242b0824f1856191461147038e061eee07183df198d1e966d087031a06429a255c76b262e)))) (q (q (ReplayFast.packedGroup 6 0x4a344168f230b8a47441e2422783c61e840f1803d0cda19ac0238ef501ea38ac6c78abb157a0a9c6008efc83c700f4335866d013a078c2bf91131d3a2ecc07393051a720b1457441e3a22600f43358b10813b444c01e866d0cd618cc0238ef51b1e172c2c0809d054e089c7158de1251622ac41988a3102a1ca431a88b1273e0f141458fd103c64b82113c03d0cda19ac07ac3951765027601e866b0b96160433680471b1e1ca43a388a5103e2fba01ec0f5118200f204bc75f0b2e511400d403d81ea1e8407a803d047603d401e83af0d420c842cb839105b208640258280807b03d41138321008e19ac001809710b61e5c3a388a5265600f41128231047a27cc2a7809d0d52463c6c9903109c9027637b8f2904de194a01ec0470f2e1d1c4558833114a207c350803d0d52463c7178d931bca1b1c1d9859a807b0c84350809d0dea1bdc16887511a620864329828109da00f422a84750e1e0902363c0471c5e2b6c62d88c51b25025e07a822706421a843a18047012e1b1c118839b000609bc4e486c890cb14f48e286c9948a1dfa363c2d104320a041cd81730efd089e07a822701ea4e6c36586c70d920c941d586a104620a9416a80fb1311089e3638865179a03ec05582191fc103d68898217044e309c614866b0c66011c07a8b4b0e52300c3a388a5103e30d444a40f598520e44023866b0e8618cc5ff872918061d1c451928d18360cf407a839a986b0f345ad4c1b9c3e0f346ea4227842e089a44acc831c521f6c6d44227844e309c3358895186e19ac0238c31183630d47f188b0912b04fc44a877f10b52256023866b1862225460dcc1b1896428c62d4895808e19ac61886331806225445883cd03c23752113c217184e089a61bc581174d2a662c088c4844f011c3358c31044e160442d8d1b18963b7c3bf8333025616bc1a78eb1101625a46ea4227808e19ac6188633044e33a471b88b0844f1ca433590f302561dfc1138a9915b5089e7fd872921e61d1c45588331146205494682270b6206ac4588e1e986b16c470f4c3197ea16c46c14c298b0219ac8fe885a984f0ca43b680030d3e1bd437e86cb0a2d306639187609827202c40a92ec9803143460088b28b931aa42ff4227866630dc5e789351836089c28688b126220f1497684e701de17247ca4c039df232c43f28de497ff2ffc6c94c018d76201a5f6c76b0de9201e94588ab1066143427388b1078a073c4034b11808e1d0c0f4866d103a363c6568de10fcb4a2c97d87da81eb19ac3198047262e2294451932b102a0e548c788b317fe03d45f68b1081eb3fec8a983331fca03d465587e503aa4b5496e4bff9a923564665855918e12fbe336866b008e1d0c40e8d8f195a1f6c6f04bed879a33a25ecc2c30ca107b60f681c8978f1524585462d883618b2121c243051d2f0e5e1866122752f0e67d86651a65011e02387e38d461f8a5d5c429086d169e35185a697331a8c3ba93a5026a18a25cac4230a9e4e942a082458a86091220ac775026a10525c6c5410a9d23d647a936f16ff106c2a74b7b8ede4a625bcc49516d313cc26448498d4a2122122c245046a00ca1b7c9f306dd234697484908c5b182c217862c8c534d7400186290e321c4c38688d08fa31f4400d4b0b8e824dda581cb0b03c22ea2474c69d0fc710a43f14527a29e176a28bc5270a2e0372470c32911c1080e068820291831dac4744559a62e22ac41988a5103e266c99a83c485b71dac528404785b6011a1f5c76b0bfe1a7c291908f07d514d633588c081b313cc78084d0808f03642ac8ba701b2156402386650a6a397a2acc0d90ab20e245db4559871203642ac840117211566023866501b2156458181e519ed2c0e1c480d9139716c4584404781b2011c4e54af3882628b2577c99f05a10366577865d008e2ea457780d90cba011c5de865d008e2bcc2be81e517252bce3d4865d0706011c5b845358a0a14d2577c53501b2141628f841d0a0929b69838c3881b3011c32e866b1cf22e0c023866b0cba3984335865d008e100406c8e4686371b1418d4a418cca3bca28cc5191d610886110868e93131db4001831b24e60372486c6950d861bca472c17d04451f463e887bc8e071d6c9b946b381d600ca316c9f3147d1856212862c8adf014416c456d802a0b5a28dc14515dd12661f185510a9e105c52243e38a8227cc522842b0aad0f8630b87190c2a0dbe522855086d730042e18c0281d74eac2a84047870603ac1bf804707122cbc3358b3685b714d410bc00302cb1dac34f85230e0641e2023c535008e059413382170ca6114c1b542178a6a146c0b2c34b0a6a011c1c482670e7e000c29e836f24820b6c329816508a615b41bd80950dee153c24c84c30d3e149c10b884d0d650dbe023853506de4e4c364853d04ce2724001874f07c24c8459d8a0907c6290405a937c86df1b2429e826713921cfc2b9856f15fe0dbc05a45ff8ed61a7c82a452d8ed612aa28dc6c906d71dac0018a6c82cb099c329845324821c649a089c90e7e000c2b98157012a0b0c1b587a3028229240b2828089331bdc3cf828087c3000c84e87dd012a459a1b5c05b22cd03ae29a804704ce000c22788e507c21b2c06e807d0a5a1262023c38315e624341c4837f131203ac023857f165d03ae8fb8ce8808f14d41c1890d15e60dfc27280470e46) (q (ReplayFast.packedGroup 6 0x264e34a86fc81c30384583489d8e9a184c0724477913a11dc23f909093131b0c4e8491d8e3a1504474c51b06b517165e286691769135626a91330b89234604e8b88918b1a343478093016d2276932848520f91e6627684dc8d5713e437d45cd9d3e3b042e18efe8b8b2eb42bd8b968783036c1e044d9a20e3b9a24fc49f0f3103ee26c8a091ef1008e0118a9a80a748042fd402383fe10a43518f8d1f7a014c0119357015e034407d8f2f25e503de7c280f711390bae2a789d705d61aaa0bdd32902f50b162bf8b9082f71dfc073817b26a2173416284b70b892276291921120f120fe41f82c3147d226e466898105d24e620ced3bd033a09c244ac225056914969a580af0a4a180243acbf30b5e35e2434ca9b08524d5c125802290b7024404682d68feb079416280e68fcb04ec4d541fd83fa2f9a1f1c1ff26ae0f8c21f47bb8d4607fc214843f22920f8a3cdc75914a11e5e88a8dc28f0f1d3c44e477b83564bf23bac141026a13621cecfd314761eb203ac13500e907a62d88ede80cf0e740f480668e4f06ac15d4707844a247204bc6a104760c841d782d90ed61e6c1dd801b012e3eb2364cb091fc62dba1ffc45907fe153a363d32927e5089e38e82268c7f1d3c7aa432787660c9a051c3ab0145129e3aa875305b2129c16b45b98d3a26722d3c72d0fe915e608a877a82bb286c0ae85358a86155200ec01d015601647de4313a38a146a152c2d905ae0c4c15241e98e3a07a224bc41d0a3a153c264853f11a1117639e844f0a7a48f20cfc19f0a9d0dd631f823708b90d0e6be85ad1b090d0600d92e909ea15e2120c5ad046716c462042278682146c46a8a2683d30d041a1835511aa090401941db8a3a1074994849109364ba49c184ca833f1094209851b17f904fe93487e6807b125c023803d044e199c09f86611b16067c0ed8ccb2466360c1458d7113262294878932b0a7e10742aa812b1fc9067e02382270cce04fc01e86611b16169c01e8227027e000c20e81e90cce011c618413f807a067c29a819f007a04fc3e1419f833e125c1138667007a08cc2dc85cb083a2e9c59b85ad11f20dd45ce45cba3f22e9a119c03d000608cc0cf8497044e199c2e546218d5a33e22e5c9cb174d17160d885fa833f067c2e585c503b5172e01e85a79992147498f9329083a185428c849b25d201f4566419f807a125c113819f246619843338ab307b1125e2d3803c844f00f411384970a6b467c0ed44978722089e0cf8047169e1b1c0cf803d0a6a011c11384968a6b00f420e8729033e172c4498747114a4cac29a86c70d9223e47fd8707025614043d98621234e3b6a364c19f167914d6001803d0a6a08ce0a18233276d1b1e13785348b9714d42e2d233007914d60cf8535161916e60f2803c8a6b00f40cf8b32892f4f9c5d9444b8896125a1ecc6c70cc24f020edc03d03b6185420e83d888231dbc74a41db8a6a10440cf803d008e16e433387e303b516e62e581e5083a17142dc8d21194a089411589611db51b1e62e865d18ad18a60238d8f0cba36522dcc5b90b8a3fec69041db83b62f842d88d1a83b730c40f287c3265204ac47c81db1f1d172e0f285ca8b7336142e28d850afa35d20a9c73d02a5104620885358a3a00f2208c03d134600f40f280470822199c29a87bb1f1d076e2d881da8a6b107429a8d1b1b0621d447c45358b5a16c46208be10b722fd2208c19f007a10740f280470a6a10442e5d3290b96184662785af1d6d172e2be85b1187510460cf80470e8e229499584110b8a36147728d210666181c8d145c58b5a16c46228bf717ce16e63d9812b11f110464348eda82a7113c00191db22ee1044210803302a61e1a2a3c7270e5235c229ac7270e5235d2132c70f0e32099228cc0030e1e45dc4f944e986663532036c06d084a104c11d8a1689cb194c3288f290b7112ae7d4851887d74f848188d48875325a440540d98d3e147c0f2841d01b20c32145d305044d08de2128413144d089e39e844f0a7a27dc3bf41e9828608da0f1c69d09d1077e01785472479076638e83432479067e01e851f083a0c3499488d0807b076401e8743053a090c0cf41d9808e07640ef874303d1077e0cf8227033e076401e828b07d6078a0ecc19f007a0a2c0ef86650cd6011c3a18ffd1b1607642c082170a690a2e02383af0d42165c11d8321190a0b6414083910095089e34f84290eea45b409b8628833f067c02387430fc601520f4cffd03d1078e5ea865d075230aa0cfc03d0e8619ac33282271786349c7fe866517c619ac69381e3033d09be2148b98844f00f4332866d044e19ac3f18eee844f00f4113826f1182199433580470e863ff46c5872918521d1c452932b0cca19ac0238d8b0642402c466426f844e000c308822704de0b6c332866b007a2ec2137c22700061844332866b007a011c61481d91b15096634f8ab4844f077c460803d044e1a84214889a844f19943358c550b6214d20f1c76b0d3a148c21484ab09a209648b641df91d200f4335866518aa16c41f5853482ef1a840bb41d98cca19ac01e8ca91dda1f946ee40f5a6ba28b201ed113007a011c04ec74303d100f6335866d007a02740f182270afe1e841538047246e3bd46c78abd15763a745d9877f01ce4c141c880f51dfa04ac69c82c51a5638ac97e8bcb1d7e202c99581d903be) (ReplayFast.packedGroup 6 0x3a0a01bc37f006d067e57c8ef682930bdc63241178066250408b857282631cfc133838681c31ba4266409789fa28c2036d3cf040e4a1a01bc24301c20e3c0368097006e04c41c98391179104c60a4803701c2177c036839107262d8c593890916a2241419b872f0262066c1d8892f178225e43ed82870d761ae4410881f258a2064416830306ce275c1e3413187220e4c01b814901c20e3c1dd806d033e1a5449783570261067e5a8872f0b9225e2098cb6316a22c3c2d78ba317862eec3e08cc3093e0f7c5cb8459026206ac21c9116806f01b4070876b007a1d343af806d01c200f41c88bc3006e2edc32e8bbc806f01b4070803d17860e441c984a100da03840a4803d0e9a00dc481414982920e3c1c9839116ed052601e874d00da03843b5938b071e01b40708391007a2f0c5b7865d16e103861c980e1007a0e445d6839307220384664803d0b622c3a070c393072203845d680e107222ebc1c7839100da067c2cb828301c22db415386dd03b608ec3918ba716924a1c19b8821104e206445f865d273e0d9c9998f230b4e2ea412781490b6a1aa43228b8e84770e445ac41db9166463c98b84e7114a22ac40f8833078e0f1407782e1061620040ed8635074627042e941db9a8e27b44f7880681c30e4c070806d033e165c141832104761b541c7839103b602b47838b0f16a222b498341db9aba38fc6d7872f250e209c45f92f50ec61d840ec8e1c81c3067c0368597064208ec36a8393071e0e441418321015a03842c081310a3e1bdc343830c81c3076c0708a5f116216c45fd40e19166463c98b85b50d5222ac06b8833078e078407041db8586076c6d88d5f1da20e7a161c8b3231e4c5c2da85bb0d52229406b881f1b4a4a1c6aa426b8d8609963099174840f0a0c0bc89dc833f3324036819f01b208dc1c990fd040e08de25993cc840f0e3c1c98131072219ac3648adb169622c4556419f80da1a5465f86c3040e2ba4256851f06560c6406e41458d3e147c23c40d5878e481c41686a9103e3e6446d40d385a612cc518406d84860e4c069806d007a11bc06a8f0b1e0a36747878df50c1240643958967116e207c4f193cf0a66163c4208ed281ab034c03683930722035432d803d1775035601e8bb480db034c468838f07260e4411b806d178a035427b8f0881ab03540a2819f0cb6365c65b8337060a0f147d1882d1056207c4b483a10b1a3b220cfc65b1bd505163bc8fa1195d035671a865b1c5901b611d83af0d363d4c301806d06aa05140cf80b70c8e0a6406a8690846f034c1c882370cc219745d942379772199c5d841df8d7a4ab20edcdb1066e357a0ecc5b50d52035a09bc05900a22cca069c26b01a6234409b86a7092d04de1c7839304d600f41dd813701a61dc41d788350a56175c1848fcc826f234413580d304760ebc227873d22ee0e4413281df03b2059c47440d381a60d6451340d3871e0e4c13588d101a60dd41c7839304d6034c46881370e3a0d5411b4137871e0e4c13580d311a204dc1ab81db04c215442ab842513e5076e06985510aae1c3c38c85410a8610945ec88e5006504de1c7839304d6034c468835b026e098413b84130896146a09bc35b071e09ac01e839301a60eec2bb88d107220c4c03d827f026e1174161862303b611d49df865488eb0eec23a848b0fba17b2311c623244a1e7c3728bc486270d6c1c7839304d6034c140930b026e05141618223062515de01e87ff1df632bc6c88eff1c5a3e8479142f78b623ba2132c44f05ee15dc7f3900709fa09920ecc711089e0762135c26b144f1f0c468425d820e0972135c14306ae0d541ac88d1072609ac55945ed84022eb42eb85ec84d70e3c20e8699144e1324268820709624e0c135851a95670e4c559838f06ae2344513c74d144d2ace468841d15652c469628c049567126c4684a278a3a2aca209c4130a3524769468f228c6f18dc762868a8dab0ebc36a426b8c26098413548d187260e442e288d090df098414047ff944e3bea189c91d06251e465888b0e893f127c1fd404f809e02020cfc145033d1a0630d868084bb4bac19740d590de1e4412e822281a700f406980d50ffd2be66f18287195d2bb61018c76942f3fc42674681816e1a0404888c493af0734144497997822d8c5da8bc9136a2c9a3ffc6d70ffd0efe06d83be8fff02441dd8ae512f2280c57c87ff15d918e631d863923d505c630c817113ad1a0604c80b70d0a1a040698a1695731cbc3b08ab911712f2e73c8e830cba39ca099d0e102664994235925e8c47475c311923e97871a545748b998d86250a3bccefb1dfe195c77845098ef21422599c51d0d3213420cfc9f3033d12ae2558ec30b5a3b7a588cbad03c22dda584c5b118bd171658485c4961b1da49c54b098cda19ac5d94b07a4a641c4236924496072c3c2d88bac95d34cdc3098cbf0d864c9256dcfb517692b365818b70956b1d347aa4ab38ee23d5251dcee70b7a3aaa513ceff0d5a3bda3bcc7790cc2199c7794a1b8c32275a11bc2370aa9285e30c88c525a61b624ebc4b108b5274696685a4939716b477449c98b623162184d2910612347c2db8eae935716b476442cf859e0b6434d939892f71cf414e48298d322f4405b4487994615ca23dd2e9247a00bc4ba447788ee121c23d848120f50aae4bd88290555267662c85af1d81))) (q (ReplayFast.packedGroup 6 0xb1a0b1c47702c60aaa308c6950de911fe308846508fe40ea36ac0ad148e14fc4349357149919361dd801a8c8b1dbc0b4462984560cd43e541c982761e6c0f881c888f3147423c4563964e0a1c5b142e585ca158a30ad06b08d241ba308d1b508e640e2039c3bb00e5177608181c88b73498c63b459f90fe213a171d3dd164d083610682e3143d0dbe1b789f316fd009628e85f9080600942ee40e9868e03a22cec74d0d2e2dea245c60d0b71106e3a787dd0916106a2c1c60b11e909162bb828f048a10fa2bec60d123115e645f833c87b70f6c3b14555828222bc2aa45159676145a012c69901a212b428a802481a71a64069857909b504de3e18137068512c63b783ad1569101e30984510962101a069c69901a615e6377818f0d01101e20b84068a4f03ac1af452589624e5a28bc577145a10ac0a08556899f34f432d8d3482730eb40f78138857f33ac15f84ce89b7142c48c87ed232616720edc1db1e11134e29f89d0893f1aa43b2444b94763c3204bc6990a1612cc04b442180ae0932110c4ad04410ebe65f8ceb075d0f663a6861081d3152407443818122023416a43738e2e4e1a1b6c74d09b50dae05584210e890b0650d841709620b04267435f95e628f21a1d31f06da1f0a188c037083a4c7c3e18745242a0c420f6c13b03d90c5614c898085f70a5c21340b78e3202dc0c786ee812f025c34542c780ea1d0c01b82c707350bae258803280eb00dc03a40a58a42029203ac03d0e9a030c1d68699255600f433580030186187c175809d015a1a6418e88ff084e0a5c20e93970af212c403a42eb85d600f43a6876d13aa030a175c2c70cd6199c30f809d05d6079444942eb8cd6187c04e82c70cce4ca459e8b2520ba0d0a163c0c30cd6187c8cf809c848f1a6425684f10991034e34c80d28487070c9af85548423193456887ac83771c2c3ae4139827247520c4c1f5015a44b43538ded062a167c213835f05e6090a0a9c2fb109503663b683ab0c7d030e01b81bb0186054c394866b0c3e027406c8667007a06241238613058e4ca417582110b5e3b52108c65d0cce16bc1e68ba103ca3a2c2be82111d6d0bae3338b7c858f36b471e85af1c3624643f686a9050639da123c1bb007a08dc26941bb82a619ac30f809d01b200f428f81bb0d86184c99b83930dee246414182fd16224fd20ddc0d90cd6187c04e803d0312054c32e8247058e0bac1b583731d9606ec77143738cba16bc2f08eb286d737342d68dd6848f19742d782c71c310626061815306661ca4335861f013a199c06c803d03120f646338c0d0c26091c62281e514e630ea123c06d06e624620c4c65d0cce19cc28f82c705d60624361933704d61bdc14182fd182e4b14608836b1f4506266308c43181230741238c4c82a719ac30f809d0cce06243148d9f169e054c6ba84011b0a084620e9214831319ac30f809d007a0c3425982eb093d030e06c86670cd6197430f809d0422062401e80c303fa00f4335861f013a030c32e851f042e0e0422586c3266e099437b82830b060bf49628fa319bd112e2d78d108703339467340c38cce12cc1639235018634fc36d8373904e1aa432242c789660c32108c03d19a2333436186130726246487a4189807a2f9c5f1826b07262fac5ed840117bd030e66d806d08964f3a053c74d002a0dcc25982110d321514169850b058e133405383810312030a163c6990dd2030c28b41d99e46076498841d19cea148c3b58699096618fc26680a7058e062437c40d98cce19ac01e80d90c3e149404e924b03a1134e333865d09a514963b683250f8e0272269cec70b5e317206cc5250cce187c335803d01b202740e8c4d305ed03663b6809d03a20362292c03d0d3219ac30f876f013a147420e8557118e185429244cb883a149a201c51d083a17e42a785570c02100c9a584ca8a4f0eac3b792930a9d0bae20e82ea893f21d42d8849e89a712cc34c81e5083a149c269449f8b5a2fc2136c76b0c06127c65f86c30c2609b498644e9866a13a21fdc69506520fea35dcf7f06cd0cae19593368d734a3440a85a68cb32294455932b103e20cc0ce4645917e3c8a316c0150769188e0c18fea8c23184c51f46038d2a3c6a2f6c69503d5174e3a18bcb0cd629022cbc02f178d15e61d989148aef15048e2453590721f7a294c74f0e9a4ba43be44e5a482139228dc74d10c113de01b93c480c301842bc41ed91fa07b217cc2ef05f1134601b8f5a8517227c14544a1903e012224fc52912190bae3ee82ea863714a43b78003007a1a544c9831b1285125e1d693b289171d3c03b853f0fba2cec31644758e9e01dc29f8a3e885f1c643ba8554883714f420d8b0b085e106c07d445d8a6a056a227c77f194214f44658b0b028d08be095880e81ff03fc16c41fb8ede08bc30081fb0311112e0c18d1486c30b8c1b044138eba07240f8877087af1dac9d943d38ede4eca1d8c3ed00790ebe34a898887271a545cc43918e9a1f121c3c29907ad01be1fc806e86ff281c268422384461c7a1bac7c317a227ca1adca2104860f4c3004223844627ca1abc69d07f50d56309865880df4b44037431386262d62195c2830c690c660f080e2862715f45aa40238f56008a120c437007907de12081f685ef18442d885ad18890b0e28b86f684872884266423b97a616c465341dba692) (q (ReplayFast.packedGroup 6 0x10e02881b900860e3c97340d7815a1a9c23c406d89661a6403686a901ae1a3c2da828326224c4c943458f859a37bc476458b8e661abc892454d8eea3fea2a5c2870d5a0e7c33c88270dfe22fc3f342b185623c9c3fd42cf8e361c3430d86850d2626020fcc0ad1eda10b4259874f0d4e2464323868f0e321c6c38682970dde07e434982ce8a4b15f4354806c881f071c141840e8963152c942803288df0cd439586b70c12259c45b881f11324ef42998840885b063c2a686ee85df181c47787010cf1084610982ef0421084e4668213084d106639789b480db1cbc3b088b7103e01b21abc22507610c56112892084b712f42d442398e264f220fcc7ad04b6168a0d0d3ed034204d40fc860d085a00d411c8315006507e620c852483434fb401a8868800f001c6f54191832204ac138880b26563d7c41689df0091064605683b30fe2071c0eb89a8800f3c2430a80071c6a0d2c23782fd03f24f84930881326560a0c41681a11dc206442138cb7060a14b478241f988de0bf41a580071c6a162c0248827103e20b40d08ee1096207e465b922b060a3bc478283571ff907e60fc846e8b1708942378283055232dc4c084b186960642237c34b000e38d41e28293105a4cac40f8271009204ac1418225032226049158a9b1de106860038e35117e0cf4753930718be4c145dd4191800e38d469a8c5f033a22fc0c882711f86202c7af81a127790646095877f1d4e0f6c2e193211d91030605680c1105a4cac40f82711e424ef2060c3c7078a075c17e80c1119a05e46bb40d38eda2b3a003cdeb000e034c35283ab03221de462f41919e12001c06986a515aa1054237859d1dc22b540c84415882a3ff2237c00701a61a9456a8a6101323f3c5bd8ee103231b544d540d3800e06440698ec90b5a492c77040d3800e06449258ee11612001c49d81910d3614fc92584b30152034a0c8cef103223c0c30383831b2e0cdc784846f0e5e1d8445b881f110a226490e8533093a163c76493b50b5106460038325032214b47704191800e24ec4d54007800e317c3af81911d92001c3be4191800e06445dd40078c2a001c65b858b10163d7c2588cb71e064db46f5458b8b163bc41c190371b2d001e77085ad1d920964003853f1f4a034a003cee10b5a3b2412c8cb70706365c7818deb1e1211bc003477d8b5e317a3bcc5b10b5e3b841e98ec88ebf16c47704615806e34d22c5c58b071e34d22c5c76f075a2ad47818deb050e1a8c1e98ec91e124db44118827110622fc4c58f0508de14ec2c5880c89172c1c245861485cb0b9445e4711806e211a308cb371672175632d8b3c80731a8401c44cf899e34b22c1c33719ad122e2418471248510de2c385d6860305044f9427384e639fc023809d007a1a5c9ae83ed086e016c1808c2d149608d45164301860239bc21485af0fba39621aace6b04e10c061398e7f0336011c061427387322e1a0bbc72f06ca49a498841619ffe0cf209fc71102c237ec1aa8e45027e1a743b681770652294c13987cf218608942c18d612062202c7af8c891b661f6c2458e4882ef05846fd813f0eda05da09fc13f1c8e392c18086611c990c060b0830082ef0d540bb8e4482c30584727450f8a5e426425b843682c336cc09f816106aa391419a850f19261d8411288b7117e207c419819d073e0f14611828305fa0aa464486a50071143e1aa8e45027e391c35486af0d6e392c724860d11b60a0c930822503790d5609f8e471c9e05846d983550cba393432d8e4b0ece143c11592b919260a4c72486a90b370bf4308450f827e391c32d8e4b191204fc7238e4f1b660d5432e8e4d07161a844aa8d610d5223b47918225116e22fc40f8833033a166c1d98c2286ab04fc7238dfb072e1974726413f8baa04fc180c3971bf504fe2ea875f0a1e392c1aa8e4f1c8a04fc3548633146e28cc1808711806e33ba180cf23117e20cc45c8819116e4cac476833325fa4b241e283c7045208b497681cd272a043418087bf001e1dda2eac3550a1e392c72286671c99143e09f86c30baa1c44190813f0d961c442968e430b62308c1d980ad0fa6143c213471186aa393c722813f0d52322401b8cef0456160c4768d608b07011c1c58e4c86ab160c3d08c89134a392c1aa8e4d072e37ec6b0860b0ce20c1401b8cef044a0b321aacd61027e1aa47928037091e33bc112903110164a343b08e4e827f04fc1aa8e4b197e33ac38888fb096e4302388c7111c9a391416383551c9604c409f43558e2239341aa86671c891dd6112848e86ab04fc46d861306aa4c942974355827e1a6c3d087111c9a04fc04e873f04ce0d523a2c613197e33ac5404711827e1c4472287370c2600dc6778397150219446fd8ceb04ce0f3c65f8d610d36392c84b8c88827f04fc2eac03d1c9904fe724803719de18cc72787451c8a181c6a58e4b0d5a1dd4116838b1ac20ccc397918b027e23bc45b8fd12656221444c87e125fa48741f881110ba91dd6727803719de23b43afc38b1ac11d1672787371c9200dc677860b0f42446c3288c891ac2093c19992ed027e205c725932b20620894115916f1c8904fe397813f06c91c464298ac084970e6438792f104021d2c3ac8ad6833b20cc4098827033908e6125823900651be62de8aa085730ae437a46e593264a5a36dce2b18ae078476d42ab808e) (ReplayFast.packedGroup 6 0x2d6a1c9c26b07262d84334865b00722d74901854d0b5a4ca45ab4393806e007c135876710762d5432380390cbe0e4c5ae838b0e6e480c5a1854d0e6a0e6c2d88afd16860ccc5af860716ca472c2d689c5044a08ac5ab8533162a1d3c44d4647959609aa1cdc5bd16c90e4e135845f0cbe1d145ae42b987da08941358767057221145b2426b96c609ac5b0803d0cce19b45ad81f300710c4e01b839a84d709ac5aa8b6516c600f41898b5b0cba19ac5ae8039072610042a6431384d640045b183b1044a0c4c0238b431ff60912135c26b222a2d6a135cb63007a1974335866716ba00e41358b6086af0cb41ab90308b170e2c5a343f18d523c8a18ac39703bf0e2c1dd41cb8cd200e208ec11d0aad044e460883d16362ca4396852d0bfe0bf43548397224a2c5a01cc039170a044c5d5820c8227044c1558b888227044c1cb8b66822700dc08982ab17122e2c01c8b85062a09cc47188df003e072c58c83531706181432383f08397044c5c582a716a6007c01c8b85062a09cc47188df066a0a4c9f092611e961e2c405828305ba072c077928d266e2e0c0ef896682270aac5c48b8b062a09cc01c88df006e007c1158229163225541c58b530d522d1419a872f240e044c89280ef1eae49aa18ac31517120604333820c862b0e5c5b383f1006e007c18a820d0b16196c5c1458b8c662d9c01b801f07e22e2c18a820d212e2c642c5872f066600e446f8b530dc223b4089926b0c6205da2c5c039170a1a6c397858b224a0f145c186a9105a184c346881f1f322d4a18ac039170a0bc458c831507d919de149822b080d00e601c81818c3e101a01cc701072e08343038b8b006e007c38088e311be2d9c3ca822d045200e4139818107e30e2c5a241818d5a462c199872f116e22fc9958885113220cc97e867707e204441e381ab030100e63ca822517162d9c01b801f0efa0834380838b064225545a286a90e5e3c8c47788b7117e0a0c995883300724bf41e381ab16011e563be8b8b006e007c380879504e60e2c4aa884516891e565c58037003e08343568b5319261cb478b813e8efb083401b801f163208ac95c8b528e0319cc01e8b8886b30d64380477984e2007a1a9c6c306a51dce394879485831a9c16042698c2e09a23aac1ff10d11c9e0fe8d3c8d9b1b343b9437586ea154207bc69f01ed0dfe9c0837e870f1a6c1c340d58e5e0352340c6130d011bbe3fc88db050649f22e3c3570599149e7018305191d10567338e83185e380c0f08160880f1f8c10642918a7a1dbc3bf85fd194229a49738572841b083402a839917010836023838b1ce1033640f80cc83a70e0c02a41139e4622dc40f93cf03a64a1c45c8819224a4e7c903836701de0a44089820d0fde171c9d1814c8043008469183b98732007a1a9c76707721a5480b402186a63474347802087b31a7420a4353a2260aac68d42b78a7a101c1ec41af8a7e1ecc7b68965036a1bba0d6c53d0a4d014e029822b060a0adc0d681af06a506b6995882d035a0aea029c22b0ff61ff419688310e4e0d4a012c41d03ca14742a7802514ca14fc887934b00a515362a6803d0ea915362a6877903e637523bcc7790eab1d546ec47798f2e0b1a2a6c7551bb21df43bc8db70f2e351c2a686651bad153601b854d19a91e5e3aa80471bb11df65ac877d073237623bec7791b6e15fc3cb47799baa1d546ec866b1b6d1d561cc8b588bab14fc25d85a8884719843328272883f089411589611d810bbe2d68259174509b62d68bac848b00dc00f418b8846090200fc2450316007c5978b3d0cd22cda122c8cf0489007e00f8b3f04da1d5459b401f85de2cd4994801e85df20f4901851d16720bbc59b86a312c2107c13e8b7885df17540c5c18b0ef22b2c1378b2f166e1df41774779967e09b43478b3683172bec3df818a8e8b1b0c3a242ef88be1efc59a877915621a7c3e387c5108e09bc59b82ef0fa626c42eb8ff28f8f2cfc7fe826d166d1f163a6845f0faa2ba41378b37165e197c59c47bf8d3e233c800876b0a462cdc1368b3f0f572b84512818c8ef31de4685477d84da1eaa3bcc779165e1df43d5d063167d1df61368581166e400459a4779a0c62cfc1368a7b166d1a167b6853f0f661a143774775808e01d2136c03d0cce197459e826d16711d7e02b811c8eab233c5ca47338b5e30ba386c03719f918ae8d5862a8e03015c0a346ff806e0ed236ac72b22490ae634a82b911b51ace2bb86b28d27219453c46879c7e3bac0f08c68804b4ca401241fd8d0e07f2347c429048102be7de80af1fde1f220fec1fd0a7e4ca421f8fc91a551a1e023826f058e34aa342c051023206d40a342ef968219cc17786b71672352c01e8b3e8c232a1c57042ef8ce600f459f8611166a0bbc5a046118c3e480c10b861085df1d543ac85b115f64e1c5898b2d050f0a1c177426d8c2604c413681bd058e2cda136cb410c261b0c1368b3508022cc48ba8b2f0b02011c01e8b2b266e0a0c94588a5103e4a1c596440f8b86385a126c3b3015a103c4c040178052024400b8093049a1a6c34844cfa7ca133a33ccecd27c1191e81b932b105a1cbc199880b0f06205438488ed059a248c8e592ed078e0b9c18181d50aca139c2f1886689f713ec278849082fb1a1c0be4615806e051a263c4c70bf511e61998c1325f904760a3811d0a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x2ae01b89ac814716c45544079810a022426f8429158501be35186990dd9016606d822080871a7c9eb40418b62245a015c6470041005688a80e7007e00543fa802b20f224bc27a8040805700fc3fa86a70efe039c29e8043097a12dc015921125d2131a015c043012615dc3bf80e7002e005429e874d120e1cf4309889d0056499c11383488087005c0f28059008615dc04683bb0ba21934353829d00de0f84189406f8e7a32843bf853d24ce249c18f806e8087039c261877f03ca14f42fd804312f615ca02cc0170c9a1a9c00a84cd255e1a9c266877f01ce005c29e85eb14320fcc3a881670d4e079429e86b3053a1cf496880aa8083005c00a864d029d00fe00a803f12ba01040f280570286016429e854f00f204d488a829d002e005429e873d113a00ac1a44041a60a015c00b83130aee010429e8059026a028c524889a8147244401f8017014632d467a40a38a7a005401f8555026a0104019854f01460b4c2ea80ad064600a2051c53d0a9e079405192a90ae21eb2051c079007e028c0f292cb25761eb203cd30500b2015c00b80d3062501be00b80150a7a1cf40728349042a2bba02cd30503ca005c29e8e310e9e1c2c3a689f708f6006c9a28ca3271e15cc29480791529015e02b87511075015e07393050efe005c29e873913ee0fd409a8397261e005401f855505861da413a810914922a9a01fd305002e14f4047811f0efe050409a81b5036200fc39c80e70aea2f941fa82c3006629243ab80aa807f4c1400b8313063a109c982801706261dfc0da831d0362023c00a83dd07ce1d5c01481350a7a1aca015d2d10c360e1a014d3f105b1009e01480270211005e0f28383007e016402b838b0056005c3a0853d01ce01bc3a9875104f20a7437e86f5096e4a5201fc059047a00ac01f80b9004e1dfc05a80e6817300fc00a852b0d4e00ac1c48c0b18f20e041db8bd10efe17dc54e8614807f00fc00b853d01ce1d3c38987410caa0dc41bb8340807f14f422884530a9e000c01b92d7002e1d3c974803f0bb214f402c909b0e8215441188116807f14f402c909b0ea21d4c1c4877f06b600fc17682f3084d016602c81550a7a079435380e70aa210ac0b980b880b307943bf86a71942016400a808101ce02e600a885b00561d0429e85751ee60fd42da84f908ae02d43a8874f0a524b5c3c982d105e60d6c2ec40b58a7a3de441f8a430169016600a885b0056005c3a0853d02ae039c02c80b907f200cc4cf8981006e00fa05cc74f01720fdc4ba40b99fb6006a055c99f0ad9015e4d18ca1005614f411c89ff1ef2183c00a86a5047e216c2cb80fa807f02d40a3402b802e0cfc1a2834700ae00ac3539381007e21943d18033028e0ff49cb402ba772015c0158347068a0cfc38d80170d4e4e0401f87a30066051c9aa8cf5095e03fa02bc057068a0d1c055808d15a502ae02b802b068e0cfc055877f02f63e1c1c4814681570d1400b833f068e005429e81e50d4e1acc0ff82a517a20ab41c04057868a005c01f402b802e0d14015803f802a14f435380ab11aa015c152402b8e2e00542958347068a0cfc015877f0bee17d4283839d028d00ae3ab8015005628241c083e5007d00ae1a2833f00561a4c8f187570e2e032c05c8345005606b43b68347002e1d0400a853d03720b549cc80db18ee0e72065c345005605bc3ab8017002a08048f181b9040a040c0678700807f4d6c0654017806e00fc38d8345068e005c650869b02a21a44048803310ca232c20b939682a3024c17540178a7a235400b40ff868e4ce200bc03f068a0d1c00a869b002e216c3e64081809603fc0404017807e1c6c01b8151006a005a0a8c03f068a0d1c1608032807f00fc3bf4109806644d40a3403f8e8200dc3a68f790c3618640a8803f0d360c84340853d275500fe00a853d007e29141c881410211054629e8135016a153a084c69b007e1d344658a490ade051a05ac41d02a209e41c18741005e009c00c802d022e05442cb81090e8a15241a380b51c6608043de85f513fe1344161c0150a5504260ab83470e824dc205ac74502ae1d044c68597003200dc013802f0a9200b408b84f9068e04242618aff071627fc05a86f70b8904263a0802f004e0064016811702ae263427c859702a20d1c08482c3083640042ec42c38a9200bc013802d141e2bfc00a86a705aa02d417982c282131d040178027003200b408b8157131a13e42148a0f15fe0e2c00a852b0d4e0b5413e884d021217c43b841518e8a055c1a380190e8200dc227826706f60e0c3af815101011d7e1a38037089e055c3a0838304ce0dec9e982808b8b171401c4745805a009c0178a448e0334ec16a46eb8aae153c7c88300823b155c026811c88ef13e496343d587aa48a423b44fb89f628aa328c0371a0d0f8e3288b22827b1dbc20140af87c62afc2bb802308521a8c09e87dd015d07c610685810e01070e88581f103921e6c981813b0986070c09386ea8e03433c106464784e21532304c0370041096e29f825b0f6514d63338006873714f44fb405b80b613421c9d3e10a990db621480230ebe0a3a15cc3b306d9083e5b2826b07262d6c29a803907362d743318b61006e007c1c58b4305722d7c199876710762d54800854d0c12083c5ab869d26ba430c9b588d90b7a425424e85b109622bf21cdc3932226) (q (ReplayFast.packedGroup 6 0xeec02e800112a2460490490e5036e1f4c4fe830524460ba407c40018052015c02e83bb0c9a021c0458085011200044be89d9279e46048728823036e1ff444182b315e21d9c79987b51592103457340018052015c02e83bb0c9a021c045808501120e8c41188272302482487287fd117e06d40d99119235a0004988924f0ec603ec09387210e560acc629843b06a6273a000c08701120e8c41388bf0b6a00044e185ad067a26fc16489bc8003021c04483a3104220640cd872f066e02c400085e30d75017604389db145e284c4dc93cf104e22fc2d69311067a28442da82c91415015e01b838b00ba015c2da80870112041c4c2811f1305041e01480570b6a01741c580fb0776068c083839911ad041e043808501124a0c494872b0e5e42bc112822b087612fc7f489c681f7021c044814112a101761cc890e80af015c07d838b01120eec90640578052021c044805d00ae257c4a885bb0b7a0e8c4ad89571046220c083906312dd041e04580890a7612cc4b5405780ae10ec02e808b010a0224083854d13b616ec4f48d4b13fa0acc3fb928d1102444425989fa820f015c21d80fb0052021c04280890746208c3fe8883020e078c99b8a9f081a0ad48b48a96820f015c21d805d010e02241d1881f105a208c4418d4b0b76022c04485e3078e284451184b30a76287202ec08701122abc5178a050746207c41690ee80af015c07d805d010a022408381df21a5041e0da877e80bb18cc07d80570052021404484f3020e01740928a71025a0fbc2ae90d8825b02240d9812d1036178c8d2412d811246842f3920a824b021c04485bd0e5622244f3405d82de0172083c0fb00ae18cc2798107010a02241f7864321963e7c86940fb80ae00a404293db0e6205f428180fb02a2168462987390e6e13cc21d810721d6433432190e2820f06dc0da81b3097a090a07dc0570a0600a40be8683024a40bc0f180fb036629ba07dc0fb020d049607d84b9020f021428190e881f700a402b80fb0d1205f43988c7b03521a24281817d27b624649ac81250e3e1ce4279817a81f71a24341802902fa015c0d984b9205e078c4a28107073206cc09685e501f646a2096c5032361041e341868902fa40bc4a285e70bd2041c1c683bb24a5041e2f3912f01f7232446e83051201015e01481ad02fa00a40d680fb05420a8c06d803100ad03ee0d68029010e021404486830d1203ec85c919b035e12e48cc902f128a45fc3718af102ae27f43f592830e5a299a07dc1ad00521cc4043808501f604b41748107065e0d4c21d84b9215218ec85d412d8ce612e400580bf017a021c04290a9217642b404fc09f0c7604b207dc087010a03ec85a81af03fe458c0dc910283ff021c2f39196835f00a40f18767035d03ee0d686890d0600a410a80fb03c606be28781ae81f703ec37981fe842b1d9c0f180fb03ff2bc40ab85bd0fd6299a07dc5e903fe03ec51785bb123228420ffc97d123216ec4ad40fb810a022407d41e3810e02140448a130a9a257c55183a3088e0aca0d7c087010a0224509854d12be2a5c1d188230ffa0acc26f8aa313d600820d6c089010e0c548b9416f810e02140448a13155e15344af888907461cac411843b0ffa0d4c1598aa280bb021c04580890a9a2a7c1d18ccf0cf5015e7fa805c8053022c0148085015a022486b850321c900a6014816f01b60ef402b81ad095a05420b7c16f01060c7c213405780ae4f4c2134057815a015a0b7c16f005202b40d787390e761cdc1dd84f3035a4d640bd41af8052140c0d68125035205443a68dc8835b02b40438085215d05ee04290e921c6427c2b38a5914e216ec52a416f805202b43538dab0bb1015e042808921a500a63a787d5015a0ecc04181a10d4e015c99482950a7e134c9818fa5031e00cc01482fd0bba04ac0a1816f02f627f44f8866913c105ee2888021130e1be44c7416f940a14444d94167806e261a0abc5ad15090556413857882131da40848627016a4e1a0a8cf6b267102d6045808501121d3c2b580ad1e6202d479c410980f200dc3b4810914a2007a084c76914a204220a0c94f023f1cbc9414109810a022446e88c911ae1ac441187fd09be0acc081c8f32002240207dc2b323ba0aea03cc39700f102d67b5933a81574de42b54079815625dc03c8102815702ac07d8947016a0eac1e980ff8b5e2a22072cae3081a222c41380e4815701e457180b50ede1d4c3ad8037135a14ac0b4897701fe2b0a03cc0ab021225dc042808914021ac441187fd09be2b0c03c88950c5d042692580b481f703ec05a810924962b8a084c037135a0424561840d1116209c3588a008213068407dc97701f6040e57180b50116022401b89ad01fe2b0c8008aeb0206202c1c189d325fa04ac3bf8a6b0e6a23dc57b4103816a03fc561900115d6022c04488810a762bda07fc0850112111207dc977016a0214044859d158600dc1c189ad22ba274a072c03714021ac44d640b581ca02d41cb85ad151103961cb8aa8816b0e5c05a40d3999e14ea065c08b010a0c1c86840b98b62247a05ac74f0116022457b80a3128e00dc4d680b515c628043588823110614ec2068aeb03c62b0a05ac0b5158600dc4d680a3128e0eb4042808914021ac441187fd09be25dc3a780830a7e00fc0d7842d03f20b3c26d40b595ee0e0c4e985251401) (ReplayFast.packedGroup 6 0x199c81b87808107022400089d9250e20841ab8ac880af020c045808701120104000872311121aa403788b7266622944168057262e0f141e382fd0dc2179c4e789c30d2a2fb2045c087011201040008723111201bc40b80570ce6002c05f80bd273e027c962408380ae000404186970d2a27c433389fc810701bc45b89b71e461aa4000808b0a9a0b1c2d889f10106247a045c06f116e26dc79186a90002022c04189f10cce19ac4fe894313c1020e02b860d0a5e236c31584051b32020a045c06f000201044db88b71e4620b406189f120020f1437089fc8107020c516406f80de207c0438089006e0e8c4c2406f8696207c02b808b044a02ac1f6806e8117207c3588001265640c402389b6810b1a6425682470d1501e6095875480af00f4000404180ae010400080b500ea2b24020808500ae022c01b8079116e02d4000807514ee00f434a85ed0876199410687a707f61aa47ef8a96810b0214000804100ae1dd455e4057810a027401b89a70002011c1d889cf044a08fc02b896e813b010400088e114a6027401e8047048217b425b92a7098610ec0a580ca813b0ec40004085800201040238075013a0e544794057810a022402b409d8082000402380750cda101c0008661223e10ea045c001008202d403a80b9006e022c4cc8983130a26cc00087430e4e021404480a31046209c3fe88bf0cae10ec3d0848f112a2532045c037017202d4000804100ea022c00080870112027421d803d0cc22af44fe80d307d9027600080df0e464c5c01e861301c201bc4f889c7157a208441383370cda206445f87610b4e0274354917514b503860008087010a02243d0848f044a24a44db895106ae1fec15a40df810e02245648a0501a6123a05cc0b50082037c05c8a5311c2000434e803d0762090430685ed029618dc261843b0966032a06fc001008201d405c820d007a199434a81eb087502e6795804081170104452808b017200dc40f806f01570aac0004079910a207c000806f081a02ac03a86950eda1d3494c8ab5103e1fe40428089075601e426f80de817322941c1881f01c227f43b6869d200215342d689e9092e02e2070c0370d62021c9e789828117010405a88a5000201d440f808b138e27c4051c08701120e9a045c08b114a207c07280a310920382072c037010e02244c183a713090386452881f0d6215340d080b88117000403a88a5110a022c04480e10a762b244428089228a10ec351838f203a4cac3fc80e501f2253a072c08501120ad2070c00100ea229499587f9010a022407089cd156e25ac01b884725fa1c1c15a40e1810e0654000807501c2258c26b894f0c1a19c4452932b044a03944ad80fb0ede16b44af40fb8de203e6818894c81cb18342be87ed05ea24e2070c0e5006e0382072c8a50ff2022404282b5044a207c358800100ea0fb44f840e1800201d445287f9010a02244cc889507d902d602380008157211c35889fa81471d3405a80aa80f32544358837d129901be3698998808300040238167069626e40008041142a0d5c41080e480830b1c000402983f212cc0704001800201e401488dc8003000402088c900530e64014400180520e6403780010b6223c2037c029010a01bc04480a305660e64901843b0fee4a3432b890e8147028c07c8399020503e6042808922b9028e1c5839911a501be01b83b90051015e56e90308003000402b800100f22494020891300520214044806f0ece24fc15987f71ebe028a037c00100f20d2c02080ab00de112206fc9910b5e245a020c0410002037c54785af1295037e014804101be0e6447540e5930e1ac44ed40df8b5e000406f893101f2218c07240f980521da40208001125a02ac043808b0b320b0c49540e5904a028a06fc041000216c42d6892c8083037c0208a0481bf0004020894b008200a400080ab0b622abc990812b0a222c344d9405d806e26ca02bc037122d01060208001046d0106153802900ae01740208adf0b622a7c1cc81128083015c02e804101be03e42d880e481f3021c04483a313f903960438089074626143c3854c81bf010402b805d0d6227f42d888c10a99010602b805d0052022c04488231106103433f843b01ca010406f8d4b13f903961248abd0b621e1c54b40418002269c02089992002008206fc0290e6e037c2d892f1152d037e04380890d4a3fa4069c2251251017600080870116022448f893d127e028c35088231106103433f893508763fa412482251252245a02bc0010116022402b85b1127a034c051405780ba015a051c001010e02241d1891e80bb022c044853b110622ec44588270052021c1d1918b136e0e34107405780f200a40008087011227ec54f83a301be209c53188bf0e5a1d8c2da8610805300040458089128e00a457580570b622aa43fa8af714d61cb402e88f715c5017602b8001128e16c45548af70fea29ac396853f010e02242858a010b6a4a0a02bc00101fe251a014c001128e028c8008ac301ca01e4000892f006e0ed401481d1151100a600085af128d00060008a0100f200045148037135a00a44bb808701121ac42888929103e04ac112882d079500a600080791452021c0458085011200dc4d68a010d6224a4411822504561ff44418ac305662bac1f681bd0cfa2b8a000c07902120e2c02b8029010e022c04280890c9a))) (q (ReplayFast.packedGroup 6 0x10fc1f0847500a9029e1ca80388033006472d93431b7a00dc67e80a7191e006472d80c11c06064439940c1814e323c192852c814f029c3b680191cb616b42d78e670e4a30ba053c03719fa36f400c8e5b1c0606041068e8304563d2c14993e105fa202c2d6858d251a399c3b2876b005f1aa402140198e1a0064647802f041a08ac6de92b924c23d2c1038e7c805f3ff4617802f20022f5a017cc2f069600643a781d30b62399c3b58c2480330c8406c813f014e1f8c02a8019018214b401740c1806e33f46de86a1076602b40608e030eda0c941c2939106e606ec213815b04320dea00cc03719fa36f406c813f00322304017c93b082900660178019005a293c1d980c124b212c47018189229903663f1801700a9029e06c8e0303a236f4053813f006e10540c88cfc814f1f0405340918122024c22d40e98c6a01ac1b0939e81cb378c1158cdc81c70b94062863904a9032e1c98020818b031407c8e9a818b03140658047000d032e1c580c59d5235cc07d8e0b006e341c06580c51d260b1c00387691b8a064461c819d117e4c442da85fd03ae3f0c0d280e2817f3c8c98884e7066620cc409878d078a0f1c81892ed01de073c05f40c59ae60b1c00380371a0e032c07480e526224bd475180c523163a942d887d5187103a607d8e0b019622dc45f932b10662b1c53640e583b24bd474440cb8ca203e474d8c95045603ec70580e51d5203e474d80e9006e341c64a822b071635cc07f8ea30c0e03ec7059037265620b4405928d23961c241e385e3019503fe3b380fb1c161a542c78ea881f32e4c1cc80f881f70e5c074c0e91d3603e6347800681d30aac00340cb94ba3aa498883c71e46139c1e280ef039e0b8406540e59d4a0c141498dc481c301ac81840df80423b9c65382b10a99016e968805b0842154a000c00102fd034e00082888197000443340618002018205fc0011f9500ee000803a817b000442140b980021dda05ac001286902c600084a8815700049e840a9800225b2051c0012559027e2078e2e813b0554024409796d607845cd408b8d2a250a043c44122a502062d88eb080bb2e94040805d1cba0aac0c58ec280bb017476b83991749017601b8d1900ba19b4023803d0cca19ac76a8d810d2a3b2c761901d1ff501765d2805d01030e6476b405d80ba3b0c548857f1d1e0a3c650823506dd01765d2838907320b1c76b404198ca318c3568c68804701045bb805d003a2eb4177802280bb021c5e0805d176a181c5e28bc9003a2eb40208b77006e007c2e281e5263e2e5c2998621070622e48e98b5080bb021c5e28bc9178200dc00f802303422c9c10783350a95008e581801d80ba01045bb8087178200dc00f801d13762c9c01180791769008e0208b7700ba00741d6876f02d21c4c338401d84d62c3c02e8087178200dc00f801d164e158c5e480231022202c3fe88831ebe45641d28007034e123c26f8bb48047008c01b8778803b1a9c0208b770756008c587805d0ede021c265852b27664de45d181831e821ebc00e808080472c3c02e804116ee1dbc0438bc1006e007c09580230f862ed4107827b164e0eac35392930a564ecc46a8ba30102188a02ec05d04d5020e056936680bb00dc00f833500822ddc3b7808307564a4c045812b010e2f0402e8bb5044a21da045c26b00822ddc3b78083075600dc00f8225010e2f0402e8bb506a2204443c92930f09020e0208b77010613145e2408380ba021c36e85c5008204f45bb407984f6083a02ec05d0106202c7af826b00f200dc00f8335010e2f047968b268107089401b8083003d01761128037003e295c0208b7700ba0eac11c864480bb09ac5938887010e2f048008bc512a60172043c08b010e2ed4214829f1746022c085408781162c3c043861f0b5e2e8c99485c481131a643a6808881171a64043874d00822ddc01b890b16f62eb42d68ba3011312cc9948685085a14fc05484171052025c26d8c0b0962087c3f6408780822ddc3b680870d2a1d3494c8b02810f01045bb890b0a461a5419481fa81074f84107405f8d423f4c3d6805f0de501060208083076600dc00f806f8182083a020c087178a01045d1806f176a4004136406f964e00dc00f822b00de2f0495c820e810f021c36e806f00822e8c2d685af175a2c3c91985c4810f01045d185af04de2c3a037c20f010e2f145e48037003e020c0c8806e810f2eac5e480411746042c000820f006e007c19a8041174624140cd8191164e0b8c7a593e124c21e2c149858d030a202c141828501de16b4946933705121d9435e80068107046c020c0411791015e095824c808309ac01b801f00822c9c02b806f178a020c1718f4b24c24ae40bc828313ba2f02041c90b07b101be5938037003e0cd42a5830517820a4c11283ed05c5015e0208b27006e007c587819d117e015c5e280530cae2ed402ed113000d015e5878041006e007c19a805705c60a3202bc037003e2c3c0ce88bf0786242c800869d26d62eb43c890c326ba0cf47e193e907be00cc5cb812b02f203a45a84041806e007c0c8804106422c3c2d8852d1759010601b801f178a0104587819d117e195c00387a116060c442e24041806e064400f400ba7864e02000c001008e015c502805d011201044ec928710420cb400092c500de1ca440b939f0162002c05e80830cba) (q (ReplayFast.packedGroup 6 0x1b74545801d0022084410c865325d21eb424493968023017436e801d0d9a0a6414b802f0d52004479187ad272e35fc244873f04ce004a017c05d003a0994746833d01ae3ae2012c0371a2d0076017807f012e3b4c623808b004a007403887bb1d82014c64f8311014f19a400c409787320072045c037003a01fc1cc8d16805f01fc038801d07322a2c0b24025804a007403f83991c39007600e8b9d087e0a3c214854306b2155a00ec07100fe00743b4802516d600dc00f805d01162d1c04b8ba1014e08ac16688ed05fa00ba053c097174201fc03881130039025e01b80710102072a045c07f00e20e2c00e4081801a0dac1a1407181160e2c0548b05010202a4012809700ba029c0458071214e418c8e040a98732022a053c02527e9022e01293f501163ae403fc7e300fd022e9fb803717ba022c11290fd27c24cac416880b251a01744cd83c70bce4cca045d0fd051e01fe02380250002030c6bd407185ee00949fa80710b6201fc6238399160901fe03885b100ba2c143308401188630cc3d485810032156c061803d03e63102038c07f00e23ac40618eb907322e6a038c037004200942a68e15187e3adc0388d7900ff011c1c58eb880e301740ce80a7117e3acc8c58f230c163ad4354884b01aa0a0c0d58354804b0e0c1cb802521fa01fc038800d003101fe1cb802500e2006418890fc80e301c4012839700fe19a4760407f804a0e5c3dd8022804b01fc038866d004902062d88d7880ff01c4061807f010219b400c408198820034040407f988200f4925808080e30e5c038807f1da6030c75f407f80e201fc061808b04663ac2045c07f00e2030c01e831b0bda00643328ebc80ff13141cb90fc80e30e5c3478ed3200243f2012c18b0031003e19b8821104e229c40c88bf262e4c442d385b5151a3a1a006c0250f8500061ae8001018600f411b8aac8003000400686330e8614241ae80c30002003431985d30a0a2eda006c00106ba030c01e800d18b6003c77e866d00324ca42d5400f8d8617fc0f4400d86ba030c779400186ba030c01b807f007a19cc3a180010d2a003417e800f011602a412780710d521b0c4768225019a13dc00c40718d2a0d7406186f50dee1dac076840101b2315474d8071212503b676c80d98c261392054c33305fa1b7439480ed1572087435480ef0dea02a43b58a9281170d7401e80c300fe00dc000800d05fa2f8469386c30c061dac304930715562a640458018801f0b8416f8ab90666160a006c6dd0ce60d7406187291f4644941e2882f114e2064945800d05ce0d941b1915306621584693889d1a09003627387290d8222349d1878910e619bc2bf800f03aa0534006833b0c964bb2007c36306ce0ce4325400186ba030c01b807f007a1ca406c8fa3224a0f14416882f10564cac4538819251a4a2c07d86b5001e1dcc0ea8000801f2f842d781d91a1d00063948333059a4bf48a9877306d21ae41048045021a003c00040d986ba030c01b872901b203ec05186e1060a30645e78c6d117e4bf441981ab078d03ee1ae80c3006e00ea06cc03706ba030c01d835d007a0a9c061803700fe19cc39480a30dc2306445b88b9117e207c40c883314fe0f1c603877b19ad022e2da8a8d10564a341ae80c30d2a250c0ec84aa80ff0d7406c8633007a1ca43a1803700fe44941e286a9105e2064332863b0032454c04584ce80ff01fc332801880ff0bf401b866106ba030c3a188b518ae1c9c199872900fe18ec23c81ab043901fe33280190cc21ca44b39125116e22e445f82fd2656206441983c703ae00dc3a188b50e4e2ecc97e877300fe08ba06cc63301860362076c3330e5208740bb91530bce1e3488640d98cca006433080d911622a9436d40d983ca10742bb85cb00fe2c8a066c3b101861d0c22f8665053a362c62a8e271532085c76c40a390164cac946882d02521d82024c66d0032198439186730146389c30980cd049e223c8b580491c12208441388a7103222fc2d38746819b454c55c88170d520332051c6610146223c8a98ab910321b8499340a380924b1441386e1117e306201dc03d0e861c9c6f084e9014632b434d803a8147363c3a187271c561c8c051912501b2021a051c7431c561c9c6f08d8f09d2028c55d8723007a19cc17f83030152036460c8c93116e0aa425040d9849e00f43a18e2b0e4e37846c780a31dde184c2ac86a92482036474e880b0afe1fa41f540a9957208740bb84e70d82073c43680a881471c8c01e86730e86108c07c82fd060603ec07f80ed0cf2454a01dcd8f157638ac01e803b0846028c07cc6d5078a18ec07c40a38e461d0c17e80fb05ba03fc55c821d02ee139c07781cf014503fe127863b09ee089464940fb8e8601249308821044a20648ab84f680771c8c3398eef0c2603ec07f804906aa18d44108827103e206445f882d22a61dcc3b093330b4e0f1c16f810d09ce00ea07fc67305061a343548c930c622ae207dc723224a0a4c9628fa309ce082c31e40f9905e20648a940d98e4e3a746c784e90d71030632d85348073159401d401980320e6401c40a78cae067445f40198fc6083400c82c7008e006202ac31705f500663868dbd00aa30bc00c80a71c0609cc0c88c8f0a4e19da02ac01904e636f474180a71c06067445f8657000e008c0cd8a4f0b5e396c29f8cc301d6) (ReplayFast.packedGroup 6 0xf61c590fc804f079420e92330706009c0a2803d0f6606d4269403d871610740f292330706009c28f830d25d21254184800f093a09fc8558f2f23be001c2d68ee7212a3baa013d329083a155c919838b0ee207942eb8309007a003c02681bf0eba1fcc25289cb04fe009c36f8ff6809b1b1c01ed3290d321a9c1c58757080600f435190ff007a1a641c5800f006e1a9c3ab84030d3e272c2d68ca7004208ac1c180df060a388a01ec6990079002e005854100a21c6438781e5083a013403885130a3e2c8c133809b23e20f8a038c41d093501a620e807d0a42126a028c7190e2a1c3c01b841d0d32014405080a522b5014634c871903ca1074026803700d20d0c028837f01b6098c04d884d02a501a638c8091010a0c0406e825f0536054c04d400b8e3a1c6438a870f03ca10741c4804d070600dc13e807b00fa09fc13b811d01362334005808501222134111400b883a48cc102935f26c21bac046800a809b01a422e4027813205cc0268069006e09dc8ef80271412206c9ec406f857e13b4895403b8fba003a000c7e3058e01bc01d80191ab200043a18da900e23824982831280e338bc2bf81991166228c4b4809e80bb426c268403b80de00dc01e801900ea000401d8d2f00ba15fc5db93051d410176394867300ba3fec47c88a5114622ac022881f102a20cc0748de4807701d40378037007601e403f8fb500e101fe037803700ea00ec03c8001260a07c4038c05d114622ac946881500e101e60008021080234149828b36807701d40378001006e00ec3a18c21003201e43368cac80f3177c0cd8743003219b40fe8abb00f24a2c2bf8a830b8901e645188ab251a205441980bf1e464c443b983c5078e1af435f81d50606034a03ac06f006e00ec00c8d9318e2332c01e8d490ab216042bf8b4b1b0635c4982862d125e01e201dc06f0e8600dc00c803b00022fd46658d931a9219644ca93171b0615fc00a8d70807700f43a68019007e01d402e88a3251a00ec6c98d71067a360c0b680798cda363a03ac03f00320b143f281f080770064332866d076600fc0378037007a1d3403a803b029e07c402e83cd114622ac66b928d017d01d600c866d1bca3a842e98efd0afe0caa038c8f91ff60114199872906d220cc458850d116631fc05f83c525da139c17081cf0c82094407780ab00c21402037c39500ea1d0c00c8665007a17142f68bb080bb4c5c271405783ea1dbc041938726f633d2017c5af001d00762d6800f801e0e5c00e802f16d501260e2934705a9007600e802f0489007600e802f8732003a012c3330f15007602e801d163a009403c802e804b2e7c3a6801d163a003c34c80251ec6083c017822b05260bf41828ba10a461c0a017c7e3173900965cd802517562e72012c01d163a003c115820f066a1e2c2f191cb0b15007600e83b300dd00463318018801f017401780250022007402b803d00e228e470b8d7b001e3af43328019006e343c03f80f91d620bf445a400f802201c402b803d00920a9c00e802f147235ec6e583370d2a4cdc36183cf0c260a0c398839f001e4c3203fc01d005e00440128057007a28e40388e170bc235ea024c071002200f43a6802f003a01fc0b680491d62100401f8e868093012403fc071002200f4017801d14723262038c2ab0021015e02380108093068400e4035903e4cac9f08271044a015a017c011007a00440238035005e3afc1638010806b00440178037004a011c33386611c2e35ec687805d1d7a1ca41998613006a32641829129010e4494417882b049e1aa44538819251a49043a385a71d0d00d60088047005e199c6bd80371a1e009402e8333054e01246e5402f804a004401780351c3500be008802f00e2011c6be4071802200d633681f3003100be02e8011006e00bc68a8357104222e479186a911b60a0c9438dce805f0044394801d034200dc330802f0b8e31ac6889129224a123c41686a9044a1bba017c011003a068401b830518d60d5c45c86e11e45009601780350022017400e83ad00e23ac4012897f1d7e19843368ebd003210041458e8680e3007400883ad0ede2ad401e40358eea0042017c0250d2e1834315801d006a430c07a4025807a0046545801d00223b4c01283d91d8100966e8801d00e2387403f807100ba00946bf80111da600dc68b822b11da172401740719ba200946bf833700223b4c34f801d075a1db44bf929b1d9e181c0218c9f0fb620841c791c71a2d010e1d6897f064a084c9cd4025870637440088ed300ba3874038876b004a327c01b8d17066a08ac3c5829327c2075c17e880b14ea010c94685b5093d00966e88025003901c66e88e1d003a01c403fcc9f004b064401240719d7200946e8805d1c3a0044769801d066a08ac3c593e12572178c4058ecf00464a34098930507b500be68b8e1d1d7235fc19991cb0bc61e2a008c0111d8210a400e80111d822a2c217801110a23b02008cdd1014e004440f932b005e327c01b8d17066a0af400e898105060e7a017c011265600dc68b8335083e0d32008c05d116e030433480370032345c0088c9f083e37440388ecf0d3200bc70e8305052501c64cb8442805f00743a6861316f63ae419e8e8d0f4a45d41f88d7e802300dc68b801d076602b4353801105aa260417e831d044a38741498dd0802319a400c80c1116e)))) (q (q (ReplayFast.packedGroup 6 0x16b4204803a805f010c01f860701be046c0968131007a0cd42de872d067a02744e288b9050614cc15790b2802f00bc29f843f002d00be00b8053034200bc0074017802e042c034c00b003201463348000805f16bc08e401780a6015c08680d5002e014408e4017805e015c08680d500d2047401b8847033a22fc00b85230ed64c84300812b1be5005e02980a1020e04d419e8109002e03fa034c057021a0354028805380d2014c08e800b04de2072029c037033601a408580f500ae04344238053000202bc1b6406980d2040c04b4135820e015c08680a11556054c0c08168820701a408e80570d3e16bc00786ff07ad01a6034800f0b5a041c16d802280d303d429f810307b2000402b810d0142002c7d2801901aa00dc423822b0e0a4f847a58821105e202c0bc806912d216a409a865f021212bc01980070c2e11d20c0c0a100ae043455585b50fd603540bc831880a30644388400180020142072c00101c905fe00092b480830004020417d80021e420a4c001029105ee0008686800f0004003416f8002076a0b5c001256505a6000844a82cf0004858416580023c420b1c0010475057600090c882b7000443d415980022f120abc001106d0556000889081e700040794153800227920a8c0011d2d053600090fc829700044d74145800225220a0c00112e504fe0008584827b000475641398002371a09bc0011a1104c60008dae825b00047114129800238ea093c00118a104960008c64823f00045e9411d8002318a08dc00119d9044e0008cdc821b000471c410b80023c2a084c0011b35041e0008ee68207000457240ff80023aaa07ec001198103ee0008ca681f3000464340f5800232f2076c001198903a60008d8681bf000471f40dd80023c3a06dc0011bf103660008eae81af000477540d5800237c2069c00118f903360008df4818f00046a740c38002280a060c0011a8102fe0008c1e816f000460740ab800231a2054c001192d02960008c6e81430004786409f80022fa204dc001187902660008bf8812f000426c409187524f8202bc00100ad008e0008022811b197c00c408b8b4a003a044c53f001d00a6056874d270e0ecc34d8028810f058c00c4069a77a0f1c0bc81d700d1021622c8ceb197d020e3f881ef076602b40e386a7064e104c9ea84a680ff168c007407d8b5a01ee990800e80e30b2c007405180a238b402bc395004501460288057001e0f0c77f8de3066a01c474f85cd0e5a2a843b182fd116e22fc995881f033a4f841cf8c59044a0a0c03e82a9195e0ecc0ac40719bc6015c0078eff158a01c40c880e719421dfc20b812b026a09c41aa861d1016067c2c6928d01fa4c446c84071933a015e77f8de300e23a7c396805718b200dc696819d117e01ec3b140719bc615140388edd26a205e4028931b0c3901c64e4805780fe3bfc74f8de30e5a015c71680371a5a0cd40418763116e22fc40f883307420f1c0eb8070810700dc696807b82d6428430e4057806e1d3c1d683c91dfe015c03d8ef71bc634b419a8083195d01ee03d8057010e02146c881391a5a378c76e8ac5096602dc0b8845b146a0a0c04e8e9e810b015c6f18d2d066a32bc042876d1df6152c0368ef6810b015c6f18d2d066a32bc1d684970c7e1a7c77b80838a963bea03dc057195e0eb41e1874f01061dbc77f8d91006e34b419989030c7e3bec77b854b1bc5015e1c7805700f64fbc6f18d2d066a3bfc76e8efb158a02141a7880b007e02249468e9f0c423bda03dc19b0eda01ea043cde304b23bec6968335195e2b1477f80890a963bda042c0ad076604ac56b4083870638b2040c61d04e205e4405878f0b4901fe9828bb480fb067c71685af18b20644028407b81e624da03cccbb277901c66f1932b04e204ac0bc806984b60702028c0371a5901362308493003100f60268e0f0fc6382401e800b0032197c062838b06a6354c7098e0d1b46014446085ff19021aa420c4051809a383c3f18e09007a00dc6718051001e368c3a78e130716354c3b38e070b6225a460a880b159e40dc64040518d3e00f43b38a0d0b5a381c29187aa809b1f8c70480478016029a01ece110003002c0238000801b0064005c0370016003498f870f25e1002e0068397263e1c3c20e804d22161d2c13a800d263e1c3c0058397083a01343a587590eae01a41dd81e515964ca42eb800f0e321c543e1812b0a2e0144130917718f61134038848d007a4e5c21e8281044a0074010854d1e9616342c8924e807b1aa4130874b0eb21d5c1cb800f1ff212e401e822500f2075c2d6802124b6032c3c5880b1c4a24746ab40798eb2003c0e281790b5a01d6010861d0a9901c620e931f0a824ca426486cf1e5d0146006931f0e1e1d2c3ab800b083a0794885815d2652175c1cb854115962c8c13e82770dd613ec028848d16d101461dd80e2809b00341cc9329001e16b4063403d8da20a0416b825c804f16b4010400d801a00f4994800b009a062c013404d807a0134006c03d0622003201ec00b083a442c01e851d12660c4a01ec41d0aae09bc0a1812b083a442c994800f0016079402882c70079014620e910b004500f62e585470e8e22942d6932b0055009e16381f68017011c20e80272216153c00587c2804f009c01b841d071204dc342803c804f0e2401b802701020e2c026d32921f9) (q (ReplayFast.packedGroup 6 0x1322019c037003500b657480fe803b00cc3bf853d00b61ce41cc84870aee20f429e80eb00b61ce41cc839b2632002c88a84f908ae00743a587570ea200b401f8a2d1486017413089f522960be412b86d700be0162016c739107a016c1cc800b0a7a153c98c9115072e0eec1008047236200b404f91ae80e738949888d56803b023c049801c80b70e2c019c009260a008a018c0cd006e04a40c88726801f003c8dd80af207d003e07480b72075000e214800f005a10ac01980110006016c01884f111522a0202dc00f005a10ac01980110e6e01fc97880031e5212246a5883b261e00fc28b87990ea2016c4374031805a10ac0198011000622a4007802d085600cc008873700fe000c327865500fa00c410d8f4f01664c8a019c011001e1cdc001853d13e63ca48bb402d801600b4277800f00221cdc97884b70bb60074324877e805b10ac00780110e6e000c01683f51e5214f43bf883b022e4aa43a88b3b096900b600780110e6e4bc401683971a962bb2016c02d001e00cc1cc800e80670e5c00780110e6e4bc40198046805b003c73d802d001e01fc03884b700e501fe1cc879e80e701fc03980af237216548af4073a052165481e402d801e004439b92f1006613042158073032e00b408c837480ff410c05791be80e7003c008873725e2064c25b931d00fd011e36480a716e900ce0078d4b0021003e2148001008e130c007803303920022019c07302b1003e04a8073001610ac25b841708520234008853102021374000815b014e16b439e853d00060144007803304c24b4414040338066025c07a4095811a01cc0058531085612dc214800102b6004479485190b5a464c03f408d8046004427684f10ca6000c130849880e700242158003002201cc130807d882e28b2039c073002201f438787190a7a47d203ec0030fc601cc03e84ed07ea3ca496c803f260a12dc3cf87d100ba0254140407d8022194c27886cb0dd21b9c9dd92990022000c53e930326c60c4a039c01100061094244851900120d7c981917704c209a438586530dd21b9c94c83128023004400581028023004428f80110ece20ec3f180a3020e13fc01b83990f3e0e5c0398b91176e007c5b78ba7066616f40bb91cb1f46093c7cd4073811a03141ae8073177a2ea403685bd00fa2b342f7895910e101f6567833d116e4cac59c9037164100461cb8107001610a4051835d00224a9c085807d263a048c17280c5011a3a72085c86b077e14c2051c01102160e2c2148d8f001a028a085c38b07321f8c5a580a30a3e0232051c38b07322d32008c047002101f61cc877f0e720e6a008c00b00fa0044214838b1b1501f6083800b0022029c2148ed9014e004401b8d27072e3bcc713872f01464bf4095807c821304ac03d41078016040c1cc852302060e5c01b88a125e21cec390810716e22ef4095801f169a2ee405192fc820f004404684291765040e21480ff800e023400040d982a2035c2db80d881ef022403f401988660062079c435003103a6235801881cf11a400c40d588ce006205fc46d003102ee2388018816f121400c40af88e60062055c47d0031027e24080188133119400c409188c60062040c483003101de21c801880db15ec00c405f8b0e1762007c5a9001d0166259800e80a31d3c00740298d32016200ec5db16e6176200dc01b0e4e00a400e80210ed6002415c852300bd007600e802980361c9c0a58051002e00a400440518e9e006c3938673054e0144004406980361c9a028c0a502da00ba020c00b003209bc028401b8fc601a2004c023001600640048081003615dc020800f0e9e01dc29f85cf26421f749e684991676115425b841102e601b2020c01b008202bc000800b003216bc3348217024901060058019008208dc00785af024a1f8c02840418102006c00ac76b0a462432004c01b0fea003c2d780ab222a00040738409010202dc0488099002e002400a811f0c520a1c04f804115b203da004c01b01021fd400785af016e024404c8017222a000407384090efe04ac39e838f0522027c19a9015023e1ec400480410175026639e853d0d32184c28d924b0029024600d87f5001e16bc05581450aee020439e80e70a7a32843bf8975096e12ec25e874d056e227430992671492026411386b30e5e051c4cf8411266e23142b680bf024a1aa4909811e8103002c00c80070fc6197c000406d8776122a00dc01b218e053200dc16500da000400d80e9006e059c0a6853f070605740be931b1f8501b6000816500360e24074401b806e059c00d814d0a7e011c397806d0122052404080170456058c004815d08de0f7c00381ab01a903a607980e881eb16c409240f38b62026206ac00b003202fc8898001024e00dc04f85e30b5a1a9c0f080f30bbe05f43348155064205ec05b83890132472c4d08225273a0272050c47f0031014e2d680fa80931244099801880870f5400c4027806e009a006c65f0019006e06b85b1015500261c18043071e0eac71083250eda1a84024814f072a006c9a2800907a22bd200dc01b09d629e496b4049808624ec0a6402f815a1f8c1d9803f002e0004350802f0092014a04bc18f001d014e06d854d0272044c19e85ad117222fc00788330a7e0f144618704809302b401f83b30322030401081370df2058419e82fd03ae22dc40f80488077) (ReplayFast.packedGroup 6 0x145c00180190141004600e80430aee004200fc053007a007400a802700d2019c021400d801a00dc013801e801b00343f18025004e00c2012c7e300b20ccc35b86af0d520094976881900ba20bc6f08ddf078a00f42cd40258d7a1afc3958641004a208440c80392591009639586bf0d7a01643208025004e083c943806b05523e8a035c5b506664f3c0358179105a22642c9853301150096199834d004a248c8e582cd1016073c1818783022a159405e403986662084413881f065a21f445f882d25fa044498883c700720f1202ec81710324cac40f882f01c1016635b86af0d5201643f1802700ba2c7a02cc02700b201b41788b2480db009c5d94059804e2efa019c01d002a38cc0018042805f010406440158046010402a8053004e00cc0178143002900be020805500a6009c017801d00b2155c2a891e300da002c22a804b098601e200ac053003a01642ed801503ae04ac2d680210056153403a880b1f8616349468072802b01ec00a807080cf014c019804b1c66019a031c25305c22ae2030c605010e08a411680ef00c208ac199872f011a018c1b48ab9102e1abc44c830b1012178c2c485b2811b03bc04381cf01621f642f181e680c3073c199872f09ce16fc79188b711724cac44c881925fa4b2403087d712e1021e30283330e5e472c9888177123627148538229045608b445b8253039a03bc99592fd00c2201418740858eae3d9a041c0530bf9019602c813b00c901fe00e8122805f4d14017407d806a038a03cc07d00f20204073906a80fb41bc92180bb24a501e683880bf2489015e02b855080230044043407789f2011e00e87b90b822e3200cc019008d01ce00c8072800311dc000406d800200641254069803216e2033c0190b3d019600c820280bf2284000405d92aa000202dc18d0001016600c926280af102c00040558e960002029c769000101463a4800080831cdc000403d8ece000201dc019007900d600c83ba80670064100403180322dba00ac019002900be00c8204805b1d5c15f4007803a1aac0034029803a48a41ff402787320002011c38b0001006e3cf8101142d00661cb8000801300249378bae8013170c0044017802e006483580ab2489006604880d520e1005e91f9069017648ea00ac1b1040100262dd8b8e80031f8c000400799d603da000c009001600540038017000200dc0478068802f00540194001802e001c00a8001003a00dc060813702d601a439685c911dd001e00580150036006401b8007003a030409b8113004205ac19e85bd00da22dc45c881f10b215a41cf4019802a006c00c80288037019c00d4019804e0056005801d002a006434c802302e200b4014802f08b200fc36686fa805f007406c8437000e015c02d84d507120eec923402980b201fc27e8028805b008c00c8015005a01fc3628028805b002c00e8019004605c40428015000e016c26a93030e1e0ebc07f402380321a6400a800b000e015c00e83b3015a0ae415f877100aa3d7403f81ed086e036426a92708033008c02b801500320d2c0058017006200bc01640318002181c1a58007003a00c409c80d301ca15340bf806d0b5a02242a784090f96189442b8568806300c413d805280630cd4303801d0112153c2048629028202a407d807d0f961cb40328161013a2714114822d01de14e429b80a70172200c33a4023802a006400080db01ae008c00b8191007603b2011c01501ae002c2d6808d01fd00560058023006a010407f8051002a00c2028c0ed000209ec00b4041806a008c00c801d00a202a403282fd0a5a010407e40518016000400e822b25720a4c7a593e1002e0c140bc880b251a03fc0498015027900d610b800b02ae0002018c04101b900b60208030803301e402b8131066a037c00e803d0016001c000812d112e16f400c80f904560d34408880b0b5a21e442a808913f2479200cc057006a04c2003c009003200b40038051006b00d445b80570336007402e819101be0cf40964051801200b4011c7e50045001e02f8051003a04e4003800b00ed017e004801d01b600b400c80c700be04ec04a817f23960894041409580121f94016405f80ae0c4a028c009018610c41348516805b002403c80010012006402f822b005a036c005801d027201dc00380c30a9a05fc8e580c70b5a01440448514805b002c0168019066a000402f822b012e025400b80990f95025e00080a701b9025600e802d15d205ba016c0190002017c11593e1265620b4405928d003a002c04a8f4b22524ae40bc8017012600b409e409580be002c00c80010456015c00e803d00ee001c04c833500ae1f2c053801715d204a2049c72d0ec616d42e1807080bf015c00480190336007407c80d3015203b402f80fb00f3070c0114065954201e42da85c302f201c202fc06502c21be419e809d03ba03bc45b932b103e4f8413893bd008a043c005812f01e61edc2704019803200dc00d80a4803300dc00080190182007409b8113001601a403b8007002a005c2e482868033030408980570236007409b800100ca00842d681610df20cf400580ef03ba0bfc45b807701e6006405a8885000e1e7404684a300bd023e00a80fe807700ec314408d8d9a01fe00e85db00b3016407b407d81f616f4054405f87d2005a02ec03d0322026a02dc0d9086e49c201fcceb00de))) (q (ReplayFast.packedGroup 4 0x239c8074003802a00a401980088003002c01a8019002e020c02f800100060022006c037007615346b78e990042217c74891d9001a1b544b392071926018c45f819d00c1006602d8017803a001c0138b8e800f001c009c00500aa1c3c001854e80130de400b4001800a00747948b8d0001001e00380090023005400285f900ee017c024800b006500260038035002a007403f8009001600a417280792326003e0ba804e8013005400e854f0aae02240328437008e0b92003c05b0c12016c2a680350696496c0078011000e004c0c18185030e00242e1809324ae46cc92a88b72656032c01580451eea03c2009d183230a4ef42e1855f0ac2208497b8d88800f016c0028179000e04ac02b401180b601c403d81790256001a007c01d086e16d41a580090e5a1d8c45b932b021200aa004c027175d00160058004800f29bc03a400580a600f43ab8027000a012c004801b000d00260138005009600740164007800a009c13b801d0046057c0298051007a012402780cf01a2464c009802f00f900160128023003a009c02985770062003c37d8007000a0f04004925720e6020492a400f804a00f4029875717a200440428027003e014400791770a2e0062018c053007a1d5c01f804c804b0044042801d004e007c0298051007a1d5c0378bd122ee) (q (ReplayFast.packedGroup 2 0x7402a870f0082154401481210026010c0b9827f04ee4e3c06780d123261b9436c807c800300d400e80070016000400a80c500061f8c0064003802a01fc0148011020a17cc001807b0aae154425b935f002e003c0044017a49a495c2ca9182801304fc42e934d001202ec923913d11ce445a004d073203e) (ReplayFast.packedGroup 0 0x46002c00085df000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39148 : (runProg 6 (evenMask 217) (s39148,get4 s39148 0) p39148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s39148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,Z6719,(R u1 Z4 1)⟩,⟨(R Z807 u79 79),(R Z4415 u93 93),Z7620,(R Z807 u79 79)⟩,⟨(R u65 Z1701 65),(R Z4970 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2506 u108 108) u110 110),Z5592,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨Z189,Z3800,Z6864,Z189⟩,⟨(R (R u84 Z1019 84) u116 116),Z4634,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u52 Z1835 52),Z5238,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2746,(R Z5706 u127 127),Z2746,Z2746⟩⟩,⟨⟨(R u71 Z367 71),(R Z4039 u12 12),Z7056,(R u71 Z367 71)⟩,⟨Z1191,(R Z4739 u12 12),Z1191,Z1191⟩,⟨Z2035,Z5382,Z2035,Z2035⟩,⟨(R u57 Z2941 57),Z5863,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z606,Z4254,(R Z7364 u31 31),Z606⟩,⟨(R u92 Z1424 92),(R Z4843 u12 12),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2259,(R Z5487 u127 127),Z2259,Z2259⟩,⟨Z3324,Z6348,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,Z6757,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),Z4458,(R Z7698 u31 31),(R u65 Z856 65)⟩,⟨(R u102 Z1751 102),(R Z4990 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u52 Z2564 52),Z5634,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u102 Z286 102),Z3854,Z6910,(R u102 Z286 102)⟩,⟨(R Z1073 u93 93),Z4660,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z1885,(R Z5291 u127 127),Z1885,Z1885⟩,⟨(R u126 Z2813 126),(R Z5806 u127 127),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u93 93),Z7158,(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z4779 u12 12),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u102 Z2069 102),Z5400,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3018,Z6012,Z3018,Z3018⟩⟩,⟨⟨(R u46 Z656 46),Z4296,(R Z7425 u31 31),(R u46 Z656 46)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z4880 u12 12),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2339,(R Z5509 u93 93),Z2339,Z2339⟩,⟨Z3375,Z6452,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z6789 u108 108),(R u1 Z41 1)⟩,⟨(R u84 Z904 84),Z4492,(R Z7776 u31 31),(R u84 Z904 84)⟩,⟨Z1782,Z5030,Z1782,Z1782⟩,⟨Z2626,Z5672,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z311 7),(R Z3895 u12 12),Z6939,(R u7 Z311 7)⟩,⟨Z1108,Z4686,Z1108,Z1108⟩,⟨(R u102 Z1962 102),Z5310,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2848,Z5826,Z2848,Z2848⟩⟩,⟨⟨(R u106 Z484 106),Z4112,(R (R Z7261 u31 31) u108 108),(R u106 Z484 106)⟩,⟨(R u121 Z1270 121),(R (R Z4798 u12 12) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5417 u127 127),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3060 121),Z6108,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z700 u110 110),Z4341,Z7474,(R Z700 u110 110)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z4899 u12 12),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2412,(R Z5551 u93 93),Z2412,Z2412⟩,⟨Z3425,Z6532,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R Z6830 u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z947 84),Z4603,Z7800,(R u84 Z947 84)⟩,⟨Z1819,(R Z5050 u127 127),Z1819,Z1819⟩,⟨(R u52 Z2671 52),Z5688,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4002 u12 12),Z6986,(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z4712,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z5340,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u52 Z2885 52),Z5845,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R Z545 u79 79),Z4228,Z7301,(R Z545 u79 79)⟩,⟨Z1361,(R (R Z4823 u12 12) u93 93),Z1361,Z1361⟩,⟨Z2196,Z5445,Z2196,Z2196⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6244,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z774,(R Z4375 u93 93),(R Z7553 u108 108),Z774⟩,⟨(R u92 Z1650 92),Z4946,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u46 Z2455 46),(R Z5574 u93 93),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3500,Z6644,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,(R Z6727 u108 108),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),Z4434,(R Z7654 u31 31),(R u1 Z814 1)⟩,⟨Z1712,(R Z4974 u93 93),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z5619,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3806,Z6869,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1034,Z4643,Z1034,Z1034⟩,⟨Z1845,Z5249,Z1845,Z1845⟩,⟨Z2764,Z5791,Z2764,Z2764⟩⟩,⟨⟨Z386,(R Z4043 u12 12),Z7070,Z386⟩,⟨(R Z1203 u20 20),(R Z4745 u12 12),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2052 u38 38),Z5388,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5868 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z620,Z4266,Z7370,Z620⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z4847 u12 12),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u46 Z2296 46),(R Z5493 u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3331,(R Z6368 u31 31),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z6764,(R u65 Z29 65)⟩,⟨Z873,Z4463,Z7706,Z873⟩,⟨(R u106 (R u102 Z1755 102) 106),Z4996,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2607 u116 116) u122 122),Z5639,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u102 Z291 102),Z3861,Z6919,(R u102 Z291 102)⟩,⟨Z1077,Z4667,Z1077,Z1077⟩,⟨Z1897,Z5298,Z1897,Z1897⟩,⟨Z2825,(R Z5810 u127 127),Z2825,Z2825⟩⟩,⟨⟨Z436,Z4086,(R Z7167 u108 108),Z436⟩,⟨(R u84 Z1226 84),(R (R Z4783 u12 12) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2073,Z5404,Z2073,Z2073⟩,⟨(R u57 Z3022 57),Z6040,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z663,Z4304,Z7439,Z663⟩,⟨(R u126 Z1539 126),(R Z4884 u12 12),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2346 u110 110),(R Z5515 u93 93),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3384,Z6472,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3670,Z6799,(R u1 Z45 1)⟩,⟨Z908,Z4502,(R Z7781 u31 31),Z908⟩,⟨Z1791,(R Z5035 u127 127),Z1791,Z1791⟩,⟨Z2656,Z5676,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),(R Z3983 u12 12),Z6953,(R u7 Z317 7)⟩,⟨Z1118,(R Z4691 u127 127),Z1118,Z1118⟩,⟨(R (R u102 Z1971 102) u110 110),Z5320,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2857,Z5830,Z2857,Z2857⟩⟩,⟨⟨Z493,Z4116,Z7273,Z493⟩,⟨(R Z1282 u93 93),(R Z4806 u12 12),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u121 Z2125 121),(R Z5425 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u92 Z3104 92),Z6172,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R Z704 u110 110),Z4350,(R Z7485 u108 108),(R Z704 u110 110)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z4903 u12 12) u127 127),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2420,(R Z5559 u93 93),Z2420,Z2420⟩,⟨Z3441,(R Z6584 u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R Z6848 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,Z4614,(R Z7819 u108 108),Z958⟩,⟨Z1823,(R Z5056 u127 127),Z1823,Z1823⟩,⟨(R u52 Z2678 52),(R Z5692 u127 127),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4016 u12 12),(R Z7006 u31 31),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z4720 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1998,Z5346,Z1998,Z1998⟩,⟨Z2912,Z5850,Z2912,Z2912⟩⟩,⟨⟨Z577,Z4236,Z7309,Z577⟩,⟨(R Z1365 u28 28),(R Z4829 u12 12),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2210,Z5451,Z2210,Z2210⟩,⟨(R u126 Z3302 126),Z6268,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z782,(R Z4391 u93 93),Z7582,Z782⟩,⟨Z1659,Z4950,Z1659,Z1659⟩,⟨Z2463,(R Z5578 u93 93),Z2463,Z2463⟩,⟨Z3506,Z6664,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3568,Z6741,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),Z4439,Z7661,(R u65 Z840 65)⟩,⟨(R u102 Z1739 102),(R (R Z4978 u93 93) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u121 Z2542 121),Z5623,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3824,(R Z6874 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,(R Z4648 u127 127),Z1046,Z1046⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5257 u127 127),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2770,Z5796,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4048 u12 12) u127 127),Z7101,(R u1 Z396 1)⟩,⟨(R Z1208 u20 20),(R (R Z4750 u12 12) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2056 u38 38),Z5392,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u121 Z2957 121),Z5956,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4283,(R Z7379 u108 108),(R (R Z646 u79 79) u93 93)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z4870 u12 12),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u46 Z2304 46),Z5497,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3351,Z6408,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3617,Z6774,(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R Z4468 u127 127),(R Z7719 u108 108),(R u84 Z891 84)⟩,⟨Z1765,(R Z5001 u127 127),Z1765,Z1765⟩,⟨(R (R Z2612 u116 116) u122 122),Z5643,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z302 7),Z3875,Z6925,(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4674,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1903 102),(R Z5302 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2831,Z5817,Z2831,Z2831⟩⟩,⟨⟨(R u106 Z470 106),Z4095,(R Z7198 u108 108),(R u106 Z470 106)⟩,⟨Z1235,(R Z4790 u12 12),Z1235,Z1235⟩,⟨Z2081,Z5408,Z2081,Z2081⟩,⟨(R u57 Z3032 57),Z6056,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,(R Z4310 u127 127),(R (R Z7457 u31 31) u108 108),Z679⟩,⟨(R u126 Z1545 126),(R Z4889 u12 12),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5520 u93 93) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3390,Z6492,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R Z6809 u31 31),(R u65 Z66 65)⟩,⟨Z932,(R Z4510 u127 127),(R Z7786 u31 31),Z932⟩,⟨Z1805,Z5040,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z5680,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3990 u12 12),Z6965,(R u71 Z322 71)⟩,⟨Z1124,Z4702,Z1124,Z1124⟩,⟨(R (R u102 Z1976 102) u110 110),Z5324,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R Z2872 u127 127),(R Z5834 u127 127),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z519,(R Z4199 u93 93),(R Z7279 u108 108),Z519⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4811 u12 12),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z5431,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3195 126),Z6192,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4362,(R Z7513 u31 31),(R u7 Z716 7)⟩,⟨(R u92 Z1638 92),Z4932,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2432,(R Z5564 u93 93),Z2432,Z2432⟩,⟨Z3447,Z6604,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3758,(R (R Z6852 u31 31) u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z999 84),(R Z4619 u127 127),(R Z7827 u108 108),(R u84 Z999 84)⟩,⟨Z1827,Z5216,Z1827,Z1827⟩,⟨(R u52 (R Z2692 u20 20) 52),Z5696,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4023 u12 12),Z7016,(R u7 Z343 7)⟩,⟨(R u71 Z1167 71),(R Z4727 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2013 71),Z5355,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2924,Z5855,Z2924,Z2924⟩⟩,⟨⟨(R u92 Z584 92),Z4244,Z7326,(R u92 Z584 92)⟩,⟨(R u92 Z1372 92),(R Z4833 u12 12),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2237 u108 108),Z5475,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3315 u127 127),Z6300,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z797,(R Z4399 u93 93),(R Z7602 u31 31),Z797⟩,⟨(R u1 Z1677 1),Z4958,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2488,(R Z5582 u93 93),Z2488,Z2488⟩,⟨Z3522,Z6688,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z6745,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4452,Z7673,(R u65 Z849 65)⟩,⟨(R u102 Z1744 102),Z4984,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 Z2550 121),Z5627,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z269 u38 38),Z3835,Z6889,(R Z269 u38 38)⟩,⟨Z1056,Z4652,Z1056,Z1056⟩,⟨(R (R Z1869 u108 108) u116 116),Z5286,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z5801 u127 127),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4060,(R Z7139 u31 31),(R u65 Z418 65)⟩,⟨(R u84 Z1215 84),(R Z4772 u12 12),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2061,(R Z5396 u127 127),Z2061,Z2061⟩,⟨(R u121 Z2961 121),Z5988,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4291,Z7389,(R (R Z651 u79 79) u93 93)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z4875 u12 12) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R Z2321 u61 61),Z5503,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3357,Z6432,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,Z6785,(R u1 Z37 1)⟩,⟨Z897,Z4484,Z7724,Z897⟩,⟨Z1773,Z5024,Z1773,Z1773⟩,⟨(R u52 Z2619 52),Z5648,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z306 7),Z3883,Z6929,(R u7 Z306 7)⟩,⟨Z1103,Z4680,Z1103,Z1103⟩,⟨(R u102 Z1954 102),(R Z5306 u127 127),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2839,Z5821,Z2839,Z2839⟩⟩,⟨⟨Z477,Z4103,Z7232,Z477⟩,⟨(R u57 Z1250 57),(R Z4794 u12 12),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2099 57),Z5412,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3047 121),Z6080,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z689,Z4319,Z7468,Z689⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z4895 u12 12),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2403,(R Z5526 u93 93),Z2403,Z2403⟩,⟨Z3417,Z6512,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z6820 u31 31),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),Z4595,(R Z7795 u31 31),(R Z942 u20 20)⟩,⟨Z1815,Z5045,Z1815,Z1815⟩,⟨Z2665,Z5684,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3996 u12 12) u93 93),(R Z6978 u108 108),(R u71 Z329 71)⟩,⟨Z1128,(R Z4707 u127 127),Z1128,Z1128⟩,⟨(R u7 Z1986 7),(R Z5335 u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2876 u127 127),Z5838,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z540 u79 79),Z4221,Z7295,(R Z540 u79 79)⟩,⟨(R u92 Z1328 92),(R (R Z4819 u12 12) u93 93),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2189,Z5437,Z2189,Z2189⟩,⟨(R u126 Z3203 126),Z6216,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z761,(R Z4367 u127 127),Z7540,Z761⟩,⟨(R u92 Z1643 92),Z4940,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5570 u93 93),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3472,Z6628,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3780,Z6857,(R (R Z166 u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4628,(R Z7837 u108 108),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1831,(R Z5230 u93 93),Z1831,Z1831⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5701 u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4031 u12 12),(R Z7023 u108 108),(R u71 Z363 71)⟩,⟨(R u71 Z1174 71),(R Z4732 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2021 71),Z5359,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2928,(R Z5859 u127 127),Z2928,Z2928⟩⟩,⟨⟨Z599,Z4248,Z7342,Z599⟩,⟨Z1384,(R (R Z4837 u12 12) u127 127),Z1384,Z1384⟩,⟨Z2241,Z5481,Z2241,Z2241⟩,⟨Z3320,Z6324,Z3320,Z3320⟩⟩,⟨⟨Z803,(R Z4405 u93 93),Z7612,Z803⟩,⟨(R u65 Z1694 65),Z4964,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R Z5586 u93 93) u127 127),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3528,Z6714,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z6722 u31 31),(R u1 Z5 1)⟩,⟨(R Z808 u79 79),(R Z4416 u93 93),Z7622,(R Z808 u79 79)⟩,⟨(R u65 Z1703 65),(R Z4971 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,Z5596,Z2507,Z2507⟩⟩,⟨⟨Z194,Z3801,(R Z6865 u108 108),Z194⟩,⟨Z1023,Z4636,Z1023,Z1023⟩,⟨Z1836,Z5241,Z1836,Z1836⟩,⟨Z2755,(R Z5707 u127 127),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z368 71),(R Z4040 u12 12),Z7057,(R u71 Z368 71)⟩,⟨Z1196,(R Z4742 u12 12),Z1196,Z1196⟩,⟨Z2036,Z5383,Z2036,Z2036⟩,⟨(R u57 Z2945 57),Z5864,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z609,Z4255,(R (R Z7366 u31 31) u108 108),Z609⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z4844 u12 12),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5488,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3325,Z6352,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,Z6758,(R u65 Z26 65)⟩,⟨Z859,Z4459,(R Z7699 u31 31),Z859⟩,⟨(R u106 Z1752 106),Z4993,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2576 52),Z5636,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z287,Z3858,Z6911,Z287⟩,⟨(R Z1074 u93 93),Z4663,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z1893 u38 38),Z5293,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z5807,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4070,(R Z7159 u108 108),(R u65 Z428 65)⟩,⟨Z1222,(R Z4780 u12 12),Z1222,Z1222⟩,⟨(R u102 Z2070 102),Z5401,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u57 Z3019 57),(R Z6016 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z657,Z4298,Z7428,Z657⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z4881 u12 12),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2342 u110 110),(R Z5512 u93 93),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3378,(R Z6460 u31 31),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,Z6790,(R u1 Z42 1)⟩,⟨(R u84 Z905 84),Z4494,(R Z7777 u31 31),(R u84 Z905 84)⟩,⟨Z1787,Z5031,Z1787,Z1787⟩,⟨Z2632,Z5673,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z314 7),Z3907,Z6940,(R u7 Z314 7)⟩,⟨Z1110,Z4687,Z1110,Z1110⟩,⟨(R u102 Z1963 102),(R Z5311 u127 127),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2852,(R Z5827 u127 127),Z2852,Z2852⟩⟩,⟨⟨(R u106 Z485 106),Z4113,(R Z7262 u31 31),(R u106 Z485 106)⟩,⟨(R u121 Z1271 121),(R (R Z4799 u12 12) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5419 u93 93),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3071,(R Z6136 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R Z701 u110 110),Z4343,(R Z7475 u108 108),(R Z701 u110 110)⟩,⟨Z1606,(R (R Z4900 u12 12) u127 127),Z1606,Z1606⟩,⟨Z2413,(R Z5552 u93 93),Z2413,Z2413⟩,⟨Z3427,(R Z6572 u31 31),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3739,Z6832,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z948 84),Z4607,Z7802,(R u84 Z948 84)⟩,⟨Z1820,Z5052,Z1820,Z1820⟩,⟨(R u52 Z2672 52),Z5689,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4003 u12 12),(R Z7002 u31 31),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z4715,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),Z5343,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2888,(R Z5846 u127 127),Z2888,Z2888⟩⟩,⟨⟨Z573,Z4231,Z7302,Z573⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z4824 u12 12) u93 93),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2198,Z5446,Z2198,Z2198⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6248,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨Z778,(R Z4376 u93 93),Z7556,Z778⟩,⟨(R u92 Z1651 92),Z4947,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u46 Z2458 46),(R Z5575 u93 93),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3501,Z6652,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z6731,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),Z4435,(R (R Z7656 u31 31) u108 108),(R u1 Z817 1)⟩,⟨(R Z1735 u38 38),(R Z4975 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2535 121),Z5620,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R Z6870 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,Z4644,Z1038,Z1038⟩,⟨Z1848,Z5250,Z1848,Z1848⟩,⟨Z2766,Z5793,Z2766,Z2766⟩⟩,⟨⟨Z387,(R Z4044 u12 12),(R Z7073 u31 31),Z387⟩,⟨(R Z1205 u20 20),(R Z4746 u12 12),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2053 u38 38),(R Z5389 u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u121 Z2954 121),Z5869,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z621,Z4268,Z7371,Z621⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z4848 u12 12) u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 Z2297 46),Z5494,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3333,Z6380,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R Z6770 u31 31),(R u65 Z30 65)⟩,⟨Z882,Z4464,Z7712,Z882⟩,⟨(R u106 (R u102 Z1756 102) 106),Z4997,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2608 u116 116) u122 122),Z5640,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨(R u102 Z292 102),Z3864,Z6920,(R u102 Z292 102)⟩,⟨Z1079,Z4668,Z1079,Z1079⟩,⟨(R u102 Z1899 102),Z5299,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2826,Z5812,Z2826,Z2826⟩⟩,⟨⟨Z440,Z4087,Z7181,Z440⟩,⟨(R u84 Z1227 84),(R Z4784 u12 12),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2074,Z5405,Z2074,Z2074⟩,⟨(R u57 Z3029 57),Z6044,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u46 Z665 46),Z4306,(R Z7440 u108 108),(R u46 Z665 46)⟩,⟨(R u126 Z1541 126),(R Z4886 u12 12),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2347,(R Z5517 u93 93),Z2347,Z2347⟩,⟨Z3385,Z6476,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,Z6800,(R u65 Z62 65)⟩,⟨Z909,Z4504,(R Z7782 u31 31),Z909⟩,⟨Z1794,Z5036,Z1794,Z1794⟩,⟨Z2658,Z5677,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z318 71),(R Z3984 u12 12),Z6959,(R u71 Z318 71)⟩,⟨Z1119,Z4696,Z1119,Z1119⟩,⟨(R (R u102 Z1972 102) u110 110),Z5321,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨Z2858,(R Z5831 u127 127),Z2858,Z2858⟩⟩,⟨⟨(R Z514 u12 12),(R Z4119 u127 127),(R Z7274 u108 108),(R Z514 u12 12)⟩,⟨Z1288,(R Z4807 u12 12),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z5427 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6176,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z707 7),Z4352,Z7495,(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z4925,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,(R Z5560 u93 93),Z2423,Z2423⟩,⟨Z3443,(R (R Z6588 u31 31) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R Z6849 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z4615,Z7820,Z969⟩,⟨(R u52 Z1824 52),Z5200,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u52 Z2680 52),Z5693,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4019 u12 12),(R Z7008 u31 31),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),Z4723,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2007 71),Z5348,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2913,(R Z5852 u127 127),Z2913,Z2913⟩⟩,⟨⟨(R u92 Z578 92),Z4239,Z7313,(R u92 Z578 92)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z4830 u12 12),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2226,Z5452,Z2226,Z2226⟩,⟨(R u126 Z3304 126),Z6272,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4392 u93 93),(R Z7598 u31 31),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),(R Z4951 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u46 Z2467 46),(R Z5579 u93 93),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3517,Z6672,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3570,Z6742,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4443,Z7667,(R u65 Z843 65)⟩,⟨(R u106 Z1740 106),Z4979,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u121 Z2544 121),(R Z5624 u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3825,(R Z6878 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1047,Z4649,Z1047,Z1047⟩,⟨(R Z1866 u108 108),Z5278,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2771,Z5797,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z398 1),Z4055,Z7112,(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z4768 u12 12),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2057 102),Z5393,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z2958 121),Z5968,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z647 u79 79),Z4284,Z7383,(R Z647 u79 79)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z4871 u12 12),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2308,(R Z5498 u127 127),Z2308,Z2308⟩,⟨Z3352,(R Z6416 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3619,(R Z6775 u108 108),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z4477,Z7720,(R u84 Z892 84)⟩,⟨Z1767,Z5021,Z1767,Z1767⟩,⟨Z2613,Z5644,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z303 7),Z3880,Z6926,(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4675,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1905 102),Z5303,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2833,Z5818,Z2833,Z2833⟩⟩,⟨⟨Z472,Z4096,Z7209,Z472⟩,⟨(R u57 Z1239 57),(R Z4791 u12 12),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2083,Z5409,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6060,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,(R Z4311 u127 127),(R Z7458 u31 31),Z680⟩,⟨(R u126 Z1546 126),(R Z4891 u12 12),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5523 u93 93),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3412,(R Z6500 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,Z6811,(R u65 Z67 65)⟩,⟨Z935,Z4590,(R (R Z7787 u31 31) u108 108),Z935⟩,⟨Z1808,(R Z5041 u127 127),Z1808,Z1808⟩,⟨(R Z2662 u116 116),Z5681,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z3991 u12 12),(R Z6973 u31 31),(R u71 Z325 71)⟩,⟨Z1125,Z4703,Z1125,Z1125⟩,⟨Z1977,(R Z5328 u93 93),Z1977,Z1977⟩,⟨(R Z2873 u127 127),Z5835,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z523,Z4204,Z7282,Z523⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z4814 u12 12) u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5434,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u126 Z3197 126),(R Z6200 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4363,Z7516,(R u7 Z720 7)⟩,⟨(R u92 Z1639 92),Z4935,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2438,(R (R Z5565 u93 93) u127 127),Z2438,Z2438⟩,⟨Z3469,Z6612,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3763,(R Z6853 u31 31),(R Z163 u12 12)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4621,(R Z7829 u108 108),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u52 Z1828 52),Z5218,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2719,(R Z5697 u127 127),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z344 7),(R Z4027 u12 12),(R Z7018 u108 108),(R u7 Z344 7)⟩,⟨(R u71 Z1169 71),(R Z4728 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2016 71),Z5356,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2925 u116 116),(R Z5856 u127 127),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u92 Z586 92),Z4245,(R Z7334 u31 31),(R u92 Z586 92)⟩,⟨(R u92 Z1373 92),(R Z4834 u12 12),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R Z2238 u108 108),Z5476,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3317,Z6304,Z3317,Z3317⟩⟩,⟨⟨Z798,(R Z4400 u93 93),(R Z7604 u31 31),Z798⟩,⟨(R u1 Z1678 1),Z4959,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2489,(R (R Z5583 u93 93) u127 127),Z2489,Z2489⟩,⟨Z3524,(R Z6692 u108 108),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,Z6748,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),Z4454,(R Z7674 u108 108),(R u65 Z851 65)⟩,⟨(R u106 Z1746 106),Z4985,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u121 Z2551 121),Z5629,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R Z270 u38 38),Z3837,(R Z6892 u31 31),(R Z270 u38 38)⟩,⟨Z1062,Z4654,Z1062,Z1062⟩,⟨(R (R Z1870 u108 108) u116 116),Z5287,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u126 Z2807 126),Z5802,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4062,Z7146,(R u65 Z421 65)⟩,⟨Z1217,(R Z4775 u12 12),Z1217,Z1217⟩,⟨Z2064,Z5397,Z2064,Z2064⟩,⟨(R u121 Z2962 121),(R Z5996 u31 31),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z652,Z4292,Z7396,Z652⟩,⟨(R u92 Z1443 92),(R Z4876 u12 12),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2332,Z5504,Z2332,Z2332⟩,⟨Z3359,(R Z6436 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,Z6786,(R u1 Z38 1)⟩,⟨(R u84 Z901 84),Z4486,(R Z7769 u31 31),(R u84 Z901 84)⟩,⟨Z1776,Z5026,Z1776,Z1776⟩,⟨(R u52 Z2620 52),Z5650,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z308 7),Z3884,Z6931,(R u7 Z308 7)⟩,⟨Z1104,Z4681,Z1104,Z1104⟩,⟨(R u102 Z1956 102),Z5307,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2840,(R Z5822 u127 127),Z2840,Z2840⟩⟩,⟨⟨(R u106 Z479 106),Z4104,Z7242,(R u106 Z479 106)⟩,⟨(R u57 Z1251 57),(R Z4795 u12 12),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2100 57),Z5413,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3048 121),Z6084,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z690,Z4322,Z7469,Z690⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z4896 u12 12),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2404,(R Z5529 u93 93),Z2404,Z2404⟩,⟨Z3420,Z6516,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,Z6822,(R u65 Z71 65)⟩,⟨Z943,Z4599,Z7797,Z943⟩,⟨Z1816,(R Z5046 u127 127),Z1816,Z1816⟩,⟨(R u52 Z2667 52),Z5685,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z3998 u12 12),Z6981,(R u71 Z332 71)⟩,⟨Z1129,(R Z4708 u127 127),Z1129,Z1129⟩,⟨(R u7 Z1987 7),(R Z5337 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2877 u127 127),Z5840,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R Z541 u79 79),Z4223,Z7296,(R Z541 u79 79)⟩,⟨(R Z1339 u122 122),(R (R Z4820 u12 12) u93 93),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2193,Z5439,Z2193,Z2193⟩,⟨(R u126 Z3208 126),Z6224,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z762,(R Z4371 u93 93),Z7546,Z762⟩,⟨(R u92 Z1644 92),Z4943,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z5571 u93 93) u127 127),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3489,Z6632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3783,Z6858,(R u84 Z183 84)⟩,⟨(R u84 Z1008 84),Z4630,(R Z7839 u108 108),(R u84 Z1008 84)⟩,⟨(R u52 Z1832 52),(R Z5231 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2743 u54 54) u61 61),Z5702,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4034 u12 12),(R Z7033 u108 108),(R u71 Z364 71)⟩,⟨(R u71 Z1175 71),(R Z4735 u12 12),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2022 71),Z5360,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2929 u116 116),Z5860,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z602,(R Z4249 u127 127),(R Z7344 u31 31),Z602⟩,⟨Z1393,(R Z4840 u12 12),Z1393,Z1393⟩,⟨Z2247,Z5482,Z2247,Z2247⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨Z804,(R Z4407 u93 93),(R Z7614 u108 108),Z804⟩,⟨(R u65 Z1695 65),(R Z4965 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2502 u108 108) u110 110),Z5589,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3530,Z6715,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,Z6724,(R u1 Z6 1)⟩,⟨(R Z809 u79 79),(R (R Z4419 u93 93) u127 127),(R Z7634 u31 31),(R Z809 u79 79)⟩,⟨(R u65 Z1704 65),(R Z4972 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2509 57),(R Z5597 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3803,Z6866,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1025,Z4639,Z1025,Z1025⟩,⟨(R u52 Z1837 52),Z5243,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2758,Z5789,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z369 71),(R Z4041 u12 12),(R Z7059 u31 31),(R u71 Z369 71)⟩,⟨Z1197,(R Z4743 u12 12),Z1197,Z1197⟩,⟨Z2038,Z5384,Z2038,Z2038⟩,⟨(R u57 Z2946 57),Z5866,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z615,(R Z4259 u93 93),(R Z7367 u31 31),Z615⟩,⟨(R u92 Z1426 92),(R Z4845 u12 12),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R (R Z2265 u12 12) u42 42),Z5491,(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3326,Z6356,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R Z6760 u108 108),(R u65 Z27 65)⟩,⟨Z864,Z4460,(R (R Z7701 u31 31) u108 108),Z864⟩,⟨(R u106 Z1753 106),Z4994,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5637 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u102 Z288 102),Z3859,(R Z6913 u108 108),(R u102 Z288 102)⟩,⟨(R Z1075 u93 93),Z4664,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z1894 u38 38),Z5295,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 Z2816 126),Z5808,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4071,Z7160,(R u65 Z430 65)⟩,⟨Z1223,(R Z4781 u12 12),Z1223,Z1223⟩,⟨(R u102 Z2071 102),(R Z5402 u127 127),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3020 57),Z6020,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u46 Z659 46),Z4300,Z7433,(R u46 Z659 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z4882 u12 12) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2344 u110 110),(R Z5513 u93 93),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,Z6464,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,Z6794,(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z4495,(R (R Z7778 u31 31) u108 108),(R u84 Z906 84)⟩,⟨Z1788,Z5033,Z1788,Z1788⟩,⟨Z2651,Z5674,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),(R Z3974 u12 12),(R Z6942 u108 108),(R u7 Z315 7)⟩,⟨Z1114,Z4688,Z1114,Z1114⟩,⟨(R u102 Z1966 102),(R Z5312 u127 127),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2854,Z5828,Z2854,Z2854⟩⟩,⟨⟨(R u106 Z486 106),Z4114,Z7265,(R u106 Z486 106)⟩,⟨(R u121 Z1276 121),(R Z4801 u12 12),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2121 121),(R Z5423 u93 93),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u52 Z3079 52),Z6148,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R Z702 u110 110),Z4346,Z7476,(R Z702 u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z4901 u12 12),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2415,(R Z5554 u93 93),Z2415,Z2415⟩,⟨Z3428,(R Z6576 u31 31),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3742,Z6833,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z950 84),Z4610,(R Z7808 u108 108),(R u84 Z950 84)⟩,⟨(R u52 Z1821 52),Z5054,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2674 52),Z5690,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4004 u12 12),(R Z7003 u31 31),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),Z4716,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1996 7),Z5344,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u52 Z2897 52),Z5847,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z574,Z4232,(R Z7303 u108 108),Z574⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R Z4825 u12 12) u93 93) u127 127),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2202,Z5447,Z2202,Z2202⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6252,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),(R Z4386 u93 93),Z7572,(R Z779 u12 12)⟩,⟨Z1652,Z4948,Z1652,Z1652⟩,⟨Z2459,(R (R Z5576 u93 93) u127 127),Z2459,Z2459⟩,⟨Z3503,Z6656,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3564,Z6733,(R u1 Z15 1)⟩,⟨(R u1 Z823 1),Z4436,(R Z7657 u31 31),(R u1 Z823 1)⟩,⟨(R Z1736 u42 42),(R Z4976 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 Z2538 121),Z5621,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3821,Z6871,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,(R Z4646 u127 127),Z1041,Z1041⟩,⟨Z1851,Z5251,Z1851,Z1851⟩,⟨Z2767,Z5794,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4046 u12 12) u127 127),Z7076,(R u1 Z389 1)⟩,⟨Z1206,(R Z4748 u12 12),Z1206,Z1206⟩,⟨(R Z2054 u38 38),Z5390,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u121 Z2955 121),(R Z5871 u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z623,Z4278,Z7377,Z623⟩,⟨(R u92 Z1430 92),(R Z4868 u12 12),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u46 Z2299 46),Z5495,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3339,Z6400,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,Z6772,(R u65 Z31 65)⟩,⟨Z884,(R Z4466 u127 127),(R Z7714 u108 108),Z884⟩,⟨(R u102 Z1757 102),Z4999,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2610 u116 116) u122 122),Z5641,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u102 Z293 102),Z3866,Z6921,(R u102 Z293 102)⟩,⟨Z1082,(R Z4670 u127 127),Z1082,Z1082⟩,⟨(R u102 Z1900 102),Z5300,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2827,Z5814,Z2827,Z2827⟩⟩,⟨⟨(R Z461 u12 12),Z4091,Z7182,(R Z461 u12 12)⟩,⟨Z1228,(R (R Z4785 u12 12) u93 93),Z1228,Z1228⟩,⟨Z2075,Z5406,Z2075,Z2075⟩,⟨(R u57 Z3030 57),Z6048,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u46 Z667 46),Z4307,(R Z7455 u31 31),(R u46 Z667 46)⟩,⟨(R u126 Z1542 126),(R Z4887 u12 12),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5518 u93 93),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3386,(R Z6480 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,(R Z6802 u108 108),(R u65 Z63 65)⟩,⟨Z915,Z4506,(R (R Z7783 u31 31) u108 108),Z915⟩,⟨Z1797,Z5037,Z1797,Z1797⟩,⟨Z2659,Z5678,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z319 71),(R Z3986 u12 12),(R Z6962 u31 31),(R u71 Z319 71)⟩,⟨Z1121,Z4698,Z1121,Z1121⟩,⟨(R (R u102 Z1974 102) u110 110),Z5322,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2863,Z5832,Z2863,Z2863⟩⟩,⟨⟨(R Z515 u12 12),Z4191,Z7275,(R Z515 u12 12)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4808 u12 12),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5428 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6184,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4355,(R Z7503 u31 31),(R u7 Z710 7)⟩,⟨(R u92 Z1633 92),Z4929,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2428,(R Z5561 u93 93),Z2428,Z2428⟩,⟨Z3445,(R Z6592 u31 31),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R Z6850 u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z4616,(R Z7823 u108 108),(R u84 Z997 84)⟩,⟨Z1825,Z5202,Z1825,Z1825⟩,⟨(R u52 Z2683 52),Z5694,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4020 u12 12),Z7009,(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),Z4724,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2010 71),Z5350,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2914,Z5853,Z2914,Z2914⟩⟩,⟨⟨(R u92 Z580 92),Z4240,Z7314,(R u92 Z580 92)⟩,⟨(R u92 Z1368 92),(R Z4831 u12 12),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2233,(R Z5453 u127 127),Z2233,Z2233⟩,⟨(R u126 Z3305 126),Z6276,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z795,(R Z4393 u93 93),(R Z7599 u31 31),Z795⟩,⟨(R u1 Z1666 1),(R Z4952 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2472,(R (R Z5580 u93 93) u127 127),Z2472,Z2472⟩,⟨Z3519,(R Z6676 u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,Z6743,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),Z4447,(R Z7669 u108 108),(R u65 Z845 65)⟩,⟨Z1741,Z4982,Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z5625,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z247,Z3830,(R Z6880 u108 108),Z247⟩,⟨Z1049,Z4650,Z1049,Z1049⟩,⟨(R Z1867 u116 116),Z5280,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 Z2800 126),Z5798,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z402 1),Z4058,Z7122,(R u1 Z402 1)⟩,⟨Z1210,(R (R Z4770 u12 12) u93 93),Z1210,Z1210⟩,⟨(R u102 Z2058 102),Z5394,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z2959 121),Z5972,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4288,(R Z7384 u108 108),(R (R Z649 u79 79) u93 93)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z4873 u12 12),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2310,Z5500,Z2310,Z2310⟩,⟨Z3353,Z6424,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3620,Z6776,Z35⟩,⟨(R u84 Z894 84),Z4478,Z7722,(R u84 Z894 84)⟩,⟨Z1770,Z5022,Z1770,Z1770⟩,⟨(R u52 Z2616 52),Z5645,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,Z6927,(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4676,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1923,Z5304,Z1923,Z1923⟩,⟨Z2834,Z5819,Z2834,Z2834⟩⟩,⟨⟨(R u106 Z473 106),Z4099,Z7220,(R u106 Z473 106)⟩,⟨(R u57 Z1242 57),(R Z4792 u12 12),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2095 57),Z5410,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3034 57),(R Z6068 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z683,(R Z4314 u93 93),Z7461,Z683⟩,⟨(R Z1547 u93 93),(R Z4892 u12 12),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2401,(R Z5524 u93 93),Z2401,Z2401⟩,⟨Z3413,Z6504,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,Z6812,(R u65 Z68 65)⟩,⟨(R Z938 u20 20),Z4591,(R Z7788 u31 31),(R Z938 u20 20)⟩,⟨Z1813,Z5042,Z1813,Z1813⟩,⟨(R Z2663 u116 116),Z5682,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z3992 u12 12),Z6975,(R u71 Z326 71)⟩,⟨Z1126,Z4704,Z1126,Z1126⟩,⟨(R u7 Z1981 7),(R Z5333 u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,(R Z5836 u127 127),Z2874,Z2874⟩⟩,⟨⟨Z529,Z4206,(R Z7283 u108 108),Z529⟩,⟨(R u92 Z1317 92),(R (R Z4817 u12 12) u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5435,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u126 Z3199 126),Z6208,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z723 7),Z4364,(R Z7533 u31 31),(R u7 Z723 7)⟩,⟨Z1640,Z4937,Z1640,Z1640⟩,⟨(R Z2449 u79 79),(R Z5566 u93 93),(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3470,(R Z6616 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3776,(R Z6855 u31 31),(R Z164 u20 20)⟩,⟨(R u84 Z1002 84),Z4624,(R Z7833 u108 108),(R u84 Z1002 84)⟩,⟨Z1829,(R Z5223 u93 93),Z1829,Z1829⟩,⟨Z2735,Z5699,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z361 71),(R Z4028 u12 12),Z7021,(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z4730 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),Z5357,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2926 u116 116),Z5857,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u92 Z589 92),Z4246,Z7336,(R u92 Z589 92)⟩,⟨(R u92 Z1374 92),(R Z4835 u12 12),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R Z2239 u108 108),Z5478,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3318,Z6308,Z3318,Z3318⟩⟩,⟨⟨Z800,(R Z4403 u93 93),Z7605,Z800⟩,⟨(R u65 Z1689 65),Z4960,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2490,(R Z5584 u93 93),Z2490,Z2490⟩,⟨Z3525,(R Z6700 u108 108),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,Z6750,(R u65 Z23 65)⟩,⟨(R u65 Z853 65),Z4455,Z7675,(R u65 Z853 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z4986,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2556,Z5630,Z2556,Z2556⟩⟩,⟨⟨(R Z271 u38 38),Z3840,Z6895,(R Z271 u38 38)⟩,⟨(R Z1070 u93 93),Z4655,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1871,Z5288,Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z5804,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4066 u93 93),Z7152,(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),(R Z4776 u12 12),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u102 Z2067 102),Z5398,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z2963 121),Z6004,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z653,Z4294,Z7405,Z653⟩,⟨Z1464,(R Z4877 u12 12),Z1464,Z1464⟩,⟨Z2334,Z5506,Z2334,Z2334⟩,⟨Z3372,Z6440,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,Z6787,(R u1 Z39 1)⟩,⟨(R u84 Z902 84),Z4488,(R Z7770 u31 31),(R u84 Z902 84)⟩,⟨Z1777,Z5027,Z1777,Z1777⟩,⟨(R u52 Z2621 52),(R Z5651 u127 127),(R u52 Z2621 52),(R u52 Z2621 52)⟩⟩,⟨⟨(R u7 Z309 7),Z3885,Z6934,(R u7 Z309 7)⟩,⟨Z1105,Z4683,Z1105,Z1105⟩,⟨(R u102 Z1957 102),Z5308,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2842,Z5823,Z2842,Z2842⟩⟩,⟨⟨(R u106 Z481 106),Z4107,(R Z7258 u31 31),(R u106 Z481 106)⟩,⟨(R u57 Z1254 57),(R Z4796 u12 12),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5415,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3058 121),Z6092,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z692,Z4335,(R Z7470 u108 108),Z692⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z4897 u12 12) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2407,(R Z5530 u93 93),Z2407,Z2407⟩,⟨Z3422,(R Z6520 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3725,Z6823,Z88⟩,⟨(R u84 Z944 84),Z4601,Z7798,(R u84 Z944 84)⟩,⟨Z1817,Z5048,Z1817,Z1817⟩,⟨(R u52 Z2668 52),(R Z5686 u127 127),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z3999 u12 12),(R Z6983 u31 31),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1132 7),Z4709,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1990 7),(R Z5338 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z5841,Z2878,Z2878⟩⟩,⟨⟨Z543,Z4224,(R Z7298 u31 31),Z543⟩,⟨Z1341,(R (R Z4821 u12 12) u93 93),Z1341,Z1341⟩,⟨Z2194,Z5441,Z2194,Z2194⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6232,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z768,(R Z4372 u93 93),(R Z7548 u108 108),Z768⟩,⟨Z1646,Z4944,Z1646,Z1646⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5572 u93 93),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3491,Z6636,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3795,(R Z6859 u108 108),(R u84 Z186 84)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4631,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1833,(R Z5233 u93 93),Z1833,Z1833⟩,⟨(R (R Z2744 u54 54) u61 61),Z5703,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4036 u12 12),Z7047,(R u71 Z365 71)⟩,⟨Z1182,(R (R Z4737 u12 12) u93 93),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5361,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2930 u116 116),(R Z5861 u127 127),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z603,(R Z4251 u127 127),Z7347,Z603⟩,⟨(R u92 Z1421 92),(R Z4841 u12 12),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨Z2248,Z5485,Z2248,Z2248⟩,⟨Z3322,Z6332,Z3322,Z3322⟩⟩,⟨⟨(R Z805 u79 79),(R Z4411 u93 93),Z7618,(R Z805 u79 79)⟩,⟨(R u65 Z1698 65),(R Z4966 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5590,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3531,Z6716,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3548,Z6725,(R u1 Z7 1)⟩,⟨Z811,Z4422,Z7637,Z811⟩,⟨Z1706,(R Z4973 u93 93),Z1706,Z1706⟩,⟨(R u57 Z2512 57),Z5618,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3805,Z6868,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1032,Z4640,Z1032,Z1032⟩,⟨(R u52 Z1838 52),Z5245,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2761,Z5790,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z370 71),(R Z4042 u12 12),Z7062,(R u71 Z370 71)⟩,⟨Z1202,(R Z4744 u12 12),Z1202,Z1202⟩,⟨(R Z2051 u38 38),Z5385,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u57 Z2947 57),(R Z5867 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z618,Z4263,(R Z7369 u31 31),Z618⟩,⟨(R u92 Z1427 92),(R Z4846 u12 12),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2295,Z5492,Z2295,Z2295⟩,⟨Z3328,Z6360,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,Z6761,(R u65 Z28 65)⟩,⟨Z869,Z4462,(R Z7702 u31 31),Z869⟩,⟨Z1754,Z4995,Z1754,Z1754⟩,⟨Z2596,Z5638,Z2596,Z2596⟩⟩,⟨⟨(R u102 Z289 102),Z3860,Z6918,(R u102 Z289 102)⟩,⟨Z1076,Z4666,Z1076,Z1076⟩,⟨(R Z1895 u38 38),Z5296,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5809,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4076,Z7162,(R u65 Z431 65)⟩,⟨Z1224,(R Z4782 u12 12),Z1224,Z1224⟩,⟨(R u102 Z2072 102),Z5403,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u57 Z3021 57),Z6028,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u46 Z661 46),Z4303,Z7438,(R u46 Z661 46)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z4883 u12 12),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R Z2345 u110 110),(R Z5514 u93 93),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3382,Z6468,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R Z6797 u31 31),(R u1 Z44 1)⟩,⟨Z907,Z4496,(R Z7779 u31 31),Z907⟩,⟨Z1790,Z5034,Z1790,Z1790⟩,⟨Z2655,Z5675,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),(R Z3976 u12 12),(R Z6950 u31 31),(R u7 Z316 7)⟩,⟨Z1116,(R Z4690 u127 127),Z1116,Z1116⟩,⟨(R u102 Z1969 102),Z5319,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2855,Z5829,Z2855,Z2855⟩⟩,⟨⟨Z487,Z4115,Z7266,Z487⟩,⟨(R u121 Z1277 121),(R Z4805 u12 12),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2123 121),(R Z5424 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6168,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z703 u110 110),Z4347,Z7478,(R Z703 u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R Z4902 u12 12) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2418,(R Z5557 u93 93),Z2418,Z2418⟩,⟨Z3430,(R Z6580 u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3747,(R Z6835 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z952 84),Z4611,Z7818,(R u84 Z952 84)⟩,⟨Z1822,(R Z5055 u127 127),Z1822,Z1822⟩,⟨(R u52 Z2677 52),Z5691,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4014 u12 12),(R (R Z7005 u31 31) u108 108),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z4719 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5345,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2907,Z5848,Z2907,Z2907⟩⟩,⟨⟨(R u92 Z575 92),Z4235,Z7308,(R u92 Z575 92)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z4826 u12 12),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2207,Z5448,Z2207,Z2207⟩,⟨(R u126 Z3301 126),(R Z6260 u31 31),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z780 u12 12),(R Z4387 u93 93),Z7577,(R Z780 u12 12)⟩,⟨Z1656,Z4949,Z1656,Z1656⟩,⟨Z2461,(R Z5577 u93 93),Z2461,Z2461⟩,⟨Z3505,(R Z6660 u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3566,(R Z6739 u31 31),(R u1 Z16 1)⟩,⟨(R u1 Z830 1),Z4438,(R Z7659 u31 31),(R u1 Z830 1)⟩,⟨(R (R Z1738 u38 38) u42 42),(R Z4977 u93 93),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨(R u121 Z2541 121),Z5622,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3823,Z6873,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,(R Z4647 u127 127),Z1044,Z1044⟩,⟨Z1857,Z5256,Z1857,Z1857⟩,⟨Z2769,(R Z5795 u127 127),Z2769,Z2769⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4047 u12 12) u127 127),Z7089,(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R Z4749 u12 12),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2055,Z5391,Z2055,Z2055⟩,⟨(R u121 Z2956 121),(R Z5872 u127 127),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z632,Z4279,Z7378,Z632⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z4869 u12 12),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2300 46),Z5496,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3341,Z6404,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,Z6773,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4467 u127 127),Z7718,(R Z887 u20 20)⟩,⟨(R u106 Z1758 106),Z5000,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R Z2611 u122 122),(R Z5642 u127 127),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z294,Z3868,(R Z6923 u31 31),Z294⟩,⟨Z1088,(R Z4671 u127 127),Z1088,Z1088⟩,⟨(R u102 Z1902 102),Z5301,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2830,(R Z5816 u127 127),Z2830,Z2830⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4092,Z7196,(R (R Z462 u12 12) u42 42)⟩,⟨Z1232,(R Z4787 u12 12),Z1232,Z1232⟩,⟨Z2076,(R Z5407 u127 127),Z2076,Z2076⟩,⟨(R u57 Z3031 57),Z6052,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u46 Z670 46),Z4308,(R Z7456 u31 31),(R u46 Z670 46)⟩,⟨(R u126 Z1544 126),(R (R Z4888 u12 12) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5519 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3388,Z6484,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,Z6806,(R u65 Z65 65)⟩,⟨Z917,Z4508,(R Z7784 u31 31),Z917⟩,⟨Z1799,Z5039,Z1799,Z1799⟩,⟨(R Z2660 u116 116),(R Z5679 u127 127),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3988 u12 12),Z6964,(R u71 Z321 71)⟩,⟨Z1123,Z4700,Z1123,Z1123⟩,⟨(R (R u102 Z1975 102) u110 110),Z5323,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2864,Z5833,Z2864,Z2864⟩⟩,⟨⟨(R Z517 u12 12),Z4195,Z7278,(R Z517 u12 12)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4810 u12 12),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5429 u93 93),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6188,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4359,Z7506,(R u7 Z714 7)⟩,⟨(R u92 Z1637 92),Z4931,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2429,(R Z5563 u93 93),Z2429,Z2429⟩,⟨Z3446,(R Z6600 u31 31),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z141,Z3757,(R Z6851 u31 31),Z141⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4618 u127 127),Z7824,(R u92 (R u84 Z998 84) 92)⟩,⟨(R u52 Z1826 52),Z5206,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5695,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4022 u12 12),Z7010,(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),(R Z4726 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2012 71),Z5354,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2920,Z5854,Z2920,Z2920⟩⟩,⟨⟨Z583,Z4243,Z7325,Z583⟩,⟨(R u92 Z1370 92),(R Z4832 u12 12),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R Z2236 u108 108),Z5474,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3306 126),Z6292,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z796,(R Z4395 u93 93),(R (R Z7601 u31 31) u108 108),Z796⟩,⟨(R u1 Z1672 1),Z4954,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2479 u64 64),(R Z5581 u93 93),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3521,Z6680,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R Z6744 u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z847 65),Z4450,Z7672,(R u65 Z847 65)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z4983,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨(R u121 Z2548 121),Z5626,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z268,Z3833,Z6885,Z268⟩,⟨Z1053,Z4651,Z1053,Z1053⟩,⟨(R (R Z1868 u108 108) u116 116),Z5283,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u126 Z2803 126),Z5800,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4059,(R Z7138 u31 31),(R u65 Z415 65)⟩,⟨Z1212,(R Z4771 u12 12),Z1212,Z1212⟩,⟨(R u102 Z2059 102),Z5395,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z2960 121),Z5984,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z650 u93 93),Z4290,(R Z7388 u108 108),(R Z650 u93 93)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z4874 u12 12),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2313,Z5501,Z2313,Z2313⟩,⟨Z3355,Z6428,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3633,Z6779,(R u1 Z36 1)⟩,⟨Z895,Z4479,(R Z7723 u108 108),Z895⟩,⟨Z1771,Z5023,Z1771,Z1771⟩,⟨(R u52 Z2617 52),Z5647,(R u52 Z2617 52),(R u52 Z2617 52)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R Z6928 u108 108),(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4679,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1951 102),Z5305,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2836,Z5820,Z2836,Z2836⟩⟩,⟨⟨(R u106 Z476 106),Z4100,Z7221,(R u106 Z476 106)⟩,⟨(R u57 Z1248 57),(R Z4793 u12 12),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2097 57),(R Z5411 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3046 121),Z6076,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z686,(R Z4315 u93 93),Z7462,Z686⟩,⟨Z1584,(R (R Z4893 u12 12) u127 127),Z1584,Z1584⟩,⟨Z2402,(R Z5525 u93 93),Z2402,Z2402⟩,⟨Z3415,Z6508,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R Z6814 u108 108),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z4594,(R (R Z7791 u31 31) u108 108),(R Z940 u20 20)⟩,⟨Z1814,Z5044,Z1814,Z1814⟩,⟨(R Z2664 u116 116),Z5683,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3995 u12 12) u93 93),Z6976,(R u71 Z328 71)⟩,⟨Z1127,(R Z4706 u127 127),Z1127,Z1127⟩,⟨(R u7 Z1984 7),(R Z5334 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2875 u127 127),(R Z5837 u127 127),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z535,Z4219,Z7293,Z535⟩,⟨(R u92 Z1326 92),(R (R Z4818 u12 12) u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z5436,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨(R u126 Z3201 126),Z6212,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z758,(R Z4366 u127 127),(R (R Z7535 u31 31) u108 108),Z758⟩,⟨Z1641,Z4939,Z1641,Z1641⟩,⟨(R (R Z2450 u79 79) u127 127),(R Z5567 u93 93),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3471,Z6620,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3778,Z6856,(R (R Z165 u12 12) u20 20)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z4627,Z7834,(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u52 Z1830 52),(R Z5227 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5700,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4030 u12 12),Z7022,(R u71 Z362 71)⟩,⟨(R u71 Z1172 71),(R Z4731 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),Z5358,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2927 u116 116),Z5858,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z594 u108 108),Z4247,Z7337,(R Z594 u108 108)⟩,⟨(R u92 Z1375 92),(R Z4836 u12 12),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2240 u108 108),(R Z5480 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3319,(R Z6316 u31 31),Z3319,Z3319⟩⟩,⟨⟨Z802,(R Z4404 u93 93),Z7606,Z802⟩,⟨(R u65 Z1692 65),Z4963,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2500,(R (R Z5585 u93 93) u127 127),Z2500,Z2500⟩,⟨Z3527,Z6708,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R Z6755 u31 31),(R u65 Z24 65)⟩,⟨(R u65 Z854 65),Z4456,Z7677,(R u65 Z854 65)⟩,⟨(R u102 Z1750 102),Z4989,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2560,Z5632,Z2560,Z2560⟩⟩,⟨⟨(R Z272 u38 38),Z3841,(R Z6908 u31 31),(R Z272 u38 38)⟩,⟨Z1072,Z4659,Z1072,Z1072⟩,⟨Z1883,Z5290,Z1883,Z1883⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5805,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4067 u93 93),(R Z7154 u108 108),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z4778 u12 12),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u102 Z2068 102),Z5399,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6008,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z654,Z4295,Z7417,Z654⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z4879 u12 12),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2336,(R Z5507 u127 127),Z2336,Z2336⟩,⟨Z3373,Z6448,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,Z6788,(R u1 Z40 1)⟩,⟨(R u84 Z903 84),Z4490,(R (R Z7772 u31 31) u108 108),(R u84 Z903 84)⟩,⟨Z1779,Z5029,Z1779,Z1779⟩,⟨(R u52 Z2623 52),(R Z5652 u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3886,(R Z6937 u31 31),(R u7 Z310 7)⟩,⟨Z1107,Z4684,Z1107,Z1107⟩,⟨(R u102 Z1960 102),(R Z5309 u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2843,Z5825,Z2843,Z2843⟩⟩,⟨⟨(R u106 Z482 106),Z4111,(R Z7259 u31 31),(R u106 Z482 106)⟩,⟨(R u121 Z1265 121),(R Z4797 u12 12),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5416 u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3059 121),Z6100,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z695,Z4339,Z7471,Z695⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z4898 u12 12),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨Z2409,(R (R Z5531 u93 93) u127 127),Z2409,Z2409⟩,⟨Z3424,Z6524,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,Z6828,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z945 84),Z4602,(R Z7799 u108 108),(R u84 Z945 84)⟩,⟨Z1818,Z5049,Z1818,Z1818⟩,⟨(R u52 Z2669 52),Z5687,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z334,(R Z4001 u12 12),Z6985,Z334⟩,⟨(R u7 Z1135 7),Z4711,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1992 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u52 Z2884 52),(R Z5842 u127 127),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R Z544 u79 79),Z4227,Z7300,(R Z544 u79 79)⟩,⟨Z1355,(R (R Z4822 u12 12) u93 93),Z1355,Z1355⟩,⟨Z2195,(R Z5442 u127 127),Z2195,Z2195⟩,⟨(R (R Z3232 u61 61) u64 64),Z6236,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z772,(R Z4374 u93 93),Z7552,Z772⟩,⟨(R u92 Z1649 92),Z4945,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2454,(R Z5573 u93 93),Z2454,Z2454⟩,⟨Z3498,(R Z6640 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3799,Z6863,(R u84 Z187 84)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4632,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u52 Z1834 52),(R (R Z5234 u93 93) u127 127),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2745 u61 61),Z5705,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4038 u12 12),Z7054,(R u71 Z366 71)⟩,⟨Z1184,(R Z4738 u12 12),Z1184,Z1184⟩,⟨Z2030,(R Z5362 u127 127),Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z5862 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z605,(R Z4252 u127 127),Z7350,Z605⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z4842 u12 12),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2250,Z5486,Z2250,Z2250⟩,⟨Z3323,Z6340,Z3323,Z3323⟩⟩,⟨⟨(R Z806 u79 79),(R Z4412 u93 93),(R Z7619 u108 108),(R Z806 u79 79)⟩,⟨(R u65 Z1700 65),(R Z4967 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2504 u110 110),Z5591,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3534,Z6717,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39148 ok39148)
