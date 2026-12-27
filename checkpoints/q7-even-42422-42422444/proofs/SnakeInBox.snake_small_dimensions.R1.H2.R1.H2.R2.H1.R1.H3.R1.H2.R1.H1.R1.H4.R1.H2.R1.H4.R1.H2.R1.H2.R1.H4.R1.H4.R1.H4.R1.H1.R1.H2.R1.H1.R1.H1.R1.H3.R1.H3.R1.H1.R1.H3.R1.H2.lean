import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s37997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 7305631313796454940698) (lf 90117)) (node (lf 11476967587) (lf 112160655638556) (lf 11476967587) (lf 11476967587)) (node (lf 7047094341) (lf 15435874362) (lf 7047094341) (lf 7047094341)) (node (lf 128108608643239) (lf 1130507971483648042) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112160656171140) (lf 918820090991050763) (lf 8781532989073698357310) (lf 112160656171140)) (node (lf 11544125602) (lf 8265060173910305767468) (lf 11544125602) (lf 11544125602)) (node (lf 12396716473473078755344) (lf 9150666036628746534988) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 13577312605488510992464) (lf 6124985639985762959368) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7822230220957885309060) (lf 6715425574329711493144) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557187605) (lf 105565196386356) (lf 3557187605) (lf 3557187605)) (node (lf 9076798002144061472918) (lf 9150666050922397696102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007677) (lf 8781623031379431981064) (lf 1007677) (lf 1007677))) (node (node (lf 14631010459) (lf 123155503644696) (lf 14631010459) (lf 14631010459)) (node (lf 11732417495893667069982) (lf 112162400469046) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332690034719) (lf 1130517865612050452) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 7305604288900155785236) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3457383) (lf 7674755349754201849888) (lf 1335443)) (node (lf 12148056227) (lf 9150666010240467468316) (lf 12148056227) (lf 12148056227)) (node (lf 58829979607107) (lf 8265096213702441074752) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584161895) (lf 1130512370872401982) (lf 7584161895) (lf 7584161895))) (node (node (lf 3288473609) (lf 864791188308672523) (lf 8560181070686570725444) (lf 3288473609)) (node (lf 90673421238059478307602444) (lf 8486484153190006341676) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134419) (lf 123159530176596) (lf 14430134419) (lf 14430134419)) (node (lf 1007735) (lf 7305586267904576503816) (lf 1007735) (lf 1007735))) (node (node (lf 117659959230615) (lf 8043600154838469885976) (lf 117659959230615) (lf 117659959230615)) (node (lf 65425170161703) (lf 8855401024664405458996) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973385241) (lf 666607519493423112) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 8559955859918876213260) (lf 3449251) (lf 3449251))) (node (node (lf 88521223397517) (lf 7895981168451274506268) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953567408) (lf 981884781439172662) (lf 12953567408) (lf 12953567408)) (node (lf 1585320401457315872) (lf 1130534358420930582) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277113) (lf 7969786154746709934100) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13221568645) (lf 3506545) (lf 7010528451209908797478) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 819749694074175532) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124497688531386380) (lf 119859653066816) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 61030076604459) (lf 1130517869235929162) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1008923970718318603) (lf 8560262138778398425162) (lf 14161207443)) (node (lf 4228243499) (lf 9150666019036560490540) (lf 4228243499) (lf 4228243499)) (node (lf 990910679573217428) (lf 8855446079352376918102) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1859763) (lf 7305649318299359805448) (lf 1859763) (lf 1859763))) (node (node (lf 5972959257) (lf 7896071238244798824472) (lf 5972959257) (lf 5972959257)) (node (lf 8120623129) (lf 1116991671688314932) (lf 8120623129) (lf 8120623129)) (node (lf 1117015867454570708) (lf 1130534357481406472) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260687) (lf 7674566187574735667212) (lf 3260687) (lf 3260687))) (node (node (lf 6375596059) (lf 98966515908636) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 131953610063926) (lf 15235375299) (lf 15235375299)) (node (lf 1013430876934635680) (lf 1130494776672829472) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3227975) (lf 8781587009179482718228) (lf 3227975) (lf 3227975)))) (node (node (node (lf 221195) (lf 3441021) (lf 8781650069469870669862) (lf 221195)) (node (lf 15637815433) (lf 1035922479140782124) (lf 15637815433) (lf 15637815433)) (node (lf 1712331) (lf 8043744298613848326220) (lf 1712331) (lf 1712331)) (node (lf 1941709) (lf 1130534363923857512) (lf 1941709) (lf 1941709))) (node (node (lf 117110136283283) (lf 7084252369413516525592) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686381) (lf 918833285130829876) (lf 16174686381) (lf 16174686381)) (node (lf 119311441748167) (lf 126458467762266) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577781975) (lf 7453367386077380771848) (lf 16577781975) (lf 16577781975))) (node (node (lf 972865490711134344) (lf 8855392002071987912728) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 94905178115550791936065562) (lf 7822284278442500816950) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956933029675162) (lf 936825696562053132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490077) (lf 7969849200743446724620) (lf 3490077) (lf 3490077))) (node (node (lf 87046201075363972785569808) (lf 85769020981276) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14430036163) (lf 112157300195386) (lf 14430036163) (lf 14430036163)) (node (lf 127558517031076) (lf 1130514568150859812) (lf 127558517031076) (lf 127558517031076)) (node (lf 3440973) (lf 7453340372176197894166) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286727) (lf 3162463) (lf 8781587012478017601562) (lf 286727)) (node (lf 12013854883) (lf 8855401011470265925660) (lf 12013854883) (lf 12013854883)) (node (lf 7046995977) (lf 16107044922) (lf 7046995977) (lf 7046995977)) (node (lf 127008828350631) (lf 1130522265135022122) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 864785690750451719) (lf 8560181067388035842110) (lf 139275)) (node (lf 1417261) (lf 112161729380396) (lf 1417261) (lf 1417261)) (node (lf 132506252353741) (lf 8265105231896812109908) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192074449) (lf 7231790284410349322248) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84022336846697872777953286) (lf 7896017195049270280216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93091568025196665124454420) (lf 918833287144243252) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 16107044970) (lf 66526426882133) (lf 66526426882133)) (node (lf 2056429) (lf 5903624713299868942348) (lf 2056429) (lf 2056429))) (node (node (lf 18143888236565) (lf 1080947480969691160) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 954863183674900534) (lf 12886466742) (lf 12886466742)) (node (lf 1576312102422495262) (lf 1130488178931875862) (lf 1576312102422495262) (lf 1576312102422495262)) (node (lf 3457325) (lf 8559982885914686996500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3457387) (lf 8560054952304818077732) (lf 1089541)) (node (lf 12148121765) (lf 810742494819418156) (lf 12148121765) (lf 12148121765)) (node (lf 12175328519691862294538) (lf 9150539929242110165056) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16712016103) (lf 1130525565012131902) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436219409) (lf 117653516009483) (lf 8560262135479863541828) (lf 5436219409)) (node (lf 97318390243469) (lf 119858310889516) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623812) (lf 126458065109076) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 8559964864919107715080) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 8855256894083166552088) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322647) (lf 981883681927544884) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769369) (lf 1130491476527284232) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7231799293808627335180) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682645) (lf 8855211860285916020764) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 8486511180285328752694) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1130496975293464602) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440955) (lf 7969876226739257507860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7969849215037097885734) (lf 11074183301)) (node (lf 15503515811) (lf 7896026213243641315372) (lf 15503515811) (lf 15503515811)) (node (lf 114912724082829) (lf 123158187999296) (lf 114912724082829) (lf 114912724082829)) (node (lf 109412288176133265261412394) (lf 972891876976427088) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1220629) (lf 14630469643) (lf 8560289163674697580624) (lf 1220629)) (node (lf 7449600047) (lf 7084369478396991160372) (lf 7449600047) (lf 7449600047)) (node (lf 1761367) (lf 126458199326806) (lf 1761367) (lf 1761367)) (node (lf 958549) (lf 7305658325498614562824) (lf 958549) (lf 958549))) (node (node (lf 119307280507029) (lf 8855301930079440338968) (lf 119307280507029) (lf 119307280507029)) (node (lf 8120705049) (lf 136351522422836) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454554264) (lf 1130485979237498892) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227925) (lf 7674584201973245181964) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 7822239228152575868956) (lf 1318945) (lf 1318945)) (node (lf 11953868503918561476612) (lf 963875879145439290) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859779) (lf 1130512368859136032) (lf 1859779) (lf 1859779)) (node (lf 3375433) (lf 6272586621870053474326) (lf 3375433) (lf 3375433)))) (node (node (node (lf 24740957921293) (lf 3383707) (lf 7969849217236121141290) (lf 24740957921293)) (node (lf 127555161342088) (lf 11543199788) (lf 127555161342088) (lf 127555161342088)) (node (lf 1663175) (lf 9150566957436944203852) (lf 1663175) (lf 1663175)) (node (lf 62129856929895) (lf 5903588682303826657288) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 99516071190661) (lf 8855139800492854706200) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 1080962874132086836) (lf 1466419) (lf 1466419)) (node (lf 122610110881943) (lf 131956025983066) (lf 122610110881943) (lf 122610110881943)) (node (lf 2039929) (lf 8560172030501967134728) (lf 2039929) (lf 2039929))) (node (node (lf 32437539397651) (lf 8486466127796380549144) (lf 32437539397651) (lf 32437539397651)) (node (lf 4094124061) (lf 8486367065097252634678) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 1044912087619141644) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 7674755338759085572108) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454617) (lf 7527136358968959959068) (lf 123708011454617) (lf 123708011454617)) (node (lf 126458200121538) (lf 1117009263874179130) (lf 126458200121538) (lf 126458200121538)) (node (lf 61029942616135) (lf 1130496976098770982) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342673) (lf 7305793441184017317910) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 7674701306558673305632) (lf 548875)) (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159817) (lf 8043699256020504772672) (lf 7047159817) (lf 7047159817)) (node (lf 9076870068535266394310) (lf 1130507971886301232) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 385035) (lf 11543085067) (lf 8560226103384309628990) (lf 385035)) (node (lf 59926672416811) (lf 8855392013067104190508) (lf 59926672416811) (lf 59926672416811)) (node (lf 6107603027) (lf 117661971955796) (lf 6107603027) (lf 6107603027)) (node (lf 132507057660081) (lf 7969660047360073564168) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546408279781031942) (lf 810731502924365848) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 99517749035156) (lf 7896161325630509187124) (lf 99517749035156) (lf 99517749035156)) (node (lf 53332287348761) (lf 137999850315814) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 6493920523659648335884) (lf 3187075) (lf 3187075))) (node (node (lf 33537051025421) (lf 131951596797976) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356260913) (lf 8043744286519220420662) (lf 35738356260913) (lf 35738356260913)) (node (lf 14967070935) (lf 1130496975025029142) (lf 14967070935) (lf 14967070935)) (node (lf 3309873) (lf 7969714097152671875092) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 8781505953182282924068) (lf 4630585349)) (node (lf 1482917) (lf 7896017206044386557996) (lf 1482917) (lf 1482917)) (node (lf 14698504387) (lf 963875880487796800) (lf 14698504387) (lf 14698504387)) (node (lf 16712016103) (lf 1130512371275055172) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 1008911876090232843) (lf 8781587036667273412678) (lf 1812127763)) (node (lf 1062946280693907596) (lf 123156845821996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 119311307530437) (lf 9150666041026793046100) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056439) (lf 6125039683181291503624) (lf 2056439) (lf 2056439))) (node (node (lf 48930482233367) (lf 918817891968040984) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 8486511179185817124916) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 1130500272620437512) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293449) (lf 8559964867118130970636) (lf 3293449) (lf 3293449))) (node (node (lf 990878240020267148) (lf 810733698726395932) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13356277955) (lf 123157516910646) (lf 13356277955) (lf 13356277955)) (node (lf 123709890961617) (lf 1130512368456482842) (lf 123709890961617) (lf 123709890961617)) (node (lf 3277117) (lf 7969885233938512265236) (lf 3277117) (lf 3277117)))) (node (node (node (lf 188423) (lf 3449251) (lf 7305793449980110340134) (lf 188423)) (node (lf 11208532105) (lf 9150404810258172526636) (lf 11208532105) (lf 11208532105)) (node (lf 114912724033677) (lf 1116998268758081600) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742797) (lf 1044949471014486096) (lf 7315742797) (lf 7315742797))) (node (node (lf 46732801187861) (lf 15435874315) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695672337) (lf 8043600170231632674868) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641470535) (lf 131955757547606) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147479) (lf 7231979435594699227144) (lf 8121147479) (lf 8121147479))) (node (node (lf 88520954912905) (lf 8265060162915189489688) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638710399003) (lf 981884780365168694) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696389844703002698) (lf 1130494775330652172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 7674593209172499939340) (lf 3277079) (lf 3277079))) (node (node (lf 53328528777241) (lf 8855256896282189807644) (lf 53328528777241) (lf 53328528777241)) (node (lf 14295867589) (lf 105560230330426) (lf 14295867589) (lf 14295867589)) (node (lf 15638225093) (lf 1130517866417356832) (lf 15638225093) (lf 15638225093)) (node (lf 3162443) (lf 7969714098252183502870) (lf 3162443) (lf 3162443)))) (node (node (node (lf 81000833945388945089052676) (lf 918817891967762443) (lf 8560262121186212380714) (lf 81000833945388945089052676)) (node (lf 58827026571307) (lf 8043645201829859950636) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958087) (lf 9150593979034708475980) (lf 1958087) (lf 1958087)) (node (lf 16175194343) (lf 7453115184498247565320) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670533) (lf 774702702684110872) (lf 117108525670533) (lf 117108525670533)) (node (lf 12282405043) (lf 7822284277342989189172) (lf 12282405043) (lf 12282405043)) (node (lf 118211661586583) (lf 126458870415456) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712122584) (lf 8560181037701221892104) (lf 16712122584) (lf 16712122584))) (node (node (lf 85231410240267290920763402) (lf 117657945423896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094074925) (lf 105565330604086) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1130491477332590612) (lf 15101305037) (lf 15101305037)) (node (lf 3227941) (lf 8560262104693537964044) (lf 3227941) (lf 3227941))) (node (node (lf 123158188531868) (lf 8486367050803601473564) (lf 123158188531868) (lf 123158188531868)) (node (lf 4765294601) (lf 1008926169741606970) (lf 4765294601) (lf 4765294601)) (node (lf 61029808365607) (lf 1130512369261789222) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473749) (lf 7674737329858134196246) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 1315075282931302404) (lf 8855473069064303984668) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12101532535098593280008) (lf 8855355995265201438784) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9076870068535266164902) (lf 1130522265537675312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 963869282075574283) (lf 8781695118660283990078) (lf 2214731789)) (node (lf 59926672416805) (lf 963864885371519020) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916739) (lf 8486511196778003169364) (lf 14295916739) (lf 14295916739)) (node (lf 1085498367919390896) (lf 5903633718300100444168) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782145171) (lf 819738698957897752) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309015) (lf 9150539922645040398388) (lf 4228309015) (lf 4228309015)) (node (lf 6510288981) (lf 138001997799494) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 10478020867438799962132) (lf 774704901707366428) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575921) (lf 9150548930943806783542) (lf 4362575921) (lf 4362575921)) (node (lf 53332690018337) (lf 1130514567211335702) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 7674593213570546450452) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 8560226089090658467876) (lf 2483200005)) (node (lf 11611185285) (lf 810742498040643628) (lf 11611185285) (lf 11611185285)) (node (lf 44535388921869) (lf 8265123235300205346880) (lf 44535388921869) (lf 44535388921869)) (node (lf 16712081641) (lf 1130517868967493702) (lf 16712081641) (lf 16712081641))) (node (node (lf 12013707411) (lf 1080976068271767563) (lf 8781650087062056714310) (lf 12013707411)) (node (lf 3288719399) (lf 126455380754476) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237781) (lf 8855419057754612645974) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056419) (lf 7674566185375712411656) (lf 2056419) (lf 2056419))) (node (node (lf 2214797333) (lf 1116976278525132824) (lf 2214797333) (lf 2214797333)) (node (lf 3691421721) (lf 8855473082258443518004) (lf 3691421721) (lf 3691421721)) (node (lf 136904298930389) (lf 1130517864806744072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293453) (lf 7969687071156861091852) (lf 3293453) (lf 3293453))) (node (node (lf 4228128799) (lf 8264952078723155656732) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 1080963973644107830) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 1130525562596212762) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 7969903248337021779988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 8560226090190170095654) (lf 9739988966106397196292)) (node (lf 15637733513) (lf 954857684640153644) (lf 15637733513) (lf 15637733513)) (node (lf 8707800064226900869260) (lf 136352327729216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315497005) (lf 1130525566756962392) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516071190675) (lf 16643981323) (lf 99516071190675) (lf 99516071190675)) (node (lf 91882494649641645491191824) (lf 8855256909476329340980) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 65427317907479) (lf 123159932829786) (lf 65427317907479) (lf 65427317907479)) (node (lf 7986667575) (lf 8191210127429340741640) (lf 7986667575) (lf 7986667575))) (node (node (lf 720660063086346376) (lf 112160387203096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 32439015923739) (lf 1080963973643714614) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 891789700288266252) (lf 121510733373595) (lf 121510733373595)) (node (lf 3277083) (lf 8560054939110678544396) (lf 3277083) (lf 3277083))) (node (node (lf 87045020344130017658339344) (lf 918820090991296540) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 954875284410613892) (lf 954875276826345530) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15637979301) (lf 1130496975964553252) (lf 15637979301) (lf 15637979301)) (node (lf 3293515) (lf 7969741119849947774998) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112710479093893) (lf 1008889885857349639) (lf 8781587024572645507120) (lf 112710479093893)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6510223437) (lf 126457528238156) (lf 6510223437) (lf 6510223437)) (node (lf 62129856913489) (lf 5534689829625983565832) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822122132367603810436) (lf 8043555118842196099096) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282388627) (lf 8486367063997741006900) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061571270) (lf 136354475212896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1007723) (lf 8191291192222633558024) (lf 1007723) (lf 1007723))) (node (node (lf 85232590957989897410068490) (lf 9150566928849641881624) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 8486421108292781178934) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 1130500273425743892) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 7453160227091591118868) (lf 3162407) (lf 3162407))) (node (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 7047159879) (lf 14630469690) (lf 7047159879) (lf 7047159879)) (node (lf 108203214782563847118798918) (lf 1130525563401519142) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408215) (lf 7969930271034297679894) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 155653) (lf 3473755) (lf 7674566195271317061658) (lf 155653)) (node (lf 12013838499) (lf 8855392004271011168284) (lf 12013838499) (lf 12013838499)) (node (lf 5436383241) (lf 131948912394298) (lf 5436383241) (lf 5436383241)) (node (lf 131407277777063) (lf 1130512369530224682) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112161729912964) (lf 981870486713761803) (lf 7674737351848366751806) (lf 112161729912964)) (node (lf 1409195) (lf 918828889097732140) (lf 1409195) (lf 1409195)) (node (lf 15101206733) (lf 131955086458956) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992432) (lf 6272559592575707807752) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 7084360455804573614104) (lf 1237015) (lf 1237015)) (node (lf 4094074917) (lf 7896125296833490157620) (lf 4094074917) (lf 4094074917)) (node (lf 9076798001593970114710) (lf 131956831289446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 958573) (lf 8560289124092278980616) (lf 958573) (lf 958573))) (node (node (lf 119857237680274) (lf 8855473066865280729112) (lf 119857237680274) (lf 119857237680274)) (node (lf 11732412989545260630046) (lf 7896161326730020814902) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393756520478) (lf 1130522263658627092) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3326247) (lf 7674539170375017906196) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3359083) (lf 7969930276531855818784) (lf 1597587)) (node (lf 1351843) (lf 131951865233436) (lf 1351843) (lf 1351843)) (node (lf 12175256454401242972170) (lf 8486457142587358347328) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 8121032807) (lf 1130514569895690302) (lf 8121032807) (lf 8121032807))) (node (node (lf 5435957257) (lf 12214255623) (lf 7969930296323065118788) (lf 5435957257)) (node (lf 97318390292645) (lf 981879283881033772) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 1035944469642133588) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 7453160220494521352200) (lf 974931) (lf 974931))) (node (node (lf 117659959222418) (lf 8264961083723387158552) (lf 117659959222418) (lf 117659959222418)) (node (lf 93696104730988573316399126) (lf 9150548929844295155764) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426865689) (lf 1130484879457419272) (lf 66526426865689) (lf 66526426865689)) (node (lf 3482023) (lf 8781316788803793485836) (lf 3482023) (lf 3482023))) (node (node (lf 86322065875085) (lf 8264916049926136627228) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567392) (lf 8855419040162426601526) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457250336) (lf 1130491477735243802) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309881) (lf 7305793440084505690132) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10000375941) (lf 3359091) (lf 7969759143044550311974) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 7084369473998944649260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12249124496039062568972) (lf 1008911876761583680) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 58830516477995) (lf 1130525565817438282) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013756563) (lf 14362001419) (lf 8191327260602071187536) (lf 12013756563)) (node (lf 7449468971) (lf 131952938975276) (lf 7449468971) (lf 7449468971)) (node (lf 972894631594852500) (lf 9150593984532266614870) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1728691) (lf 7674584199774221926408) (lf 1728691) (lf 1728691))) (node (node (lf 5972893705) (lf 8265006119719660945432) (lf 5972893705) (lf 5972893705)) (node (lf 4362510361) (lf 12080463924) (lf 4362510361) (lf 4362510361)) (node (lf 1008925627905638552) (lf 666609718516678668) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293455) (lf 7969714092754625363980) (lf 3293455) (lf 3293455))) (node (node (lf 4228112407) (lf 819740897981153308) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 136351656640566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1859683) (lf 1130496975696117792) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 8560262109091584475156) (lf 3260743) (lf 3260743)))) (node (node (node (lf 352267) (lf 3473789) (lf 7969786166841337839658) (lf 352267)) (node (lf 96768164659336) (lf 94565114003500) (lf 96768164659336) (lf 96768164659336)) (node (lf 1712327) (lf 8855401037858544992332) (lf 1712327) (lf 1712327)) (node (lf 1941677) (lf 5460866824533992112136) (lf 1941677) (lf 1941677))) (node (node (lf 86321931657349) (lf 7526974227183351070744) (lf 86321931657349) (lf 86321931657349)) (node (lf 132504104607917) (lf 981883680853540916) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441748119) (lf 1080983764853407834) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781943) (lf 7674728314962298044424) (lf 16577781943) (lf 16577781943))) (node (node (lf 972865490711117960) (lf 9150539907251877609496) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362575931) (lf 7896071254737473241142) (lf 4362575931) (lf 4362575931)) (node (lf 9224362949183415074970) (lf 1130517865075179532) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522845) (lf 7674728317161321299980) (lf 3522845) (lf 3522845))) (node (node (lf 106113677893785) (lf 1080949679992553500) (lf 106113677893785) (lf 106113677893785)) (node (lf 15503777987) (lf 1117004865827602490) (lf 15503777987) (lf 15503777987)) (node (lf 129757540286628) (lf 1130517866685792292) (lf 129757540286628) (lf 129757540286628)) (node (lf 3457357) (lf 7969849206241004863510) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548871) (lf 3211615) (lf 8560262112390119358490) (lf 548871)) (node (lf 15235080355) (lf 117658213859356) (lf 15235080355) (lf 15235080355)) (node (lf 7047159889) (lf 16643981370) (lf 7047159889) (lf 7047159889)) (node (lf 135805726941351) (lf 1130525563669954602) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 139271) (lf 963864884028997643) (lf 8781541996272953114686) (lf 139271)) (node (lf 26941055131685) (lf 7896161321232462676012) (lf 26941055131685) (lf 26941055131685)) (node (lf 131956429430988) (lf 963886875604074580) (lf 131956429430988) (lf 131956429430988)) (node (lf 132507192074417) (lf 7305577260705321746440) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517438318590189256710) (lf 8043591147639215128600) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 99517816152213) (lf 8855355988668131672116) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 16643981418) (lf 48934106603545) (lf 48934106603545)) (node (lf 2056413) (lf 6051198665889813790732) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236557) (lf 1116976278525526040) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564854) (lf 8855392018564662329398) (lf 1564854) (lf 1564854)) (node (lf 123710025195735) (lf 1130491477466808342) (lf 123710025195735) (lf 123710025195735)) (node (lf 3178801) (lf 8781343814799604269076) (lf 3178801) (lf 3178801)))) (node (node (node (lf 872488965) (lf 3162479) (lf 7969786163542802956324) (lf 872488965)) (node (lf 11611185285) (lf 7084360466799689891884) (lf 11611185285) (lf 11611185285)) (node (lf 13758980291) (lf 116561118134336) (lf 13758980291) (lf 13758980291)) (node (lf 1908967) (lf 1130531062570352702) (lf 1908967) (lf 1908967))) (node (node (lf 1204243) (lf 131948912001035) (lf 7969930297422576746566) (lf 1204243)) (node (lf 130304007577741) (lf 1008900881645305900) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623764) (lf 1080980466318524500) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 8781325793804024987656) (lf 811059) (lf 811059))) (node (node (lf 1677910037) (lf 9150404799263056248856) (lf 1677910037) (lf 1677910037)) (node (lf 855784546461073558) (lf 8855419039062914973748) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8120901657) (lf 1130493675550572552) (lf 8120901657) (lf 8120901657)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 720662262378037388) (lf 9150359765465805717532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4765294659) (lf 1008906379203444790) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1130500273828397082) (lf 123710025179345) (lf 123710025179345)) (node (lf 3473723) (lf 8191237155624174780436) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3375481) (lf 8191210143922015158310) (lf 13221666949)) (node (lf 15503646887) (lf 8486322023603420708908) (lf 15503646887) (lf 15503646887)) (node (lf 112713566560397) (lf 9150620994035402981440) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 1130522267685158992) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 29139004497941) (lf 15033171979) (lf 8781650092559614853200) (lf 29139004497941)) (node (lf 1450033) (lf 7527091336166825705524) (lf 1450033) (lf 1450033)) (node (lf 52232775721031) (lf 1117010363385987158) (lf 52232775721031) (lf 52232775721031)) (node (lf 958517) (lf 7674593206973476683784) (lf 958517) (lf 958517))) (node (node (lf 88520954929289) (lf 9150449835259330035736) (lf 88520954929289) (lf 88520954929289)) (node (lf 1405158271735988248) (lf 864791188308705334) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1794139) (lf 1130488178260787212) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 7969732107153134878732) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 7896026204447548293148) (lf 53328528793629) (lf 53328528793629)) (node (lf 117111747289283) (lf 981890277923356730) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859747) (lf 909815093511405600) (lf 1859747) (lf 1859747)) (node (lf 3408201) (lf 6125039690877872898070) (lf 3408201) (lf 3408201)))) (node (node (node (lf 42333143965709) (lf 702645106632753163) (lf 8781505956480817807402) (lf 42333143965709)) (node (lf 127555161325704) (lf 7527136367765052981292) (lf 127555161325704) (lf 127555161325704)) (node (lf 1827019) (lf 119860458373196) (lf 1827019) (lf 1827019)) (node (lf 13503521126143666995246) (lf 6124949611188743929864) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108257235077) (lf 9150287705672744402968) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 1116991671687921716) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415303) (lf 136354072559706) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121032793) (lf 7674737322161552801800) (lf 8121032793) (lf 8121032793))) (node (node (lf 50029725442067) (lf 963853890255241240) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575925) (lf 864791191127326774) (lf 4362575925) (lf 4362575925)) (node (lf 14832853197) (lf 1130534357749841932) (lf 14832853197) (lf 14832853197)) (node (lf 3293473) (lf 7969930265536739541004) (lf 3293473) (lf 3293473))) (node (node (lf 105563922071704) (lf 7822284264148849655836) (lf 105563922071704) (lf 105563922071704)) (node (lf 5436399685) (lf 14227767354) (lf 5436399685) (lf 5436399685)) (node (lf 61029942616103) (lf 1130500274633703462) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375445) (lf 7453367393773962166294) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 7969849211738563002400) (lf 286739)) (node (lf 1351717) (lf 9150593952646429409308) (lf 1351717) (lf 1351717)) (node (lf 12101532535098593296452) (lf 8265060184905422045248) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 9076870068535266394278) (lf 1130512369932877872) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385055) (lf 819754091852234763) (lf 8781587032269226901566) (lf 385055)) (node (lf 33538124898341) (lf 9150539918246993887276) (lf 33538124898341) (lf 33538124898341)) (node (lf 6107619411) (lf 981901274113589332) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 8191020976244990836744) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 100615582834835) (lf 8855247886883911794712) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148048020) (lf 8265096207105371308084) (lf 12148048020) (lf 12148048020)) (node (lf 8120901719) (lf 138000118751274) (lf 8120901719) (lf 8120901719)) (node (lf 3195139) (lf 7010429357724455305228) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 136349643374616) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592305) (lf 8265105215404137693238) (lf 4362592305) (lf 4362592305)) (node (lf 123160269373654) (lf 1130500273559961622) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391797) (lf 8191075026037589147668) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409392645) (lf 3309935) (lf 7674737337554715590692) (lf 1409392645)) (node (lf 1351813) (lf 8043591158634331406380) (lf 1351813) (lf 1351813)) (node (lf 119860459299010) (lf 8855401031261475225664) (lf 119860459299010) (lf 119860459299010)) (node (lf 16712081641) (lf 1130525565414785092) (lf 16712081641) (lf 16712081641))) (node (node (lf 3422773267) (lf 105560230330375) (lf 8191327255104513048646) (lf 3422773267)) (node (lf 1062944631225090188) (lf 1035922479409578028) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530389) (lf 131955623329876) (lf 119311307530389) (lf 119311307530389)) (node (lf 2023651) (lf 7010483398720960593928) (lf 2023651) (lf 2023651))) (node (node (lf 1677910025) (lf 981868287690752024) (lf 1677910025) (lf 1677910025)) (node (lf 1107989974220062870) (lf 8855446060660679245876) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 1130507969201946632) (lf 136904298930391) (lf 136904298930391)) (node (lf 3178765) (lf 6051225687487578062860) (lf 3178765) (lf 3178765))) (node (node (lf 990879889489035404) (lf 7084360458003596869660) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13624713411) (lf 1035927976967716918) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961569) (lf 1130514567479771162) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244351) (lf 8191246162823429537812) (lf 3244351) (lf 3244351)))) (node (node (node (lf 319495) (lf 3473785) (lf 7674728331454972461094) (lf 319495)) (node (lf 15637733541) (lf 100067101294636) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 12885770304) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742765) (lf 1130531063778312272) (lf 7315742765) (lf 7315742765))) (node (node (lf 83417800140907063963435012) (lf 131948912394247) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11215908654132681342992) (lf 8264961099116549947444) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641470487) (lf 136353804124246) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147447) (lf 7305766411889671651336) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307817394325) (lf 918817893981454360) (lf 119307817394325) (lf 119307817394325)) (node (lf 33539064422427) (lf 1008906378532044854) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765696389844703002650) (lf 1130496974353940492) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 7231889365801174908940) (lf 3293463) (lf 3293463))) (node (node (lf 53328528777233) (lf 9150404801462079504412) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289221) (lf 1080969471201902650) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638225061) (lf 1130525562998865952) (lf 15638225061) (lf 15638225061)) (node (lf 3195211) (lf 8560009908611962896406) (lf 3195211) (lf 3195211)))) (node (node (node (lf 81000834017446539126980612) (lf 954846689523597323) (lf 8781650071668893925418) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 8265006130714777223212) (lf 58827831877675) (lf 58827831877675)) (node (lf 1958111) (lf 123158993305676) (lf 1958111) (lf 1958111)) (node (lf 16108085478) (lf 7674476113383164837896) (lf 16108085478) (lf 16108085478))) (node (node (lf 117110136348821) (lf 7527046284777389129752) (lf 117110136348821) (lf 117110136348821)) (node (lf 12148170915) (lf 7896071253637961613364) (lf 12148170915) (lf 12148170915)) (node (lf 122609976533143) (lf 15033253984) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905708339416) (lf 8781541966586139164680) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 85232590831888008332066826) (lf 8486484142194890063896) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094074909) (lf 7896125297933001785398) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1130493676355878932) (lf 15101304989) (lf 15101304989)) (node (lf 3260709) (lf 5682272796012252938260) (lf 3260709) (lf 3260709))) (node (node (lf 123158188531864) (lf 864776897476165660) (lf 123158188531864) (lf 123158188531864)) (node (lf 5973352519) (lf 119853881704506) (lf 5973352519) (lf 5973352519)) (node (lf 65428391780423) (lf 1130514568285077542) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490133) (lf 8191246163922941165590) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7674737335355692335136) (lf 1204357)) (node (lf 1315079680977813508) (lf 126454307012636) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 1663051) (lf 9150503900445091135552) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1130525564072607792) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 1080962874132037643) (lf 7674737355146901635140) (lf 3288473613)) (node (lf 33538393350157) (lf 8855401020266358947884) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 1008922871877861460) (lf 14295916691) (lf 14295916691)) (node (lf 1085498367650955440) (lf 6124994647185017716744) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 100065759912082) (lf 7084369463003828371480) (lf 100065759912082) (lf 100065759912082)) (node (lf 3691307031) (lf 116560312827956) (lf 3691307031) (lf 3691307031)) (node (lf 66526963769429) (lf 138002266234954) (lf 66526963769429) (lf 66526963769429)) (node (lf 3285391) (lf 7674512144379207122956) (lf 3285391) (lf 3285391))) (node (node (lf 10478020865789331144716) (lf 7084324429206577840156) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362477601) (lf 117659958689846) (lf 4362477601) (lf 4362477601)) (node (lf 53332689952801) (lf 1130517865746268182) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178809) (lf 8781397857995132813332) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3441009) (lf 8781587017975575740452) (lf 9463472261)) (node (lf 12148056197) (lf 8855247897879028072492) (lf 12148056197) (lf 12148056197)) (node (lf 42336231399437) (lf 981890278997311552) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030211084363) (lf 1130525565549002822) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 14161191059) (lf 13690830859) (lf 7969930299621600002122) (lf 14161191059)) (node (lf 4228259887) (lf 1080958476085968940) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 9150566962934502342742) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056403) (lf 7969714090555602108424) (lf 2056403) (lf 2056403))) (node (node (lf 1677893641) (lf 10201022488) (lf 1677893641) (lf 1677893641)) (node (lf 8120623157) (lf 9150620987438333214772) (lf 8120623157) (lf 8120623157)) (node (lf 123709622493337) (lf 1130522262853320712) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162383) (lf 6051252709085342334988) (lf 3162383) (lf 3162383))) (node (node (lf 6375612447) (lf 8486313007608072929308) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 1116992771199942710) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764448) (lf 1130531060154433562) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 8560199058696801173524) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778629) (lf 3375485) (lf 8781587019075087368230) (lf 10268778629)) (node (lf 11879620745) (lf 963864884029112364) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898132620) (lf 8855392030659290234956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974509) (lf 1044953869060997208) (lf 1974509) (lf 1974509))) (node (node (lf 117108257235091) (lf 6346382606463792283672) (lf 117108257235091) (lf 117108257235091)) (node (lf 11216124835161333678096) (lf 9150404814656219037748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 103367511432038939215151174) (lf 1035947768177016922) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130791) (lf 8560145008904202862600) (lf 16712130791) (lf 16712130791))) (node (node (lf 7969714099905612644488) (lf 7896161310237346398232) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 94905178124558541550665770) (lf 1116992771199549494) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 1130512367516958732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293467) (lf 7969786150348663422988) (lf 3293467) (lf 3293467))) (node (node (lf 87046200935750735069642768) (lf 954848888547131420) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1630279) (lf 963882476215304250) (lf 1630279) (lf 1630279)) (node (lf 15906414757) (lf 1130500274499485732) (lf 15906414757) (lf 15906414757)) (node (lf 3342667) (lf 8191102048734865047574) (lf 3342667) (lf 3342667)))) (node (node (node (lf 112711552835717) (lf 1008889885857349643) (lf 8560262124484747264048) (lf 112711552835717)) (node (lf 90068884532267570048622602) (lf 105564659515436) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 1080976068272013388) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913457) (lf 5682263782215928414216) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230220957885309074) (lf 774702705905336344) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 819754100241744018) (lf 864790091615698996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8191327264458147414166) (lf 1080990361923174502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1007707) (lf 8560226073697495678984) (lf 1007707) (lf 1007707))) (node (node (lf 120407060603027) (lf 119856968712216) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 918834386655871030) (lf 35738356244535) (lf 35738356244535)) (node (lf 8265136760400524181660) (lf 1130507970007253012) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3211559) (lf 7674521155976508391444) (lf 3211559) (lf 3211559))) (node (node (lf 2886000675) (lf 8265060165114212745244) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 15033172026) (lf 5973270537) (lf 5973270537)) (node (lf 108202919607636519910162470) (lf 1130531060959739942) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3424599) (lf 8560226081394077073430) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 286725) (lf 3490139) (lf 7969714100451206758426) (lf 286725)) (node (lf 15235063971) (lf 9150539909450900865052) (lf 15235063971) (lf 15235063971)) (node (lf 7047159877) (lf 136347495776314) (lf 7047159877) (lf 7047159877)) (node (lf 128108608413863) (lf 1130514568553513002) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112161730035853) (lf 1008892084880637963) (lf 7969885257028256448574) (lf 112161730035853)) (node (lf 11544125602) (lf 8855355984270085161004) (lf 11544125602) (lf 11544125602)) (node (lf 16174948557) (lf 136353133035596) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510795824) (lf 6493920521460625080328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 47830836387863) (lf 7527082313574408159256) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074901) (lf 8265060178308352278580) (lf 4094074901) (lf 4094074901)) (node (lf 1777753) (lf 136354877866086) (lf 1777753) (lf 1777753)) (node (lf 892989) (lf 5534689831825006821388) (lf 892989) (lf 892989))) (node (node (lf 14631002258) (lf 9150620972045170425880) (lf 14631002258) (lf 14631002258)) (node (lf 12886466742) (lf 8265096208204882935862) (lf 12886466742) (lf 12886466742)) (node (lf 1576312652513886238) (lf 1130525562193559572) (lf 1576312652513886238) (lf 1576312652513886238)) (node (lf 3162411) (lf 7969687075554907602964) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597603) (lf 3391851) (lf 8560262115688654241824) (lf 1597603)) (node (lf 11611185315) (lf 136349911810076) (lf 11611185315) (lf 11611185315)) (node (lf 12175328511995280900106) (lf 954868681233039424) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 8121098345) (lf 1130517868430622782) (lf 8121098345) (lf 8121098345))) (node (node (lf 3288604689) (lf 12214255627) (lf 8191291225207982391364) (lf 3288604689)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8855473099850629562452) (lf 14698569875) (lf 14698569875)) (node (lf 1007699) (lf 7674521149379438624776) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 8486322012608304431128) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 117659824472116) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 1130485978969063432) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 5903633720499123699724) (lf 3514795) (lf 3514795))) (node (node (lf 121506572230797) (lf 8486276978811053899804) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624206496) (lf 9150566945342316298294) (lf 106115624206496) (lf 106115624206496)) (node (lf 12986944728738332016672) (lf 1130493676758532122) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3359035) (lf 7453367392674450538516) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074117765) (lf 3391859) (lf 7305766428382346068006) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124497688531337228) (lf 8855446067257749012544) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 109412288176133265261609034) (lf 1130531063375659082) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 14161240211) (lf 119853881704455) (lf 8560262142076933308496) (lf 14161240211)) (node (lf 4228243495) (lf 136350985551916) (lf 4228243495) (lf 4228243495)) (node (lf 990909030104334484) (lf 123159664394326) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1126035161941164210) (lf 7969732104954111623176) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 88520954929301) (lf 8486367048604578218008) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120705077) (lf 9150666023434607001652) (lf 8120705077) (lf 8120705077)) (node (lf 1117012018962530456) (lf 666609718919331852) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326223) (lf 6125057699778824273932) (lf 3326223) (lf 3326223))) (node (node (lf 6375596055) (lf 7084369465202851627036) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 918839882200645690) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 1130500274231050272) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 8781623037976501747732) (lf 3293511) (lf 3293511)))) (node (node (node (lf 614411) (lf 3506557) (lf 8560081977201117233194) (lf 614411)) (node (lf 127555161342116) (lf 1080958476085575724) (lf 127555161342116) (lf 127555161342116)) (node (lf 1827025) (lf 117661435084876) (lf 1827025) (lf 1827025)) (node (lf 15906480301) (lf 5534653800828964536328) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339658901) (lf 7895909108658213191704) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174817457) (lf 1008905279020417076) (lf 16174817457) (lf 16174817457)) (node (lf 122610110881991) (lf 1117012562409242714) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577650871) (lf 7969876220142187741192) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 8043645207327418089526) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 1130522263121756172) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 7674737324360576057356) (lf 3178785) (lf 3178785))) (node (node (lf 123705863938201) (lf 1116978477548388380) (lf 123705863938201) (lf 123705863938201)) (node (lf 127008023044291) (lf 13690830906) (lf 127008023044291) (lf 127008023044291)) (node (lf 129757942939812) (lf 1130525563267301412) (lf 129757942939812) (lf 129757942939812)) (node (lf 3490125) (lf 8191210135125922136086) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 7969786161343779700768) (lf 155659)) (node (lf 12013887651) (lf 8486484144393913319452) (lf 12013887651) (lf 12013887651)) (node (lf 5973352457) (lf 7822338327135587500096) (lf 5973352457) (lf 5973352457)) (node (lf 131407143297191) (lf 1130531061228175402) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 253969) (lf 1080958476085461003) (lf 7969903271426765963326) (lf 253969)) (node (lf 33538393350187) (lf 8265096202707324796972) (lf 33538393350187) (lf 33538393350187)) (node (lf 1728595) (lf 8855401042256591503444) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 7453151213295266594824) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546404981246148614) (lf 8264952076524132401176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12148162724) (lf 9150503893848021368884) (lf 12148162724) (lf 12148162724)) (node (lf 6510288983) (lf 136355548954736) (lf 6510288983) (lf 6510288983)) (node (lf 1941725) (lf 6124985642184786214924) (lf 1941725) (lf 1941725))) (node (node (lf 33537319477275) (lf 10201415704) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581121) (lf 9150539923744552026166) (lf 1581121) (lf 1581121)) (node (lf 15101321435) (lf 1130493676490096662) (lf 15101321435) (lf 15101321435)) (node (lf 3211569) (lf 7305631310497920057364) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409359877) (lf 3211631) (lf 8560081973902582349860) (lf 1409359877)) (node (lf 1417381) (lf 7527082324569524437036) (lf 1417381) (lf 1417381)) (node (lf 14698520779) (lf 8265105220901695832128) (lf 14698520779) (lf 14698520779)) (node (lf 136905372803303) (lf 1071961172771455038) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1543675923) (lf 475147) (lf 8191291226307494019142) (lf 1543675923)) (node (lf 792728653582860428) (lf 8855446056262632734764) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308434414017740820) (lf 1117009263874359380) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 679987) (lf 5903651732698609958920) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 100065759117336) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161190) (lf 9150566944242804670516) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 1130494775062216712) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227913) (lf 7674521151578461880332) (lf 3227913) (lf 3227913))) (node (node (lf 990879889489084564) (lf 94568469331996) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033730115) (lf 8855446061760190873654) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 1130507970409906202) (lf 123710025179297) (lf 123710025179297)) (node (lf 3506491) (lf 7453376399873705295892) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8560145025396877279270) (lf 13221798021)) (node (lf 126456052375714) (lf 819749697295401004) (lf 126456052375714) (lf 126456052375714)) (node (lf 121510062301381) (lf 126456722931776) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 1130525566220091472) (lf 1941613) (lf 1941613))) (node (node (lf 46731190542357) (lf 126450951569415) (lf 8781695128555888640080) (lf 46731190542357)) (node (lf 62125695688749) (lf 7822239241346715402292) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232775720983) (lf 14362165334) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023543) (lf 8781397851398063046664) (lf 2023543) (lf 2023543))) (node (node (lf 119307817394327) (lf 105563317338136) (lf 119307817394327) (lf 119307817394327)) (node (lf 1405189058732671028) (lf 918834384642457654) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 52232909840411) (lf 1130491476795719692) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 8560027917512914272268) (lf 3211543) (lf 3211543))) (node (node (lf 18143888220177) (lf 8486322014807327686684) (lf 18143888220177) (lf 18143888220177)) (node (lf 13758931139) (lf 1008911876090232890) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 1130514567882424352) (lf 15504007363) (lf 15504007363)) (node (lf 3457353) (lf 7010483406417541988374) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42334217805837) (lf 774702701744422923) (lf 7969885246033140170794) (lf 42334217805837)) (node (lf 1400875) (lf 7822284272944942678060) (lf 1400875) (lf 1400875)) (node (lf 1958091) (lf 8486511192379956658252) (lf 1958091) (lf 1958091)) (node (lf 1648379043718676526) (lf 7231754255613330292744) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 117110136316053) (lf 85772107743256) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 12080070708) (lf 3959857203) (lf 3959857203)) (node (lf 119311441649815) (lf 8855473106447699329120) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872496543863466164312) (lf 7969885227341442498568) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 50031738724379) (lf 8855401009271242670104) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575917) (lf 8855301946572114755638) (lf 4362575917) (lf 4362575917)) (node (lf 14832853149) (lf 1130485979774369812) (lf 14832853149) (lf 14832853149)) (node (lf 3178789) (lf 8560226075896518934540) (lf 3178789) (lf 3178789))) (node (node (lf 123156108116120) (lf 8043645193033766928412) (lf 123156108116120) (lf 123156108116120)) (node (lf 5973270597) (lf 1008923970718318650) (lf 5973270597) (lf 5973270597)) (node (lf 57731273252903) (lf 1130507971215212582) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391829) (lf 7674728322658879438870) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 8191210140623480274976) (lf 548883)) (node (lf 10773132750418740527108) (lf 123155772080156) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12101460473105837752328) (lf 8486421113790339317824) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 8781695141208057757862) (lf 1130514568956166192) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9961448981879765155846) (lf 864790088797028363) (lf 8781623061066245931070) (lf 9961448981879765155846)) (node (lf 24741897609229) (lf 116559775957036) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 9150566961834990714964) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919587536) (lf 8559955857719852957704) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118207768879251) (lf 9150395792063801491480) (lf 118207768879251) (lf 118207768879251)) (node (lf 1499191) (lf 8486457135990288580660) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 138000521404464) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 7231790286609372577804) (lf 3219847) (lf 3219847))) (node (node (lf 33537319477269) (lf 6641602571436743295004) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362592289) (lf 8486466144289054965814) (lf 4362592289) (lf 4362592289)) (node (lf 1843297) (lf 1130507970141470742) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 7969732111551181389844) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3342703) (lf 7969885242734605287460) (lf 2483134469)) (node (lf 99517413499013) (lf 8264952087519248678956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 9150548936441364922432) (lf 1679437) (lf 1679437)) (node (lf 1974505) (lf 1130534361507938372) (lf 1974505) (lf 1974505))) (node (node (lf 10134659219) (lf 12885426187) (lf 8560262136579375169606) (lf 10134659219)) (node (lf 1062946280693858444) (lf 8855473077860397006892) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 117112149942421) (lf 136353669906516) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023635) (lf 7231844327605877866504) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 1008889885857628184) (lf 5972893719) (lf 5972893719)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509721) (lf 1130512367248523272) (lf 123709622509721) (lf 123709622509721)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 2214846491) (lf 7527082315773431414812) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8855473083357955145782) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1130517866014703642) (lf 123709890896033) (lf 123709890896033)) (node (lf 3277119) (lf 8560181044298291658772) (lf 3277119) (lf 3277119)))) (node (node (node (lf 581639) (lf 3506553) (lf 7674737338654227218470) (lf 581639)) (node (lf 11879637129) (lf 864785690750566444) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898132676) (lf 9150666030031676768320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584194637) (lf 1071971068376105040) (lf 7584194637) (lf 7584194637))) (node (node (lf 83418980732527781374738436) (lf 131948912394251) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678124) (lf 8486322028001467220020) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 65427317907527) (lf 8486511200076538052698) (lf 65427317907527) (lf 65427317907527)) (node (lf 7986798679) (lf 7674701293364533772296) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307280490633) (lf 8855355973274968883224) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115739) (lf 1035927976698921014) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844702937114) (lf 1130500272888872972) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 7674611223571009454092) (lf 3326231) (lf 3326231))) (node (node (lf 53330676293661) (lf 100066027552796) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 1116998268757737530) (lf 13758931077) (lf 13758931077)) (node (lf 15235326117) (lf 1130534359092019232) (lf 15235326117) (lf 15235326117)) (node (lf 3244363) (lf 6272640665065582018582) (lf 3244363) (lf 3244363)))) (node (node (node (lf 81000834017453136398098442) (lf 963853888912556043) (lf 7969849220534656024624) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 864785693569187884) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978771065159878) (lf 1035940071595622476) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1974385) (lf 7969624018563054534664) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 7822194189957278826520) (lf 117110136283269) (lf 117110136283269)) (node (lf 12148170899) (lf 8043645206227906461748) (lf 12148170899) (lf 12148170899)) (node (lf 135804653068439) (lf 9150666047623862812768) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712007896) (lf 7674755336560062316552) (lf 16712007896) (lf 16712007896))) (node (node (lf 85232590957989897477251082) (lf 981868288764755992) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094009373) (lf 8043699250522946633782) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1130494775867523092) (lf 14832804045) (lf 14832804045)) (node (lf 3309861) (lf 5903633724897170210836) (lf 3309861) (lf 3309861))) (node (node (lf 1335331) (lf 8855301932278463594524) (lf 1335331) (lf 1335331)) (node (lf 7047094343) (lf 1080983764853276730) (lf 7047094343) (lf 7047094343)) (node (lf 65428391780391) (lf 1130517866820010022) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539285) (lf 8560181045397803286550) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3359079) (lf 8191246169420499304480) (lf 1335429)) (node (lf 1315079681447600132) (lf 1116978477548781596) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 50032947060803) (lf 112163071557696) (lf 50032947060803) (lf 50032947060803)) (node (lf 1908841) (lf 1130531061630828592) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 12080021511) (lf 7969885260326791331908) (lf 5435957261)) (node (lf 90673421238059478307651596) (lf 117659287601196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698602707) (lf 8855446078252865290324) (lf 14698602707) (lf 14698602707)) (node (lf 1085497268139327664) (lf 7010438362724686807048) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 117657945956498) (lf 7527091320773662916632) (lf 117657945956498) (lf 117657945956498)) (node (lf 34638307680295) (lf 8265105214304626065460) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287332377) (lf 138003608412254) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293443) (lf 7969660049559096819724) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799912972) (lf 7527046286976412385308) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691323553) (lf 8265123229802647207990) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 1130522263792844822) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211577) (lf 7674611227969055965204) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3457393) (lf 8560262117887677497380) (lf 10000343173)) (node (lf 1368103) (lf 9150395803058917769260) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 8855419045659984740416) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564976683) (lf 1130531063107223622) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10403111059) (lf 963886874261880843) (lf 8560226109981379395658) (lf 10403111059)) (node (lf 7449485359) (lf 1116987273641803820) (lf 7449485359) (lf 7449485359)) (node (lf 121510330671253) (lf 119861129461846) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056371) (lf 8560009900915381501960) (lf 2056371) (lf 2056371))) (node (node (lf 5972893717) (lf 7527136356769936703512) (lf 5972893717) (lf 5972893717)) (node (lf 4362526745) (lf 126455917625396) (lf 4362526745) (lf 4362526745)) (node (lf 136903762026649) (lf 1130525561388253192) (lf 136903762026649) (lf 136903762026649)) (node (lf 3211535) (lf 6125039685380314759180) (lf 3211535) (lf 3211535))) (node (node (lf 2080595991) (lf 8855247889082935050268) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 12214681654) (lf 15235342531) (lf 15235342531)) (node (lf 1013431976714698912) (lf 1130534358689366042) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342661) (lf 7969930269934786052116) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10201669764) (lf 3391869) (lf 8560262118987189125158) (lf 10201669764)) (node (lf 15637815461) (lf 981879282807029804) (lf 15637815461) (lf 15637815461)) (node (lf 8707854107422429315212) (lf 9150539935839179931724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175177933) (lf 1130534362850115672) (lf 16175177933) (lf 16175177933))) (node (node (lf 99516339626131) (lf 6641530511643681980440) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333661712) (lf 100067638165556) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 103367511432038939215151126) (lf 8855473103149164445786) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130775) (lf 8781505937789120135176) (lf 16712130775) (lf 16712130775))) (node (node (lf 972865490711134356) (lf 8265096191712208519192) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 94905178124558541550665754) (lf 12214288438) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 1130514566540247052) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 8560081960708442816524) (lf 3391773) (lf 3391773))) (node (node (lf 87046201075363972919820304) (lf 981870486714007580) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 6912925767) (lf 981896874993221690) (lf 6912925767) (lf 6912925767)) (node (lf 129757943185604) (lf 1130507971080994852) (lf 129757943185604) (lf 129757943185604)) (node (lf 3375437) (lf 8781397859094644441110) (lf 3375437) (lf 3375437)))) (node (node (node (lf 112711552966797) (lf 10200743947) (lf 7305793463174249873470) (lf 112711552966797)) (node (lf 90068884532267569981440010) (lf 7822338316140471222316) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62128917192781) (lf 1117004865827848268) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 5903624711100845686792) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230218758660702340) (lf 9150359763266782461976) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 8855301945472603127860) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 1117019159479009382) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1007675) (lf 8781587002582412951560) (lf 1007675) (lf 1007675))) (node (node (lf 10470252690) (lf 8855446045267516456984) (lf 10470252690) (lf 10470252690)) (node (lf 96111964126363120197550110) (lf 8855355989767643299894) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 1130512368053829652) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 8191029990041315360788) (lf 3227943) (lf 3227943))) (node (node (lf 6644097059) (lf 8486421093999130017820) (lf 6644097059) (lf 6644097059)) (node (lf 7047012361) (lf 126450951569466) (lf 7047012361) (lf 7047012361)) (node (lf 108203214755541699262988326) (lf 1130534359494672422) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3359067) (lf 8560262110191096102934) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 548869) (lf 3539291) (lf 8781505947684724785178) (lf 548869)) (node (lf 11476983971) (lf 116558702215196) (lf 11476983971) (lf 11476983971)) (node (lf 5973254153) (lf 868410) (lf 5973254153) (lf 5973254153)) (node (lf 131407143526567) (lf 1130517867088445482) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828892453707908) (lf 10469212171) (lf 8191246185913173721150) (lf 918828892453707908)) (node (lf 1400994) (lf 9150503889449974857772) (lf 1400994) (lf 1400994)) (node (lf 16175079633) (lf 8043744303011894837332) (lf 16175079633) (lf 16175079633)) (node (lf 13577312604388730732592) (lf 7010429355525432049672) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 47832447000599) (lf 7822230218754297856024) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557072917) (lf 8486421107193269551156) (lf 3557072917) (lf 3557072917)) (node (lf 5973401685) (lf 1117024657037197418) (lf 5973401685) (lf 5973401685)) (node (lf 1711434936395595836) (lf 5682263784414951669772) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 1286173) (lf 126454038577176) (lf 1286173) (lf 1286173)) (node (lf 1573055) (lf 8486457137089800208438) (lf 1573055) (lf 1573055)) (node (lf 1576312652513853470) (lf 1130534358286712852) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3195179) (lf 8191048004439824875540) (lf 3195179) (lf 3195179)))) (node (node (node (lf 106663500726404) (lf 3441003) (lf 7969759141945038684196) (lf 106663500726404)) (node (lf 12148056227) (lf 6715425585324827770924) (lf 12148056227) (lf 12148056227)) (node (lf 12175328519691929477130) (lf 8855392024062220468288) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 16175145191) (lf 972881980969123902) (lf 16175145191) (lf 16175145191))) (node (node (lf 5436088337) (lf 116553870163979) (lf 8560226106682844512324) (lf 5436088337)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 9150621005030519259220) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 7969669054559328321544) (lf 1007667) (lf 1007667))) (node (node (lf 18143619768341) (lf 819738702179123224) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642742935) (lf 8265123228703135580212) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288921) (lf 1130488177992351752) (lf 6510288921) (lf 6510288921)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))) (node (node (lf 88521223348365) (lf 774704904928591900) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953452704) (lf 119858981978166) (lf 12953452704) (lf 12953452704)) (node (lf 1585320401054597152) (lf 1130494776270176282) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 7453340380972290916390) (lf 13221601413)) (node (lf 12282290339) (lf 7822239236948668891180) (lf 12282290339) (lf 12282290339)) (node (lf 114912724082885) (lf 9150593972437638709312) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133265261609002) (lf 1130534361910591562) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7748434236364146507923) (lf 14630469639) (lf 8781623070961850581072) (lf 7748434236364146507923)) (node (lf 7449468967) (lf 819754092120686644) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573102740) (lf 8855473100950141190230) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 991349) (lf 7231871349203642138632) (lf 991349) (lf 991349))) (node (node (lf 84122774184073) (lf 864774698452910104) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120606745) (lf 131953475846196) (lf 8120606745) (lf 8120606745)) (node (lf 1117015867454570648) (lf 1130484879725854732) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195157) (lf 6272631652368769122316) (lf 3195157) (lf 3195157))) (node (node (lf 6375858207) (lf 7527091322972686172188) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 954868679756480570) (lf 5704884293) (lf 5704884293)) (node (lf 1892579) (lf 1130507970812559392) (lf 1892579) (lf 1892579)) (node (lf 3342663) (lf 8560289130689348747284) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1155085) (lf 3539325) (lf 7674701312056231444522) (lf 1155085)) (node (lf 127554490237064) (lf 1116987273641410604) (lf 127554490237064) (lf 127554490237064)) (node (lf 1958097) (lf 8265123241897275113548) (lf 1958097) (lf 1958097)) (node (lf 1957999) (lf 5682227753418909384712) (lf 1957999) (lf 1957999))) (node (node (lf 117108525703317) (lf 8043483061248158040088) (lf 117108525703317) (lf 117108525703317)) (node (lf 131954281685164) (lf 1035926877187293236) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804653084887) (lf 14630600794) (lf 135804653084887) (lf 135804653084887)) (node (lf 1117028512710705334) (lf 8191237149027105013768) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 32437673631771) (lf 8265105198911463276568) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124077) (lf 8265006136212335362102) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 1130525561656688652) (lf 15101305051) (lf 15101305051)) (node (lf 3211553) (lf 7969885229540465754124) (lf 3211553) (lf 3211553))) (node (node (lf 123708011454621) (lf 10469457948) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503909063) (lf 1008922871206674490) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 1130534359360454692) (lf 1892455) (lf 1892455)) (node (lf 3178833) (lf 8781505945485701529622) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 8191147090228696973344) (lf 286731)) (node (lf 15235113123) (lf 9150566931048665137180) (lf 15235113123) (lf 15235113123)) (node (lf 7047094281) (lf 7896125303430559924288) (lf 7047094281) (lf 7047094281)) (node (lf 135805189808295) (lf 1130534359763107882) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 385041) (lf 11543085063) (lf 7969930293024530235454) (lf 385041)) (node (lf 26941055131661) (lf 954857686116761644) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839167571) (lf 9150548947436481200212) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856689) (lf 7674512142180183867400) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 84023517546408279848181766) (lf 8486313005409049673752) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12148162708) (lf 112162266251316) (lf 12148162708) (lf 12148162708)) (node (lf 66526963769431) (lf 137999045009434) (lf 66526963769431) (lf 66526963769431)) (node (lf 16779149532) (lf 6272559594774731063308) (lf 16779149532) (lf 16779149532))) (node (node (lf 15944730714125) (lf 9150666008041444212760) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592317) (lf 116560447045686) (lf 4362592317) (lf 4362592317)) (node (lf 15101321431) (lf 1130494776001740822) (lf 15101321431) (lf 15101321431)) (node (lf 3244337) (lf 7674566191972782178324) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 7674701308757696561188) (lf 2483101701)) (node (lf 12148056197) (lf 7822230229749414133804) (lf 12148056197) (lf 12148056197)) (node (lf 120410282221763) (lf 8486466149786613104704) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175145191) (lf 1130534361105285182) (lf 16175145191) (lf 16175145191))) (node (node (lf 1812111379) (lf 1008911876090232839) (lf 8560226107782356140102) (lf 1812111379)) (node (lf 1062946280693907620) (lf 9150593961442522431532) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486509076) (lf 14227947604) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 111830139851395718072385586) (lf 7674539163777948139528) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2214797335) (lf 864774695634288664) (lf 2214797335) (lf 2214797335)) (node (lf 1107989974220161174) (lf 119858847760436) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 1130496974085505032) (lf 136903762043093) (lf 136903762043093)) (node (lf 3260681) (lf 7969669056758351577100) (lf 3260681) (lf 3260681))) (node (node (lf 990879889489084556) (lf 6715425576528734748700) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033746499) (lf 9150593966940080570422) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 1130511268944838682) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 7674737328758622568468) (lf 3522875) (lf 3522875)))) (node (node (node (lf 73735) (lf 3424633) (lf 8781505954281794551846) (lf 73735)) (node (lf 11879637157) (lf 8855256905078282829868) (lf 11879637157) (lf 11879637157)) (node (lf 130306155323589) (lf 1080969471202246720) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584194667) (lf 1044949470611832912) (lf 7584194667) (lf 7584194667))) (node (node (lf 46732801155093) (lf 15435874311) (lf 8781695136252470034526) (lf 46732801155093)) (node (lf 62126769446957) (lf 7896026217641687826484) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 9150666042126304673878) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7674611221371986198536) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280507017) (lf 7896125281440327368728) (lf 119307280507017) (lf 119307280507017)) (node (lf 1405189058732654616) (lf 963870381587251254) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 50033349713947) (lf 1130493675819008012) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 7231871351402665394188) (lf 3227927) (lf 3227927))) (node (node (lf 35736342732825) (lf 819740901202378780) (lf 35736342732825) (lf 35736342732825)) (node (lf 14295802051) (lf 1035933474257109050) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 936836691275677728) (lf 15504007331) (lf 15504007331)) (node (lf 3490121) (lf 7305631311597431685142) (lf 3490121) (lf 3490121)))) (node (node (node (lf 80999653353768227677749252) (lf 83566776221707) (lf 8781541985277836836906) (lf 80999653353768227677749252)) (node (lf 32438747504683) (lf 7896071249239915102252) (lf 32438747504683) (lf 32438747504683)) (node (lf 1827015) (lf 8855446073854818779212) (lf 1827015) (lf 1827015)) (node (lf 1648378493627318318) (lf 7305541231908302716936) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 99516339626117) (lf 6641602569237720039448) (lf 99516339626117) (lf 99516339626117)) (node (lf 3959873587) (lf 7527136372163099492404) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 9150621011627589025888) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712122600) (lf 8191246156226359771144) (lf 16712122600) (lf 16712122600))) (node (node (lf 50031738740763) (lf 9150548914451132366872) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575901) (lf 9150449851752004452406) (lf 4362575901) (lf 4362575901)) (node (lf 15101305045) (lf 1130488178797658132) (lf 15101305045) (lf 15101305045)) (node (lf 3195173) (lf 8781587004781436207116) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453062808) (lf 8265006121918684200988) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7047012421) (lf 14362001466) (lf 7047012421) (lf 7047012421)) (node (lf 61029808365639) (lf 1130511269750145062) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424597) (lf 8560172038198548529174) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 8781505950983259668512) (lf 548899)) (node (lf 1315079681447600162) (lf 1035913683316555804) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 12101532535097922191368) (lf 918839884214009920) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 9076843046387410583718) (lf 1130517867491098672) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 954862082686615563) (lf 8560289153779092930622) (lf 1140957193)) (node (lf 26941055082509) (lf 8043744281021662281772) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 119860995244116) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 5682272789415183171592) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118209782161559) (lf 98966247473176) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228309031) (lf 8855392017465150701620) (lf 4228309031) (lf 4228309031)) (node (lf 66526426882073) (lf 138001460928574) (lf 66526426882073) (lf 66526426882073)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 33537319477261) (lf 6715389547731715719196) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738356162593) (lf 8855401025763917086774) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690018385) (lf 1130512368188047382) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522869) (lf 7305658332095684329492) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630618117) (lf 3375473) (lf 7969930278730879074340) (lf 4630618117)) (node (lf 12148121765) (lf 8486313016404165951532) (lf 12148121765) (lf 12148121765)) (node (lf 44535388921925) (lf 117660629778496) (lf 44535388921925) (lf 44535388921925)) (node (lf 2040041) (lf 1130514570432561222) (lf 2040041) (lf 2040041))) (node (node (lf 10403094675) (lf 963882476215304203) (lf 8560289158177139441734) (lf 10403094675)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 121510599237829) (lf 981902373625217110) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023603) (lf 7305631303900850290696) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 1080947480969297944) (lf 18143619751945) (lf 18143619751945)) (node (lf 4362526773) (lf 123157382692916) (lf 4362526773) (lf 4362526773)) (node (lf 136903762043033) (lf 1130514566271811592) (lf 136903762043033) (lf 136903762043033)) (node (lf 3244301) (lf 7674539165976971395084) (lf 3244301) (lf 3244301))) (node (node (lf 2214846487) (lf 7822230220953321111580) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 126456051843126) (lf 15235326147) (lf 15235326147)) (node (lf 123709622460577) (lf 1130522264061280282) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309887) (lf 7674755343157132083220) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1122313) (lf 3187075) (lf 8191246172719034187814) (lf 1122313)) (node (lf 15637815463) (lf 918828887084318764) (lf 15637815463) (lf 15637815463)) (node (lf 8117504253868195217548) (lf 131954281152576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584194605) (lf 1130534362313244752) (lf 7584194605) (lf 7584194605))) (node (node (lf 86321931657363) (lf 868363) (lf 86321931657363) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 819754095341912116) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232641372183) (lf 1008926170412744794) (lf 52232641372183) (lf 52232641372183)) (node (lf 7986798647) (lf 7969849198544423469064) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307817394313) (lf 9150503878454858579992) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576050203) (lf 100062672142390) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696388194831515674) (lf 1130507969470382092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 7969759128750899150860) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 864776894657544220) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295801989) (lf 12885426234) (lf 14295801989) (lf 14295801989)) (node (lf 15906709701) (lf 1130494776941264932) (lf 15906709701) (lf 15906709701)) (node (lf 3260747) (lf 7453232285785140805654) (lf 3260747) (lf 3260747)))) (node (node (node (lf 95118293049477) (lf 981868287690473483) (lf 8191210149419573297200) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8855301941074556616748) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 8855473095452583051340) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 8559919828922833928200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6641530511650192507012) (lf 7895981166252251250712) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282388643) (lf 8265006135112823734324) (lf 12282388643) (lf 12282388643)) (node (lf 135804116066455) (lf 131956428636256) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056315) (lf 7969930263337716285448) (lf 2056315) (lf 2056315))) (node (node (lf 85232590957988797898440714) (lf 8855419023669752184856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 95507501207548606221221916) (lf 8265060179407863906358) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 14832803997) (lf 1130496974890811412) (lf 14832803997) (lf 14832803997)) (node (lf 3326245) (lf 7305586274501646270484) (lf 3326245) (lf 3326245))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 2617548835) (lf 2617548835)) (node (lf 5436399625) (lf 1117012562409111610) (lf 5436399625) (lf 5436399625)) (node (lf 61029808136231) (lf 1130522264866586662) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 7674755344256643710998) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 8560181050895361425440) (lf 1597573)) (node (lf 11611185315) (lf 10469851164) (lf 11611185315) (lf 11611185315)) (node (lf 58829979623499) (lf 7896161332227578953792) (lf 58829979623499) (lf 58829979623499)) (node (lf 66528037642343) (lf 1130534360165761072) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2214731785) (lf 12080021515) (lf 8191246189211708604484) (lf 2214731785)) (node (lf 90673421238057828838834188) (lf 8265123224305089069100) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14430134467) (lf 9150593983432754987092) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 7231799291609604079624) (lf 974965) (lf 974965))) (node (node (lf 963870386017198226) (lf 7822239225953552613400) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 34638307581975) (lf 8486466143189543338036) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901717) (lf 1130480481410842632) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 8191020978444014092300) (lf 3318163) (lf 3318163))) (node (node (lf 88521223397525) (lf 7822194192156302082076) (lf 88521223397525) (lf 88521223397525)) (node (lf 106115624206496) (lf 8486484158687564480566) (lf 106115624206496) (lf 106115624206496)) (node (lf 1585320401457315920) (lf 1130525562327777302) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3227961) (lf 7969759133148945661972) (lf 3227961) (lf 3227961)))) (node (node (node (lf 11074084997) (lf 3482023) (lf 8781623046772594769956) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 98967589650476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12249124497688531386436) (lf 9150566950839874437184) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 61030076801099) (lf 1130534361642156102) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 12013723795) (lf 14227767307) (lf 8781587038866296668234) (lf 12013723795)) (node (lf 3154468903) (lf 11543593004) (lf 3154468903) (lf 3154468903)) (node (lf 990910679573217476) (lf 1008923971389489238) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1859795) (lf 7231862342004387381256) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 7822284261949826400280) (lf 2214797321) (lf 2214797321)) (node (lf 8120705079) (lf 1080962874132480052) (lf 8120705079) (lf 8120705079)) (node (lf 136904298930329) (lf 1130531058946473992) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244303) (lf 7305631306099873546252) (lf 3244303) (lf 3244303))) (node (node (lf 4228112411) (lf 9150395794262824747036) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 9150666024534118629430) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976446263456) (lf 1130493677161185312) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211591) (lf 8560226080294565445652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 106507) (lf 3416479) (lf 8560289140584953397286) (lf 106507)) (node (lf 15637717129) (lf 1008900880973905964) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898083468) (lf 116561923440716) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175177901) (lf 1130534363252768862) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 702645108646051864) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460909) (lf 864790088797077556) (lf 12953460909) (lf 12953460909)) (node (lf 103367511405016791359471638) (lf 9150621008329054142554) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743))) (node (node (lf 972861642219094152) (lf 954846691000483864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550600218) (lf 7527136373262611120182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029675210) (lf 936825696159399948) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440925) (lf 7674701295563557027852) (lf 3440925) (lf 3440925))) (node (node (lf 87046201075363972919787536) (lf 1035913683047759900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027736550504384708614) (lf 1008918473160097850) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 129757943185572) (lf 1130512369127571492) (lf 129757943185572) (lf 129757943185572)) (node (lf 3391821) (lf 7305676347593705472022) (lf 3391821) (lf 3391821)))) (node (node (node (lf 94568470126724) (lf 774704900767711243) (lf 7674728344649111994430) (lf 94568470126724)) (node (lf 11544125602) (lf 8043699245025388494892) (lf 11544125602) (lf 11544125602)) (node (lf 7584096337) (lf 13691076684) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 6051198663690790535176) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230220957683957892) (lf 94568200896536) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 9150449850652492824628) (lf 3557187621) (lf 3557187621)) (node (lf 9076770979996205891734) (lf 15435907174) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056411) (lf 8560262102494514708488) (lf 2056411) (lf 2056411))) (node (node (lf 119857237680274) (lf 9150593950447406153752) (lf 119857237680274) (lf 119857237680274)) (node (lf 11732417495893935505438) (lf 9150503894947532996662) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690034775) (lf 1130514567077117972) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 8559964871516177481748) (lf 3260711) (lf 3260711))) (node (node (lf 11208532131) (lf 9150503880653881835548) (lf 11208532131) (lf 11208532131)) (node (lf 5973352517) (lf 1080990361923141690) (lf 5973352517) (lf 5973352517)) (node (lf 128108608643271) (lf 1130500274902138922) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 8781623039076013375510) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p37997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ec02c51c18716464c02291bb1baa094435e86b1232a0cc288cc2d3223208fa8dfc8570ef146ee0e4919300160aa439351ab90b21d5a8c9c38700160b7c390c70901170ac415a8201050d002e1418e0f235646f470f8721051e35ac1458de7008a01fc0d38d87034236f404581870015022e0228125027601746a0400b8e420a0c70791ab237a387c1478d6b0516379c022807f034e361c15b8063015e022c0058da100a206f48dc918782121d3c72ec71912eb1cfc04a400b81161c841418e0f235646f470f828f1ad60a2c6f3804500fe020c00584491c8e153472f84651cae25d42748e5d07e613cc71f49758dfe164c0f38386889311a422584491c7e38d41f58e568017387c1478d6b034e361c05782b700c6002c72384691c7e01542358e5f038205cc04a875702ef216439e400b9c3e0a3c6b581a71b0e02bc21a82b700c61c2437f91930d32002c8c38e5f23761f5c38d875902ee09cc4ba8ce303c60b3c61d51bb80c6108c1d791b788de38fa005c1730eae1d6438a871b0e7a1f5c04a800b0845464e21a846508a2397c71a81c1236d022e8d591bd1c3e1c841418e0f2326391c0548e5708ca397c045854d237636828dec39d070d46ee38486ff1c3e0a2c16880a11bce350412f814b0d2e25da8c9c38723560e7470f84612325022e2be808d01161c841418e0f00c61aec358810322d646e4084874d0e2a1d5c0b8817304e6153472384691c7e140c26b8ccca3730c541c551b7875a05cc211875910621f5a8dac76503b546b605291b0a3570a0c707838b23560c9c6fe82bf03f6014c18a8dd5230a018c8d69191812a46443a151b3870e0e348d8c1d9012a46be8c08764a35b46ac6ea870b0132027c6b58d410076462c03f81ad028e01728d5c38b062a37548c286bd0d623684028812f06620e1c1c683a722d604243a587110eca46ac0ec809f04aa35028d5c187235245d46de51a98dfe06028d3c7110e5201628d2c0b50235468e08491a1847e467e3a888310efd4676050919b821201643a588570e5146663b388590e8d465e01d9195829601728c9c0a91cad45ae05580b122d5464611f918f8e3e1e02412c85f104946363c080950e3e1d0a8c5c6ff2305461637f81b5036e46128c4c1fb047d461e37f81c5038246166d08dbd230702f40c2518190ae1cea8bfc2d322fb1e2c8bdc7110e760252390c721071545e612e83a6a2eb061c0c4818b1b0e35ac8b8c04300fd2ade71f84691c8d1c8639086b1153b18dc3774a97897603f241ec6830e471c8c41e4721956e2b1439086cf22e11c9e1d383868e431c8431a8ac28e43187454b85050dda213c390883b10961c9c55f864f0d0211fc5588a9d22e318ac55c4a9d903a2afc2e285f907ba0fdc1f58a9d1a8238d429a91678082017255bc7090d72177c55b8e610e12188c31291710d2a459c55a51718e1245c46a0825b22ce1a5c55a51719cc20ff48b7c4631c7d2ade35c87090bbe459c55b8e610e12188456086950d2e118c12d8e3f07fa35028b3c6b90d62092c3094a97a2ce2a5c562516ba2da36f254bd16b22de39742959171022645b46de870b0dfe1aec289851f152e296c545816d0982039c4d051718a2623da8b7c6bb0d62045c08c91711c7e13e48b7846b1c8d45be72e917522dd45de23b8454a2eb14ac47d841f0a3e0fb447988f507a238d28b9c231061945be37f916ea2e345b46de8e5d0dfe11a42798e471cbe15348b7c52b11f145b637f8184a2d745a472e86bb0d620c9c6d086eb1cc245ac27f8e3f099e2a728b5c7090d7218148b583b104a6178a8b5c6bb0d620fa423784fca2d31af43588330a2cf1ac437851658e12458e17291618d2e457e233869ca2bb149423f8625224d456e2ba84bea2b314bc37851578412082c36247258e4a21528aac1d10b41454e08b8330a2a31b3c31186ec833305b40cc514f909a1e4e42f8792a29b1b541ee84daa27f0bc418745a38e0e168c89f885ca2971b7c37851498406009a8a3c6dd0a6e1bc28a2c0f309811e664348798a287167c8a0c7ed227f217c409513d892a14c489dc57701ce130289cc491095544de3af87ef90a21fba316c62d226b1b6c37751338fd61ff643487fca263079c2e0512f89b644b63f587f790d21fda3cac8510f29137636c8511020e1372895c6b921e944a62ba866107a21152893c6ed0b3e449642788511029448e3648507091e12a2890c01b00460f6288fc201050144762b781eca237446c77b83f51dd9446e88b8efb07f23baa88cc77910ae1e2a88bc40b07e63bc288ac15100b9444e3e1820590621d42101c203040a1b12888c14b03d5443e2398694a21b1acc35f84fca217052c0f6510982ae0172883c465220144160a985489013215c4045103816a03e2280c57108bd13ee28086b509f5440669b854d1a7943fe11885e4a1fb118c27d50fb893e128436190f9861a43de11d8227004d43d62bc870ea1e71bec20f86510aa21c1c3fe90f190d2216a877c7070f1220fc43150ed8cca43ae2b8870ea1d31bec20f8556a1cf03140bf50e58932126c0134b3fa1ca194c1188b3ea1cb08b41188a3aa1c7195c1678686a1c3081c12650df8df615fc2498550a1bb143423c90d0a1b7195421f50d98a26149461650d78a2614945c950d5986a143462346ed8d8e1bb2869c47b08fe31c2868c3dd0825) (ReplayFast.packedGroup 6 0x4cc08451f5885637ac005879123e237fc0fd8d9323c602341638053007647d418d91c7047e36ac3bf80b10e361d44084812500b947d635e86b106620e9c1c251f3875e135c1ef51e3885637ac005879123e237fc0fd91e3058e014c37f86bd0d721ac41c58315066208fc8c5877d1b561c6439f80950382386c237846b0c36384c70a85f70c822ff40b78cdaa3e31af43588283054e0e1c1c58287003a0cc41d3919504c5478e03080631b5637fc8ecd16d23af008414351d580a608fc8c481f5050e37fa8b4d1c71b891e461c5842b00161e4470b8deb0e420a0c6ff81fb058e014c18a823f0ef61c543e986bd0d6245a419851d19c2a11a47095169a31636ac39082831bfe355402f84651c362a6623084631c2a384c32083af0a9a10a24a9c4651c351e466f58721050637fc0fd82c700a60c5411f877d0e321cfc6aa805f013a02548b4918b1b56070470d805f0ef61c543e9846b08de3854709864108720ebc212442b80161c2c384842b0e4247543c8838707160c9c1d38a991aaa364c8eb81c52352067c70d81e31af211940958e1708d6385422d86410872254a54cc3a7071a0234161806315320a3c169878b0f1a1c4438a87850e6a474423291db2352067c230818700de001401982790c8235fa8e8c7090d322b0c33e867b1b36394c0de82531b6a378c8d4818723c52a661d387091a9206f40e28d4b1ace46a40cf846503c6351c34c8d63025619f44c8479180164754161806308561c841418727070e0e2c1c68315064e47448ec8d490f220a2c6a7825123ce347a3c8cd4900a20b0c03186bb0d621e446b184651ace11842318d5d1ab6140c32084d7153147661c691d8a3a335546c982c300c647c4698825123a2376c8b691a9033e02ac8ce8d78a3e301440158097026646028e8c25123a2445601e9114a3b3018c147809b23b147be2348e3aa3ab10ac3908283001637fc6a991d50136017c15e838707160e3418a83271b2247648f382971a5e09446ec51d588561c841418d531bfe002c3858709070e0e2c19387271b2247540e291a9033e382c0f18d7708ca04ac34c8e0708d619f422d8e05087225528f6c74f021147ae05580b122da36a28f4c0b1230d479e02880a10266025439d873f0e221c64394874f23cb016400181088f2302a43c842d985b202528f1c09b006a478603782d30e6a477e42c878ca3bb21243a75107814a0e6c8bf482b8e9e1d36424873e885710ac8c2800b070e0e2c1c683a7064e471c3a6828910551e4604a867d05b31d0c16c871f8e3e1e42415c7090dfe441c046809323aa475c169878b0e2220ac8ed846508de11ac34c91dd037a366c6cc867d0c82300c0b78ce2a3bb36d46d98db10cfa190433582530bd236ea8edd1db1b7207146c451db837a07046cf51078e121bfc8838dab1bfe476c234846308de385434c8e171c3619042a68ce30cf2094c70e51db9c2609441298d3107fa3872883d1d323b2441c231825122d5441e05087090dfe0944129824b1a4e34d48b586971a7e1184883867b0bd233728ecc2bd05a645fc3c5800900a201543888d911b2e1e1423482790c8236628e9c06100c636a28b5c0a9014234e23a6c1ff008a1c2435e86bb0d72020c8e480c7004e094c1e685dc8857461400587090d7a0abc8b5838707160e3418a8327061a0e9c8e391c90e9a10ac51f83070d7a1aec0638d791ada35bc15e81bd00c20144058917f015202848ce86bb0d72348c6c0803b08c2118c041802708a20f0a215cda523a610aa3a6c74d23a6475414591d79b5606f46c951d59b5206f46c851d39b1a06f46d2474d8e120abc1d391c90d7a0c341c691d10e9a3694215c061085547466d58ddb1b2635e4058919ca393069c8b8519d80a20c1c095834b02121d2c3cd474d851636a46c8805101621d3403f8029008600ec6bb919d1a5d1d360d381e31aee0c1c095891688571c2415786bd0d76376c6c68da51bb2014405891c9010601fc21a81a7018e35cc013812b075210ac0848de10e9a190438a91cf8fa610928e4c0510052010c01d8d731a564676095919c8e97215c3a5518180b202548c08728a327135c088475990621d628b5c2470715002e384800b2326468c8b582af230b081c143516b801647248d191bd1baa46148c98de7062a0c9c6d08051025e45ac084874b0e221ca412a8d41005e027c02c51a3a326379c6fe81f700a6002c14491a3011a024c8c28dd5237a387c1c58387239b0c541c69118a347002c8d191c51c3d472616f8384a38b0b7c1c351a3a326379c6fe81f700160a2438486bd0d761ac416582b9055e0a1c00e802122da36f403091c1014a02a40508dd51cae3504232910907160cc423191a309f204728e0c2b900a602548bf873f071a1c641c2877d062a08fa8ddd189071a0c541c251a380a604940a58da122d60c6c0de91a2a32747140929193237637548e38dbd07160c548e08d41009e002c1548e1f054e383c15b91c90e221d2c3bc91891bfa0c9c6d0916b239706f408451c9a326002c1548e1f2382350405082a71c1e0adc144878b05a60e341c351c5870e464c8dd8dd5238e36f41c5831500160aa470f91c11a82028402782a71c1e0adc0318289071a4714388877922fe46240de8dfd064e36828e3c1a123514716050804f0e521e2c169838d03d6069c6c391c3805a)) (q (ReplayFast.packedGroup 6 0x4622905c8490ef948266c88d771a5e481e0948108a40b028404d8d1ea3ff0a5c1478dd8a3771da4396c8490e590a9e02982a6a32f014404a882b022145f60548094a1e321a43d24e3d8bd617dc71e47858b6e07ca393c31b17651c5605280a11a511c460fd805304f21e143c387110e2a1e2c3bd91bb05a517ce0db81bd1b450226044842b05210b560c3817285a30a2c6a742a7805a0162148c6bd0d620a36198838a811310ac153808884f737cc2fb8e3681130b448c5800b01120af4215870923a61c9c146829105aa37cc23489530be609ec33490f10cdd38ce42c87348cdf1bfc6748c0904e605bc16bd17d05ad09ee21580890be6002c2348df10bd237ec337827a8be702a42f9427b801610ac37f846912a6022415e87091c660b5c3c5871104f6338c878c4610d3138ce2348df10516375c12f84611a5a1c661fb8df48cdf19f42f9c4611be90b56005842b23160b4414682910e4e474c04482bd00a617ac16a846908de19bc7228e43051607046f0825f1a6e028404a873f0bdf1c643be91b923110b5600585f703f6014c04482bd1c6e17bc2f982790f0a1e1c38887150f161dec8c48315070a0e3416a867d0fa3118471c45f3801617dc334846101121c2437f86991c7233a460480a902de47022f7c00b0bee17ac71e8089057a1c241458ddf04be118434c8e3922d619f42f78273181117be0fd80530dfe338c601920702de1c4404a878b0e7e0b6c38c838d0efa0e1418a91888523369c6d985f708d236c2146c72723160b44044842b00161c24320828d1b4e17dc6d8829108c61a6468442918cfa118c6da428d80161c9c320918b23a60b4404482bd08560a347198df908de254c6f885e9075e37ec2f782910cee17cc16b878b0e221f4413d84288be702a42328df48bdf19047198df908de37c42f985ef1a221904902854f21e20d4c6034d19a3ea442a13dc73b0f0a09e413d81f902de375c04a825f014234b2146c00b0e4e190416880890bea17c42fb919723fe0a4414692050a9e3464878c6f710860d646034d199a3211bc68e48438d5e1c1c8788842a40f1cec3c2809502de09f2902c6ff19cd480e71c846f1c9947fe32091cf8e122ffc55f519780161c9c3208e338dfe1534673486190c21c1a393d18b23a60b440058089057a10ac37f8de91b52014c2fb8e0308d211bc7198e051c1607042a680950e761cf439f87110e2a1c643c587570fa61df43939197047e0c541c2838d05b619a46735197851217dc70184691c0a004c00b81f702e6108c6ec818700da354c550c04500fd1c9e02982bd012a1cf438a87d30e761c443c591c105ae005c334842885a3462c0058089057a10ac550846905a20a9c6f48da91c0a0194719805308de382c0e08727012a45fc39f838d0e320e143be8315048538ce05280a10136370c69791971aa51c9e2378e0b03820194029918b05121c9c04a80a1013634bc6a988c5a3ea3372393c0530e7e1c643be91b904850a9e14182a70e4200ec02e814b0e4d0b46550846f2316002c04482bd08560b4433786411c66369c4628df89c67018c02981fb0e3609e43bd88d390b21e1a462c00b0856022455082d10cde19041368063057a1c2437f86b90d6207042a688c519b62a8c3098631055e08a4672825f1652234c1a2917e91a7118c8b5466f80c611bc234918b1b6637cc72181c103f6470405280a10136373469b91971ab919ae01d805c85a3018c237846923160af4144828b051e19ac33e82d10cde36cc6f98e4303822336029918d0e351d363a6877c8cdf1bfc32088cd0cde014c90188c48cdf190433787190efa1c6c2318df4905f079c1d3466f905e19ba466c0631ace37946fc8e4d008a014c041871b086a11443bd8e330e2a0eb48e7466b88de462c15e91ff0c8219ac41787190efa23346fc80530e35233638486ff11a61a5c31788cd240a336a469c6ff11a6338c902c71b240715346d351ff80c611bc234918b057a36cc6f98e4300a61c6c0e0877d0e321cfc04a80a923c7118c7204aa188561ae4358861b154247fc8f152018c6a1a5a8ffcc0104e633fa8f1c709154209b45ff842b0d621ae430d8ab8954310ac4a9800b01120af455082a71bd2380c69780a107ee478c70351fd8e76215c39951fb88a247e6023808297ff08b415742a785060a9c3904aa195420a1c1c3801d00ba052c1d34aa18856254c35886b90c36462c0058089057a1c248e98de91b5247d45508bff0d2e097c1578dd903ee09043bc87110f1633746a9809b052e0b5a66ec03b00fd2a8615e87090dfe19ec706825f055e37640fb82410efa1c6439f8c011436059c0b6809505a22a825ffc6ff19ba2ffc0b68a18a3eb1c2c8f8805d0296051c0d651f18e1600ec01e81b0a3c7462c6d491d307160c5423282431c161df40e08e5c854f0a0c1538262a3ab21243e051959c1a1bac7044a998f02203c3e2495380a601546f8479183ea0a1a38dc1fb04810226215800b1bd61e448f180890e3647c46ff91f50076254c70b80a7232a37124a9d18b1b5647543bd87151532254a8eac2c723a947d66f591f11bfe462c6d58089058e34c40518e1708ca386c54c87150ef647568dc91d495331f4c54c471ba3c602343c8800b085637ac16380531b2647c46ff81fb23ea34c404f8dc5238e0c6c6d5823f01621dfc38d875123ef) (q (ReplayFast.packedGroup 6 0x36aa8b2c1e90b8144e60e483a28e3b203c38e4d6f8e0e213442f885c9a1f006c01d81b303051c9639287f28fff217c3ff484f90a2213a3f6c74301291e466d6918b1b291e366c4921b1ad91c4642f87ec827b039418740d381a60bfc388813d23161e446ca878d1b8e06dc0288e110dfe061401082871c020adc03191068f1b1e443c6918b0dfe06148e38021016e0a1c35e86b10e120ac453a832f061e293419b8a388f1b384437f838d074a06140c091c7004202dc0c38d571af6017c04d803300de1cd442c878d05a60adc5ddc2871c011e468c58bbb0f221af4358832e97771af4358832f0f4b0e343d28c068f230e843c84b418cfa300a09ec2ff01a62d0409e8da6968346148e747918f4a2f4209ec2ff0e2208f41d082ff1b561c446d6813d0e2236b435e86b1065a1e923a3c053231208fc3c88da88e230e1c17f80d30e8e36ac5a08da70572014c044838d07160c5423684671b6636d403280a90e220b4c6d4878f050e21240fa877d047d2d068c291928e8f1bfc35e86b10e12462c1c5921b22da06041c3802106620e9c14391c703c6464c15888fb1b2604ac6bc42ff81a60bfc8e28abe85ff301c35e86b90d621c2417f8dad157e0b7c3d2874706591e965de837b18a50bfe8c582ff05be2afa17fcc530d7a1ac41978c0705fe0dec5de42ff8d7a1ac41978c071b2a2d04526822d0dfe2e8468b83630d7a1ac437b830d1bba2b5c18382ff068a0d0c1ae8bbb124e1e94378853d10d214145c487eb22712d0635e86b106360cdc19f8ded049e095c1868b4090b7184c238861681a7034c603435f90921df48c4413d87262f42069c2890d7a1ac40698283027a462c1c5922106620e1c1259229011247ac6ff8673052a45941298dda827b034c1af8125027a46f46d1813f0272349c6b787a3807a017209ec289050636a46d5828b051e36946a58045027a368c1d3839b18a504f68e48d6f027604f469391091b6d0d7e14480d3050636a44c6835f237a36ac1c3828b051e078c6d28aa11a950d7e0698d0f06be1e94434885b06ce1bdc1c383a705ca342432b870681a7034c91387a31b5948a635c87090e8f093c91740d3a44e0c54914918b071636543a3922d01a51d1e18a838b23160c6c6ca40d3a3160c541c58d9500a20a243588ded2466377412881ff04a6093c69982850dde384491181331c02028414780591aae1cac48888591af61d1c05680d3066e0cec6285233a2da1af4109830d062a0e2c14486b1004202dc1428d7b1c020c1c1458afb1c220cfc12b8b418dde2d02916c31507160a2418d83a3074237b412791c7050637746ab82951c0148a618a9227071636b2913c289244e48b49148289231648cc91bc285246b00848b6523386323642916d22706f248b2918c1f505090d7e1b386f706be0de4913836105de48b691687a3a3161e8a916c28924530a0c6d45227a44e48a41bc8bbd245a36941458dab0d7a1ae43588709065a48be12b85dea45b0de435e86b1065a093c6d583a10726314a914d22706f6314c91483790742093c915c3171b4d48a635e86b90e120c345a185df0c6e0cec685522786f21af4913837b18a648a41868b430dfe0e8c0c081e306722632914c6ff0d7a1ac41d083a304ba1bbc0c281811a1602dc0f1830f131a0d1c5a15227a3160de43d1c6bd0d620cbc5de435f86ce1af437b835d06be0bbc176826f16860c3c186921b1b5a489c69387a3070d489e144825b1b560a3c1c38d4b23920e9a912c295051e377412d8e1081a71bfc4888d7b01a6061c0c049118dfe2442911c6ff005600b46ab8d7b122302dc0d181828f47013c1c68911073a368c04f813f06961e8c3d0880f10621cc43bf8059231200bc6d3824f1b4924461448dab051e0a2c6a58da5008a1af41d391c900fe35bc18781e3027624428f5d1eb1aa948868c586bd0d620b2c044838b070e0cc412583a70ce6471c8b2825305a1487609681291ae2471c6a351eba38e0e9a8b5c85b0e0d44066d486411b651f668808d268d1311f420f8e4085b30e2c14191930596022435e86b1062a0cc41c3838d074e11c48c591d30d12254c16c809b01521dc4236846708e645ac6fa8d631b6a39347208e39231200ec04183af0a9a1e0421a880f0fb2108a3b8c4671c0d1a2615b82b91bd10b664a9918b23a61ae435882d30f1e21243b8877d0d12052c90e91891b4e0b6430b825f1bae07e402e9115005235d4183821485b347ac16c521d92a637a47018243047e17b40fb8e0d04be3762344c2d30f1e21243be895323a60b2c134921d048646242f38d2f1c0619cc344921f87ee381a90ec9531b4e11cc8bf81c11bf147ae0e084731bf1464e1658089070e0e341c5831504960c9c339867522ca1a24238847304a609648b5921d05ba1e3c42487170e9e464c15b921ea32701447058e0323d607148c9521f80a211cc238846d00c60b648ed81c522da38ec69e8de51c8602ac0fc802f075e006290ecd9b1b2e0fdc692521b816e45b290cd2192436351c0c48d4aa437064c0c58d6ea43335c46d1818f1a9935ce6b981271b190b66339867505b1485e6e681b71b3117ce2f98d89036a362a8ffcdc3036a06dc6d4918b1b210b468ff82d11aa5485670284691c0547061418287051207d48e0521383f617dc122521180a6462412185f71c05483e04a920d8e9a) (ReplayFast.packedGroup 6 0x4b1639d88570eca1c661fb8e210e3246f42cd8dc8a43f04fc0ec4e5d8586013c6fa8e2503f617dc1c5831504891c667108387237a0e340ee8dc888934adc358869308d21ae430d8075038201841ab82c108923004230871901464b6238cc04f012a1d0441887b507061ac423486b90c3630042308e5d0bee1c6272ec3171be1112622480a3255511266fe82c1009e02543a088310f6a4b1203ac69308d24adc35886bb00ea11248c2929d1c020e2c1c3842b062a0c9c1c691bd1b22140c6e180b109ae48a40b68bee8893397495b80751c5e1a4c2248283243e49ec15e82c7070e0b7c6f5521f8dfe0a1c0128433086a118414182890d6211a435c861b0382018402780950e76215c39992db25aa112c152921ea5b337d42fb8e389c5f002c7174e5d80ea1a4c23492b7038201840278e0f1bd2380416384491cba1df4163838b062a4842965c4611c2d487e385870908be1a6403e92d902da301c6008669181101d6349844900ea461494e8461230a487a224c0a1012e028c95484611c2e0a946b14075a56e0de493d86b10dfe1a4c23486b90c360704030804f0e12025439d88570e6611249658283050e0a24012843308c210d403a816d180e30043348c090d320a9496a92db805601ca03ac4350512013c04a873b10ae1ccc35886b90c361c2403a92d5054a01f434c92d99446287c3348a1aa5ab358c1fb8d5aa5974a741fb92a88893018437f8e0f05060a1c1448025040210cc6f38435089200bc0398d6aa5930e4c1bf52c5862e0e0a0fec0950e86203c419873f10921df48c682430cda07f4190867710854b0604f80a125823732349d2b70a9a391c9628e0505864b240e08061009e1ae435884632596025404f80a11b9a38548de8e2306ae301c969869325a94b46600923b84ae1842349c4631c6e1a4c91d8e450bd23002965d2b70a9a391c9628e0505864b240e0804f0e7e21243a7877d25b2388c1c58315259637cc968842aa5b31d0c40788330e8220c43da8e47058607041ab837f25b20e4c70a52d988c64b4c71b8e4725ae19d4349866d0bd2391296bcc070d721ac496acc0904ae19a43088c00a5a7391c35c86b125a54b162a692c50142025c70a82a51ab94b4e30d827b18014b4619391bd25464a1c6e652cf9c821c2c2de8dcd259b166c5fd52c98a9a390405192b71c8e0704030804f08ea0f6c9628e050586025439f8741109220c43a7877d0f6a4b2494f838b062a4b2c6f9832724d64a8a965c04f23114b262a68e471c821c241ab92c925964a6434c52cb981219f433c8e1504ae3912964c35703820b0c1c1854d258f0c5c6f952c5a56e153472381c100c2013c8c282871be600840fa8201058e378404a802f0e761cfc42b88490e521df402c823f024a0c5408d838b25460c7c71152b788ce4adc726847107ee38ea961c0a1012e3552960d1bd1c294a0e1479282a57f0a2c16c52bd856e479a95cc061257a4ae470552bd80c20a0c8e082df1c354aee2338e4ca5730afc90752b78a9a4adc23684711c6d4ade233854d08da4ad61fb8e40a5670d5c5fc52b19cbe135c6d052af89ae32f2956c4611c994aae2308e56a50b38a4712854d25094aa67058e070a9a118470252a78e8a0252952c35725154a8e6cf854d1b314a8672f854d156d1c5e4248716a537479494d529f9c4238a4234854d1c454a7690a854d1c154a6e70082c31c5d4a6612b8694a52f370c0c48d76a52b04a40855293809e04b4085529181a644046de528f8c8210a28f2c2c123c94a361d985dca51719046034bd785820d5c00a801702f2108413e44d986ae2f5a269c0b10a9a18fc31d81790b120d5426c84d310854a2626b9196a3db04b4058884923d948a60969228a50f04b4920528588c2388a941c39706ae2952940d25f0576380293fc0950e76215c3c5839b05b549f61708282a4f749ec16382c91bd949ee6fe82c51c5d47be8f78e42a4f313542688842a4ef0a1c0fa8240a4eb1bfc702854d19c149ce2fb871aa4e319045f9518da31a0902937c64119cd49b60998752908b217c42286aea4d704cc920473980de1ce43c0526983f60d5c1448276a4b71bfc92d837b17f1499e37f8c40a4c7013c931526586ae0df2931c02f00b1498670782a31bcd230638586b10d76018c0328dc31c0a4854234846109ae140c2de8e070b3623028d3c04f234d497e16082b71c212fb62cd84d717d947961648e0ea3370c647114753809e1d4c4078781047e004c002919a8ea7013c398875323c949763a68242a4b71bfc5d3525990621ed292bcdc3054636fa8d7c095235e077a8d3d1a70e754956708831f1b25494e3d28bd082ef006404a81770e2549463458672a49b49346de42a384020a8a927c4e9023949361ab8e0e8eb706fc030875a8f8f1ee43e342a5854a0a0a3adc37d02e21edc407875aa49747f404a52499bfe0d5c70842a385460a12923d1bb03b1491635c86b110b5490e3968736a48302c40844553892615fc2a9523f80c609da91dc6710d721ac4384923aa47b45b405b81b2a47718442318694a4731c24919c287056548b68c5921b02b11e9e42f87a6a453013c04f81b703b2042490ed1dd0ed135b637f81810e1645b405b81b300ce462c90e8d6d026e362a913c387065d47ae26485931b71473e35e86b106591ce6407873895430aa45505193a37a)))) (q (q (ReplayFast.packedGroup 6 0x18421a8437087238c46ad82a5008e380c9348082a5ab37b49648e2ea5a337a41528d50a59b38bc965c61b259317dc67052c59aae0a9470052b780424ad60a6811ca52f1af43588219865a04820b5c6bd0d6205ac196812282d706fc0308021015602d4143817902e60d5c94b407580ea08640b5809f0142028c9089243237a4ab62328dd0a5570254415810aa423119471251e982ca06d42f98dc7064e0e2a6bac465237a38920b5c21900ea11bc2398d751c42022410c807508de35d4710838b062a11cc7178061009e46f46e481b5027e05ac8c283271c0647a46cb416b80ea11bc6ba82191c4246f46e481b507160c542398e2f08d601840278df1058e05ac04a874d242135d610c807508e611941fb8e250112086403a846507ee38941c5831508e638bc030804f237a37440da813f1aea46141938e071b3647a616191e89aeb0fdc03a8465043238948de8dd1036a11cc717846b00c2013c6fa82c70bee05ac8c681fb1c0d086603a8219014635d493b5285863e19045ab527788ca11bc71c4d7580ea11ac6ba437f9c82395c320837ea487119470b520f88ca37be6b182a51c0d377e70782a51ad535d610c80a3012e028403a846508e634747208e171ac60a9470383570c820dfc05080a31c2e0ff4962437f87b61ae4358837f1be9086603a846b0431353e1cb8bd08433086403a8d751bbe4a946a74ddf9aea375c03a45f5837e01842fa4dd788de11cc71f4d75843235d4952807508ca4ad26bac07507ee347623284731cad086603a846b04311de69218072843301d410c9185236e10768c28d1c84331de403a920f083a08626a7c46f1c6d086603a81bf00c20b24027809505060a1c14481f5040211bc39d88570eda377c0178218883b0b2403081bf009e025439f88490efa0f6c20e8df304f649da20ec061009e02541d7841d152f1cf442c87130e76215c3b6872900c2013c14182870512007401081f50402375c017801900b20854057812505fa0fec1f88d751bee2a5c6f7441d809e17dc14381f5231905ae030804f012a01d415182a505060a1c14481f502d611bc71b873d10b21c4c39d88570e6601840278ddf1ab600bc20e416b80c2013c04a873d10b21c4c39d88570e66353c017921f1be635441d7816aa43f013c0fe4d4f8e7a2164389873b10ae1ccc030804f1bc2353c1d7802b02d705ac037520f9a3a46de2378e029a3b0fdc2328e068ef301d423991b707ee119472b47198e7e21243be873b10ae1ca470791851bfa0de493d804f24c207dc9318287047e04940108315063e046c6d04693863e1d4a33bc2bb058a37aa337c04f1be249dc70145f581620c7c8cb44499cbe0b0c030804f012a1cfc424874f089237e4215838b237a0c5419385f19ba64a1c6cf44498586018402781fb03fb17dc8c6407580ea07f418ec4691c760fdc95641fda56e01d472f8e4303fa027c05080971ba6386c6b391bd1c520a9418e43919bf2397c35c86b11c760dfe30d83218bee2ff20fed2b700ea397c721806102ca013c0fe8e290642382c161837f1bf210ac1c591bd062a0c9c6e9813f23b647a4951437fa56e01d472f83211c160b0c0448061009e46f41c58dd3062a06d4907432180c2013c8c282831bf20a1c1c5838705120b1c0fa8315071a08fc3c08779101e215c3a1878b012a0b4c0da8e1b237a374a0fed2b700ea397c0fe9185063b4a9470541fda56e01d472f8061037e013c16480950e7a21643c38df903fa382c320835703f609f20fec0751bf24adc72f8061037e013c16480950e8220c43da854f1a3a1bdc2248e1b053219dc0fe838306fe301c190831d072218fc42141fd8cee01840df82c906aa0d440fe85f50be2210a14cc2c9012a1cfc424877d0e76215c3c58d1d0dee0b6c16b839105120a140fa8201231a08fc6f285f50be20c7414c884288931cf442c87130e76215c399807500c2013c1528283050e359c14481f50056107696d806f083a05ae0b5801880eb4adc3498075089219bc38c809f01464a1472e842a8e3301d495b8693089219bc38c842b253e0fdc9424719a56e01840e080750d2611243378e2f0586013c04a873f10921d3c2308719243e38941c58e5d062a0c9c94cc13f2482366a90fc46108d21c2c966471988c201840e082c3009e025439d88570eca05b438c8e25070e39741c6921e8e33013c04a873b10ae1d9423487188cdf0704030835708d219bc05080a32556118470b9299014611842348e390142385c2f492c584ae394a94cc6b90d624b42337c2c1009e02543a088310f6a19bc94c837f258a11841c98e16a58b11a438484770d32302433e83f71c254a66160804f012a1d0441887b52592387a337c04f012a1d0c407883308d21c24230866f180e4b14334929918114b16336867525ad19be23084691c7e0fdc72b44498d261124337809f0142028c94292cb1cbb11848de8dd08cdf01d495b84491c5e0b0c34984690382018402780950e7e21243be92c525aa19bc2308e5c8cdf01840e08e2f0586013c04a873f10921df4939870908ee1a6471782c300c2013c6f5867d0cde342296ac0891c414b1695b8061038201d42248e2f0586013c04a873f10921df434984690e16118496a92c5259b0fdc71091bd1b9216f496652c580c20704161804f012a05b496252d9827e077a96ace5d1c71) (q (ReplayFast.packedGroup 6 0x1bfc9248bf884331bfc6744215842a08641aa81bf23d246f46ba92ac86ab086410a918506aa47b48de838b062a0c9c030804f089232dc16180950e7e21243a7927108c61db2938c04f253237428f6c355043208548c2916f80ea38262248a9f1a2738942318e20996f10748b78e568893381c2318e02883b119c2388e3886ab0d5410a838b064e0c5410c918500ea0184027841d0016382465b844908ca11ac7038e410586344a65bc3db0d621aec2be8503196d38261aa821507160c9c10c918500ea01840278d9b1b2211841618d991a27025493792690e7932de37f92ae883b0f6c03086ff0d621aec239846709aa140c7038d9b236e02c426b8cb704ea465a1aac219042a4614030804f06aa135494d841d01291c6671284651c51107639e88590fa6086426a8215230a01d4030841d063a11942358d1d24de390226ac47325750d5610c8215230a01d4030804f1c124a6c04a873d10b21f4c1aa8e0109a33894717846124de388a1aac061009e025403a86ff25661d04418880d043208548c280750dfe1bdc38c8e071a2616242308bf919ce13542688e0506aa0d4431f863b1085382637f84671c4a4acc70345f18dfe38ec7058e5f08d20d5c9388e42863b01d40308e5f1c160c749378e42843308548c28061009e38241bc91bd070e0e2c8f4838d062a0c9c1fb92d90016086426982c3012a1cfc424874f0be211bc3b6cd97250e37222f8c04f0be10866030804f0eda0b0c04a873b0e7e215c42487650e9e49ac10c476d809e1db46e18d9123da1da296cc04f08e611c471d8d971b9204cc2cd9241243b48740ef526f875e4a3a224c4491c15086610c8d8aa36f1bfc5fc4e0987ee38240df92ad08de3882704c3f7042a461496c80750dfe38247008e211c5e11a471ad26f1c45382610a918525b24a6c030804f012a1d04418880d0e7a21643ab83f700ea1bfc71a82d52566134e8db8e0a85ab461403086ff0dee16245fc8ce70b0a13241ab83510b2a166c2cb92151a26134c6e18e091b22053408e81ed01560b5220ed185083a382a96cc215230a01d437f847107ee4b3671092b31c054ab60df81c11c51354603a8a9f8dfe4aca10ac215237a4b6454f81b5255a49da54fd2d9042a2a7c00580611aa24b3496fcdf508c637c2966c38b062a4b7a002c04f0009354696c8215153e002c1c392cd1bea11846f983af1aa20b0c9658de8a59b2a7c10a92cd00154b6610a91bd07ee4b640da927708de372296cc3f708ee085454f800b237a01d438586ff25c637c46e0846f25b14b8e1c5831500c24b7e02782c7012a1cec39f885710921ca43be9257000b04fc02c8005047d495e1c58315237a013c11f918903ee495a6a8c215237a370409f8a9f001601d4030804f012a46cc39e818b10b235443e982a5251e37a296cc5bd1bf2166c66c52cd842a0e2c18a8061009e0b1c2fb925c953f08541c58315070e46f4030804f08e6119c2389277153e37d471c8e3124ba0afc70392cb85be0a0a92ed25d01292a7e10a91bd08e6119c38585bd08e20e1c03a86ff07ee38ec6e4859b17e2335c16f8283153e09cc7015277838206d46e94d11857e46223b6cdc30433166c96c42159a2208547128ded00ea1bfc35c86b108c6119c9668e20842b344410a80750dfe1ae4358846508de11cc68e9277259637d210ac1bf1a2201d4030804f0dfe086493d80950e76215c39987290eda4b7c93e846317f20d5c7038def05460a1c141802b1bc6007401081f50512498c10a806f024a0bf4065818701ee360296fc1bf00c2013c04a87411062203403a86ff0d721ac41ed861b25be37e42c492e187ba338296fc0750dfe4b240df8061009e025403a86ff25661c6210cc1bf1a2201d4030804f0d7a1ac4236846708e239047268df51c720ebc16280950e7a1cfc42c88490eae1f0471891f307be366c1fd84c91c9605ac0a682189c63179c2f686730d16394a688ce311a2211bc96ec3f71c414b5e3df926990b21f4a718cd1108de11cc93d8e3107ee37c2718c061037e013c04a873d10b21f4c3c3873b10ae1ccc235846f00ea0fdc6eb8e371c62109c2118641000e49a295bc317048934461fb807500c2013c37f8d111c5238840e0846908e2388c93d8e2f012a1cec39e885710b21ccc3e992b7000e4b5c9378e00a5af0a941418d57051210e403952b7a51e108c7008439054a355a688c3f700ea018402786ff037e4b5c93d80950e7a1d0442c88310fa6203493e84691a224acc23b870b0dfe1c2495b858508f2108c6359215054a116a95bce431c16108c15284391acd34461fb804f00ea4b5c03081bf24f6025493e873d10b21d5c3a08831101a11a4688840d0e7e21243be83a9002a005c0bc8357256e13241f485e704814ade0df85f50b12367c7058e59050e13b495b816a9c6b1cf442c87870eae06fc0308ab70e322f5c71a4d11837e018437f86f71a2237e46f98dfd0b122fe4673858509920d442cd859709a637046fb8d8f029a4a5a71ac73d10b21f4c3ab81bf00ea018455b871908460d5c21a8437087205d471a8d6b030e4b6e0238080a4fb01d437f86b90d6238fc30d8bf919ce33841ab86691c0649f467452d7837e018423684711c6e37c416280950e761cf442b88590e661d5c3c387d31c62108c0038bd724d3380c15282831ab60a240394e31858a) (ReplayFast.packedGroup 6 0x47f43208df31b3238c46bf51fd809e36846c38e311bf9473e027805706aa37a46c88065063e02544159208a2df028c00980d3009e36c46de8469220236cc15182a5050601946d28d4b05120254017843923fa01ca88cc1c31b42366471ac6411b2138c618f92069bdf37548e38d6a9bc7383c2fb8de89aeb37a46c88d51863e2eda66dc4d725292fd635e86b1065e09325ebc2c51bd11076233841d1c4a11c496e441d88ce10743eac013013e025c0518dd11ac6471c6da441d802611cc03a8471083a0b040318467009e1bfc04a873b0e7e215c42487290e9e1f541fb8db509aa462c0c28d9b015602dc54bc4d7252a36023eac013009e1bfc6d8918b030a365c05b8d7d0ee300b409480588edb0c7c944441d88ce10748c28e0708e20fdc213431d80261bfc6d6831d1c0110763b8801308da11cc238841d084e0d5403a82c50ed91dc604b80a31bdd1db60328013009e025439f88490f820fdc6da84d51c62462c8f98d9a884f004c37f8db1063a380a20ec0130dfe369c18e8de886ab004c37f8db31c0a0c768eb818480eb070c0e38d9f231636e2009c0130142028c18e80751c2e119c0444075863a004c0518097013e0234047807500c2013c8de8e5d071637446e68d4d062a0a946e1846308ce3724005926f0faa21243a7877d24ae3704193926b1b150c7620e80750026028404b80a3063a0d5437f84271c5e118471a466f9bda38bc37f86b90d62186c71084d18bee336a213c075153e107600980a1083a0c740518075012e0d546ff91851aea1db220ec0750026028404b80a3063a0d5435c86b11bbe483c962841d230a382c23084631c12095c70686110bd249d220ec013012e4b4418e8ddf00ea004c050809701460c741aa86ff0d721ac4231861b259249f21aac6ff1c2e38949598dee863b119c00980a3012e028404f80750dfe1af43588e171c4a37446f78357063a093c12b8de3061a1bbc7298ae317ee0c1c1a386eb1b0224cc0a98e4a863b389437f86bd0d6237d4196831716a10b261cb8bca84f3473c1d08215a4b6499a009c21500260224009835505920e2c13c82b7063a119c18a80611bea0c9c6cd841d09aa02c40de9288863b0d5413c82b700260e2c18a82c900c2013c8c48781101e1d0c04a81c109a909e600983550592119c1c58315070e0e340278e07230a0a0c1438df5051207d415c911880270d54164821500ea01840278bf5063a461494080950e7a21643ab87870fa6004c33784d1153e38bc71084691c4619049478427002a005c21a817304f2061c144828f010a355a268c66f00260b245fa8061009e0d5410a831d230a4a0404a873d10b21f4c03a84d11aa219be1aa8215063a461403a8e010dfe0e841c98c4080270b245fa8061009e0d5410a831d230a4a0404a873d10b21e1c3ab866f0026119c7124013859201d4030835702f205d400980af030e09dc144828f0516119c6c08d631bc6012403f466fa30a1dc218ec31d0592344c18e82c925be0b245fa8bd724f619bc18e82c922dd19be3378354863b0b245fa8061009e2f5c93d80950e7e21243be831d152e0d5c6f692731c5d2a5e03a91b6863b1ac45eb86b907b6186c03a86ff063a4b5216bc28505120b5a18ec07505922f5c9068bf500c2013c93d8095063a37a42308a97075e37ca18ec07505922f5c90686b10d720f6c30d8bf500c2013c93d80950e7a21643e9835508ca118418e866f850e19bc141431d9c1e0c742fb9274a41b1ac435c83db0c361bfc6fa92c91cad2fd60df921125592f5e5eb8467042a0b2403a86ff0d7a1ac47128357065a0e8492d8bca97af119c1aa82c91bea381c71282c5050e0a0c0df866f83ea0a249434355842a0d54337808886ab0b2410a8e1706aa1db62318e1286ab085433780751aea46141aa466f842a0b242338e168be30d5c18f8b5085930854337808905910b56144923085930b2423b82150e1219bc34c83f700ea48348c2929b0be206fc16a45f18dfe38bc7108e010cfa11a43b642d580c2013c04a87411062203439e88590fa61e1c3ab918508ee0854384866f0d320fdc03a81650dfe2fd423785f105aa2f5a5fac6ff1c7e380c33e835717e948361648477042a1c24337869907ee01d4906846f255a1bfc03a83f70cde11dc10a87090d320b24906846924f6018402792711c5e388c33e8ce305ae1904144929985063802938c0750cde11dc10a87090d3249c4143828303ea0a2494391e91bf94a1e030804f012a1cfc424877d00ea45fc11f831524b549c6030804f012a1cf442c87d30f0e1d5c23b82150e1219bc34c83f700ea059437f91e917af2adc707924d17ae2fd423d8422a41b47a471f42c988ee0854384866f0d3201d47088e1f06aa08548c28deb059206fc03a8061009e1bfc14381f5231a339c3348ce88cdf0fdc10a806102ca19bc1c5831523da48348c2832708e611c48ed8d97257a380a906c21523da0e2c18a8061009e11cc2388df11c760ae40e091c1012a4834701466f87ee01d437f866f230a11c4966466f87ee49c403a8061009e11cc23892ad1be2388416280950e761cfc42b88490f161df433785e70ce619d416b82db0512496c14183152312380a337cdf1009e1c6c3375271842a47b62388e12a3d319f410c4d7587b61ac435c861b0dfe37ac9648e1e8edb388c3208ce286ab))) (q (ReplayFast.packedGroup 6 0x1d3c8fb802907160c9c009804f23861e32016c6ff030a02ac8d481870052486c1c58327062a0e1c1c69185009e46f46b6910100c646cc04a8d71005a469a087c029000a0e2c1938315230a004c3e891d31b1204cc08791e71b55043e014838b062a0e1c1c68013009e1bfc8de84671b4636d404a873b0e7e215c42487650e9e077c08785950b3647aa002c0290d7a1ac400280910403462c14640918142027c01480132326368a002c0290d7a1ac4002838b0122462c1984091805202440098db31b4e0ae415f82c71b5636a46de91bd05460a9414184671b4636946a582891b6a04fc017926308721de2002c0050253462c1488028800b00140098dab1b4e004c6d980650052013c04a91c10e7e17bc6d440058052004c02786bd0d6246f41c583150662462c6d98da71b46019404a873b0e7e215c42487290efa0012014c013009e1bfc20e80291b5a1e448c58185196e008405580b70252388c2348e2108da1184235831d050e4a6c7148063038a2a5c04a4129802600a43c88dad0dfe061405b8d7b0252107465b922301a601941008ded230a380472986411c5e0a9c0e2872b88e638a2153c04f23010806032801300521e446d686ff030a02dc6bd81292352061c20e8cb724460a9c39588590e6a08040e281b71c52371c90891c71aae10e40384201883a00a470880130f2236b437f8185016e35ec0948cb7054e1ca442b873b0572019402780948053107400980290ee24614729846d17ea1bfc234841b0026013c35887090d76080455b91d11b624854050918b030a018c011843308c211ac21a80951c721a648f785030e7619f48f4885719a21f9c2bf848084031bfc0278cdb0402061465b80ab016e11842358a97012a018c02f8d911c16354c8e388c0952f013c39f88490e9e0fdc6cd8a971c9935f61fb8e1699b7462c10047718052004c3b88bf588d601d23b8c41d0cee1bfc01484690836004c3b891d11b6237c4050918b030a02dc6be4771805211a435e86b10d7608048c5833507ee11842358d9b1bea3934281831f05af135c5cd4201802611841fb8db48053004c0698bf5005246143e8918b22322fd401491850fa21bfc0c280b7083a32dc8c591e5009e08046cc8d7f1c0a00b40948063230108065fa8029230a1f4437f8185016e107465b918b23ca013c03280950026034c8c28e35009e1cec42b8729040219043b88d7684031cec42b8729009e1dc46c3402999b62fd420e801324f600a48c58201038601d42378d9684032fd493d841d19b638c4014c0131b7a1f446d58db31b62369c032802908de01d2014c0a10026034c02780950e761cfc3a08857109220c4394877d101a00a46c4831f24ba08fc33481f505ad00a605091d70026013c6db926300b2369401480310402009c1d88dae9b6f004c2378db9024a047426484ed0b0e149c6db4cdb97ea107400980d31bde46143e8918b196e44648f28d1d0fa21bfc0c280b70156462c00980d3009e45bc03280950e7e21243a78e3519b6190495892951b0d336e0278d7719b6382a71ace351b4145be0278e051b3235fc72180630252135c95551699c2a37fc3208e1e9bdf004c6f7841d17ea49ec8b48e318dfe061405b80ab0042462c65b82871c6145a61ed86b10d72186c00987091b7a36ac6d98da70bee45a403a84650d3236d433e8d02a2d317dc03280131b560284027831724b937be03a8d1d87ee34726becd971afa0c7c09487529b0316b427f4cb7813e02848b492c297eb1074009804f0dfe119c23984710faa01d465b918b030a008405b82871ca62fd471b8d971afa0194016812923012fd637f8cb7030a00848c584671b022fd43018dee9ca7497c9408dfe9bdf0fdc1fe8e529b031bfc20e8cb7030a008414380b70156462c009847300ea119c3ea804f0cee473c03180950e76215c39483f70faa37d46cd8d8102520a9a65bc0131067119c23884279b6a0fdc6d8441d8026034c20e84271c5e20cc3208e2308d2388423083f71c4920ce213831c8fa3004c94844278026034c2138833230a37bc65b84490c821f448f18e369bdf10748c28def23161bfc0c2802117ea1ae435883db247544066c892291b8537be00980d31b6a36f423091009067004c2138d1d00ea107406986ff24f620cc65b8d752316061401080ab016e0a1c22486411bde1f4623487d09bdf38c43ea84631c6d35d66da84631b61347600980d30dfe119468e846b1b6a39040c2864100420a1c70348338d62107435c83db0c36109c00986bb1066118472b8db51bea39342fb918b1b36140c26b8cc89067004c03a841d24f6034c37f86bd0d6220cc8c58185066a008405580b7050e38c404f80971aea37bc3208dcd238e35726bac6b10d720f6c30d8de31ae920ce00980d31b7a369c6d9910100ca0a941438d4b03ea025c90f4427883a004c37f86b90d620fdc213807523fa46148f2916f231606140108bf5106611a491d48338bce46148f2801300ea028c23b80d3009e11d4302920700c602543a1880f106648243208e450cf219b2904c40f1cc1481e2078e0ca3fb004c1fb842700ea107493d91fc884f004c0698dd708de11ac21386411c6d47f6051804f0dfe45bc8c58185004202ac05b82871c62106c23492151be2365c6be8063063e04a48c34e318026034c02791cf00c6025439f88490e9e) (q (ReplayFast.packedGroup 6 0x1aec35884730a06119c1ab828d236e4a8c18e8df31c6e390c18f84d7169d0c7635d86b10a061c2c38492a30a9a37e471d831f16ae2d3c20f84cf169a396422d803b22110a364a9870b0b7a46dc951831d016237cc71b8e43051a1db218ec54d254637e46e984d501620c7c0538b53012a1cf439f885910921d5c3a7817103a20422153c6bd0d620cd400286ff1a5a349469987d90be100a635e86b1066a38047028de91b220c7c2388d910dfe1ac435d84731c06140c70584d70a9a2e42009c02900264a42138ce291b8e1c2c37f85bd1c4a024e2cd8cd6802700a4009870b01260c74153827108de118c27685b91a3109c604982a70296023435e86b90d62186c13884650b1e442c0f98187071a0cb413082e5023602ac1c88e231be6391c96383571c7a2d521c8c6b10d72186c1c88ded1c4a38bc7158e3d0c8219e467d439186ae1d6c945835f862e37f218ec013005202348e9831d08de11944a9835f1c4637cc71b828d1c8e025439f88490efa4b1c909435f8d6200a435c91d30026024c18e846f0c3611942be808d06be37b47108e2f0bee19043378bfd02da47d450b435f86ae0d7c1bf920286bf0d5c4a992a50d7a1ac46fe8dd503f6029c04a873d10b21d5c3c38277051245d40b880ab015e361c0a3832d02350c7613883db08c60c747118e4306ae4b3a18ec70b0b7a0c7471492a51cbd0c7637f854d1c122a7c6e38e2f0b36190466b427184e2388c1ab92d284e309c47148e5f06ae19041c842718a9a2a7c33786411c5d024e00286ff0d721ac46968d331a6e35041ab864117e61f64237861b064234d2014c029000a1ae435884710126349c14882610639024e23884730052004c04680050d7a1ac413880931c5237e469e835702960a441c6832d02360c5c05580b512321d6c6c2830f01962b1a138c953000a34dc7118df3052209c4963835586be1eca148d1f5222109c61c692c724c9024e014801323a6153414888591016024c15384c904e2160a18ec2e50c2e19ca153c14b252d0a462a6847108e6119c38587d30126052c0948e251c420ebc21184350872355c01d808322120b7c2dc81f28127153400286ff256634ca014c467011a00a46da80931b4500a62338013011a11cc0148275051a04a46e980a709a90a3672080a71b9909d671280a71b8d04a62a68a9e821f001469480a71a71004e8e98da9021e04a400942718b2a3462094c0051a5e38147078de900a6380404686bd0d721ac43848129012a09c42be846f08ca134c30d8e071bc6098419686951c1a0c5c33c8bb484e30014697814b1c0a382c2a6827107b6382404e866b1aa509c635c86b11c06186c6f1927482530014697814b1bd2014c39f8741109220c43e0880d0252134c1d78de307be13240b5c05d00360472094c54d0b12132494b4013821e36a48e98dc31c0a37a4029808d0d721ac40098095014e381c224846508c6378c705861b24e9004e0028d2f0026382c26984651c0e0fd41308e0c80271d04418880d0e7a21643ab8e010a9a004c2c4410f9c0a36a470080051a5e1af435c86b108e611c4705854d04c20cb430b821505ca19ca049c0a70051023604682c1057e37b2046cbd71c0100a6238895308e6119c8e9809500520e8c0468093245636b2049c47112a6025439f88490efa11cc00280911a6637b471082610e3617b47154091862a0854963854d062e37e2046c47112a6025439f88490efa02343a38da6811b11c44a980950e7e21243be84730d7a1ac419691891bda37cc6fc854d042900b6922867280531d04418880d0e7a21643ab8e011c0a36a47038e0b1b8615342cd8583002713240b5400580520014016838707160e3418a8327002602348de85f308d60242046c271002700a40168387230a023400983a7238e1c84148802d0052004c215838b08e60c9c0028d93038a386a009c08d005200b41c58327062a0e1c1c69185237a004c048847300150236014802d07160c9c8c2800523b611cc3e8402d805a09c4094808c8027001400980d323fe190490b40918dfe061405591a9030e462c0028091245207146e940919b1606ec6cf408d805a001404680930052004c0278da71b560244141828705120e1c1c581f52399024600988330fa100b6002802900261af435891bd07160cc48c58da3037636e42378d1d1b6100160148005021e00b4236842a805b00a40028091021e0e2c1938315070e0e348c286ff237a09d48d48185005a061c055846d22020b0c0054275800a11842348013084d0246014809f0146024472e8cb6821f043c0024271805211b4044410f88d200a400986bd0d620e2c23083312316109a002c0290026034c37f8005230a0e1c1c5838d062a0c9c08787d5258202448d48185196e061c05591bd08ce4404320800a821f00a4002838b064e0e1c8c2810f051a09c421583a7238e1c8423382750523488416c42759afa47b2138c6ff051a061405591a9030e00a490d838b062a0e1c1c6801301a6015c38591bd1ada48b488081b3058609d4138800b126623c4233847300fa0b8c2de8931126e1a2449a428d8052004c06987d11b520adc13a8dab237a119c6da8da31b121c2c35886bb08e611c46dc85030b7a2fb46d8410f800a013c37f810f030a02ac146809500c601941aa428d80520e2c18a804f0e761cfc42b88490e52) (ReplayFast.packedGroup 6 0x2972215cd67084f153413c43918dfe10e452b8bdd051e153470d43518dfe354c7058e070a9a10aa039c013054e19dc1d2807308e60c8602981bf00c20b5c1ab81fb063a1cf442c87570f0e09dc1448cdd118a061c0ba817101624a8a18ec31d1c2e37440528094863b025405480a71b890b5e38585bd0dfe37fc6e18e0b1c0e0e5c2a6859b187101ce00983a50e161c2422d81af08e61c24158870b0dfe16f416b835700e615344ee8bdd17e22f2c52e806d03aa353216bc70b0b7a37fc6a98dc31c16381c21c83970b36304a153c677037e01840028d2d1a7234bc698805301520d5c0fd80950e7a21643ab878704ee0a24147828b1a3e34ac02282a72392348c03f80af030e05c2153c35708e600a2048c26104b6024213dc64124a5024635c87090bbd01ce6b38dd31c9a062c21c89d880531c2c2de80050dfe1f6469e8d391a52166c5f84013800a1c2c3848013054a00a40398db31a4e369c6de8d4b01220f6c231826105ae35d422d8dbb087217ac63c409180e600a46de8da71b5a1af435c86b10c3636c42fb8091066a35446c440918d6200a435c861b00e636f46d38db31b5a004c152870b0d7a1c242f88465065a116c18b85f280e700a4002870900e634cc717809107b611bc2318261253e344c34a8e2b0cf20862048c01304da01cc96282a31bba00d46f68053005238bc711806124f60a1c0fa8e21075e17dc0488d95016206f400c871310b21cf43df809523e6027438c40919bda00a47178e210bee1ac435c861b000a34cc009826d258a388c1438021054a1c2c35e8709063a0cb4232811b08b638940a3814b087206c490c89fc80e70184014801305060a2415282a304da1af43588709037e01cc1ed846f08c609ec048833505ae098434a82a71c8a37cc7238e410cf217ac68142a78e121a54385845b08920a9c1a88321063e08646fa86791bf50d462f78bbd0cd22f02153cdfd063e0a9a16bc6b90d620b5a153c6ff1cae377c950843916e909ee002827b1a6d0246009828700e611bc01082a50e161af4358832d0236051c0a581b10746486404889d484f700146968053054d01ce0df8061005249ec00982a50e161bfc35e86b90d621c2430d8427066a134c2be846508b601cc68d8df31b32391c13d8e411aba0c7c5cf8bb316aa2de404e83510bea124c87940738e121c2c152845b05060a2414386b10d72186c4a981f504da01cc2f983910e121c2c22d831f1b3635246cb84390bee31e22f9c2a504da17bc33792d10be637d22f7c6ff0bde2e7a337c5f71c72356c2f9c439170117be5d9841f16f101ce0308da11cae377c9308e3f016201ca269c6bd0d6201840df8427066a00a435c861b09a637cc6cc8e4704f63542269c01305460a941418289005201840df84d30d62098421386bd066a17cc19085ee8be71ac435c861b0dfe17cc6fe8df11bf237ec2a685e9173d17ce35d86b10a061bfc2f98b9f172238f49588e3e8be7153472f8e3d176d134e4a980051a6e0a9c23284d2884f1ac44a98013050e00841418289054a0a8c136870b0d7a1c242f8846508b6109c196811b0246051c0a7814b0b1e06c490c89d5062e4b446fb8df51b8216744fd8439258d17c60148013050e0c74269c6b10d72186c00286ff1a5a350469a87d9259100a60098287054a001438586bd0d621c2435d846708b611cc23880291b7236c46d68db31a4e369c6da8d4b063a10e419a8d890a060c7c26b8b728053004c23884730e121c2c152846708b60a1c13680050dfe1ac435d80291a66388c71292c51c52388418e84390a9a365428184d718c100a6030802908ce004c1418289050e0a94151895308e6109c18e84d31be6366471b8e411aba390c162831f0162135c04e919689a711cc35886bd066a254c03082a508ce0a1c0fa828305120a8c22480b109a615342f7c2df0429134e7268e3b1bca359c039c3af006a10e404e807300321c5c39b44498e121c2c22d86ff2546366c6a4842b887231aa213c005054e34da18ec0210d7a1ac435d832d0236048c0a784f8854f00146968d391a56347c162803508720274146d24b00e5004e35c86b1002600a494881bf255a388c6f68e011c5e11bc320861b1c4219bc2fb816f17f900a60148dad08e601d2014c4732559004e35e86b100260cd40149291051a0a9c18e8e231bda38bc6ca864106360f6c37f8ba108de4a7a18ec6bd0d620cd41ab831d1be6366418f8b5c863b1af4358833507b60c7420ec31707210c862a692a3063e37e218ec3570dfe2d445ab854d0c82375c72f42a7851a00a435e86b100260cd435c861b054e388c6f68e211c5e36542fb86410e4d0a9e35880290d72186c14692910d7a004c19a8357054e37cc6cc8e4704f60c7c5aa42a7851a00a494886bd0d62004c19a8357054e0c7435886b90c360c841c8c3191b1d0c8618f8d971b4238d4190431d8d621ae430d8b5716aa19046fe8e3f0bda098473042a7800a34b469292851a810a3601492910d7a1ac400983351c0237a46c8831f051a0f6c23782a685af098430942a78dfe4a745d3428d8d721ac4701861b1bc62eda014c6bd0d62004c19a80291b5a11c46d38d89063e1ac435d84731b62140c16b8db88053004c01484710d7a1ac419a808d23a61bfc35d84730a060a9c1468e231bda38847148d9509ae153418d8b90851b))))) (q (q (q (ReplayFast.packedGroup 6 0xabc6ec830d072609c401d91c91aee0c1c57f9109232909c66a982d1013622248bf4073802601cc138825506ae001469b928b1a8101ce009800500e6004c014827104aa0d5c16480050d7a1ac414c824f0dde0c3416a827705af1bfc5e58bf7068a2b8a16ac6bd049e0c340028d2b0dfe0b7c8e484731a461f641838ae28593180c9284299800a119c69c870b0dfe1c2468f845b08722f7413bc4730fb109c60098005230a09546974029802646148e9802904ee388c7008271052338bc3208e2f230a380470880051a661c2412c82510d2e38ac6ee82af0cf60a2c55d427188ce371c0da8e11014a461472984711c42015404a8741106220347008d170e161bfc37b8e2508e616f4714854d0b3609c45f885830c7a190c1a9835924f109de01483a50026461413b8e151b9a38141cb84d884f3044c0634277802600a41d282770d721c2412c82510bbd09de8c280051a620b2423982d68053004c0028129002600140398029002609548c280051a824a94697402988e600a20fec1fd1ba202746a641fd814e02646b1416f800a34e469a83f51a7d00a60098005005204a612a8d328053004c014800500e7095469b40298026461401483a300e6374c7058357072a07f2039c54d153e1bfc6e18395188100a6009918508ce09540028d2f06ae00a2009c0731b4e004c6d68dab0d7a1ac41d085f080e7004c002870900c201cc6998e231bda384402982b902520a4413c846524221a640b7917d0e7e0e84424874f04ee04940a58d95063649020b7ce2f1bda1ae4358846f0c3638848f485f702de300213cc291000a34cc6f686ff0d7a1ac4714854d04f20cb41d0825f222a37741868d7b060e2b4457a831b067a36540a5890a852311cc7088ded1c5215341d08467255a001469982b900a60184712917d0e7a1cfc42c88490eae1d3c1488d9501620c6c0b98109030e04940f5412980e637b40098e110572014c71180611b8e06d405281291c5e025439d88570f160a641cd82db0cfa484214ccdc7036a018470880a51bda014c15c80950e76215c3c58e2f074a388c0028d330dfe38a42a6827904be37740fb839b231a0b6c3348c3a84f338bc70887090d2e38ac33d8218825338446e380a5036a0e946f682b900a60e6c39580610dfe15348bf8bcb18760a24139929880e701840098005037e19dc094837f08ca01cc69b8df31c2a390402980a9012a1cfc424874f074209dc092814b1b324b1c920427783d647c402e407380e6004c384812906fe119434c86bd0d620e8413b82d504f20cb41c98c570cfa153c6fa427984da0e8438484650e161af435886f71bd634541968279062e2dc43d2838f0c76107c3838863107e1e245c0845b00ce0a745ae829914a50b56009807302520dfc23283a104ee1af435884d5065a09ec2f78de884f70d5c13d42778cee06fc0308e1f1bfa395c02980a9012a1cf439f885910921d5c3c3877d04ee0d7c1c9917f05aa08fa13bc0051a8206fc0308e0f249a07ec13b8289051e35ac66e91c9030e10ac6c34427800a34bc69c83570c822d021bfc0130d7a1ac41bf84271c2a0cb49638320884f0dfc00986bd0d62134c2138df90be30cb42f7c3930a9f0c5c5b84391800a34bc3ec8a9e86ff004c1d043518cd23382190c39316e10a6610a816d13aa01f45c041fd8dfe2f2c5e8854d0c82397a094c0130cee06fc03081291be638546e68397014a0c8470a8dcd072e0e9426c8e048253004c1d28073025207f414c8351072611bc6ea8dc10d721ac430d83911b910d4633b839706fe37f438484650d320d446fa437f814a0e5c0df80610643014c14182a7851245fa14cc01300e60c84153837f04f202941d28427072e153c2f7846300a606fc0308e4d0cfa0a622f7c6b90d62186c71d83918bee31321bfc4271cbd0c862138dd283fb19dc0df80611bd6387c21381fd1c3509f602992b683fb014c6e2846508de0a1c70b8e1303ea029c0fe412980260e940398677037e018438484d502520b5c232846f0d32254c1bf8357064245f439e88590f0e09f40fd92a51bf909f613b827d051619046f38dd5072e097c5e9867f1cc10dfe7078dc31c0e0e5c1a8c67d18ad0c861bf8e3885af00146a08d2f1a5219041ab8d4e8253004c1d282d707220d441648677064204a46fc44d5a2d249246034073802619dc0df806100e60a0c14484d508ce11c470a8e4112a617ba26ac01300e60a0c1448677037e0184239847112a6134c13c854d09aa17be054839322fd0e461c882a685af004c1d28de907220b5a039c0130d7a1ac40398e151c0a0d5c19683a1258e0e4c5a5407388ce01ca224c74101290e4602980130cee06fc030844909a609e42a68dd3072e029404a874110621ed41c844d3884e386a224c477255209e21a8c70b0e120ac40d7835106ae1124269854d1ba64a0c6b344d38dfe2f2c52e8397051e3532224c6ff1b8a355470d818b0a9a27721a8c6ff1bfe354c6e18e0b03160e5c2a689ec8593001437f8d2f1a6234a43ec8357059101ce009807308e60a9e2138df880e7004c153807308e60d421c8c31724c90d460298677037e0d441c8835703f6109c72680611c3602a404a873d10b21d5c3c38277051233748e481871b0a10ae05781708723109c70543518e161bfc38482b108b60d441ab842b0722385c726828f0a9a) (ReplayFast.packedGroup 6 0xa41728261005a184c0058351043100a68de9277070e15346fc8d6700a6026495c401980260e1c96580051a5a014c6938013237a34a40da831500ca34bc15f80190052002c01c846508de043c69a80950e9a484a01cc0130016001469691bd0dfe1ae435887d90072118c69a861b09a100e60028d3d1a521c2c37f8d390b7a024a00cc0051a4e34a40da80051a5a34bc15f864100523502009c01900e638541d086bd0d62004c8c5832f1b32466c1908e228033004c0b286bd0d62462c19780d300e61bfc0328019238e46a40c28187033e008401c87911c22355c6bd8051013600cc03a91851c0219041478e2f00de11c439b824d1c42212423985e70f8247cc7144075802600648e380391aae46a40cf8d7b006605943c8805100e6384437f81850042061c0328ded06362eec15c809b23120a3c39c40398032004c8e386bd0d62462c197807307421c2416b8039230a0ac403a808d04a20b4418c8a52811b004c8c58073074200648e381650d7a1ac419780d30072461403a870b0e1245a418c808d04e901d638491850562364c6a48d9107260a9201cc01302ca1af4358918b065e034c03983a100320b5c37f81850156006c8d491c700ca1c2c38486bb0252107433b827508b61174232910922ce01d437884fd024a079404881090ea220c43a0809502de026c01c8d6482df386c70c84cd21ae2e62048c6b10de2364c6ce80398726435c86a401980ca004c0b286bd0d62462c197807307420a9c00c87911b8e384402881b7007237b48c282511ca638046ee828b220d00e61cd81650f2206dc028806501a60c6c15c8b4b220e0a2413992371c0100660098073054e01941d08019230a0944729803922da070c72981650d7a1ac48c5832f01a60e8405580b702de02446df8d7107260c648ce40918386014418c809082df070c6e28ddb1af20c64146403980ca462c6c58d9305920e5c16a401980261af4358918b065e01cc1d082a70032097c01c4091814a0e5c8bf809516961cfc13988491aee1d3c0b74039a316059406980910cee107409482910e161bfc35c87092352061405580b7036601f491b85dd08a201740928039038604244158276807309ec6c84019874a462c35e86b1066a01940b280d3042a10848c581290cee0b2437f8185015602dc17f8dc11b7e35c418f81f7007208fc00c871d0f010bfe37f8185016e46a40c381c30cee462c09482ff014a0e5c04a917f0e760a2442b92370eca07640938d73051635da17fc1291bd635e46ed925503ee46840b742c9a316362c6c98d8d037202941cb917f05120a2c91b8d90854f01948c580051a6634c469282d7057601440e183a50e2a34a41648397054e48da16bc0652352067c0c391c7231600146988d25240a347c69182bb00a2070c01982d7249601ba16bc00505120a3c91b8d2e85ab461402a88b31b2e11c471a42c9a316001469887151a4a34a40e183970592348c09380052316349402880652352061c8d842c9800a34bc69887091222347c15882a5851e29ea13bc065063905be0568127021101ce009816500e60bfc12a8073230a001469b8d2f02de19046a0416f88e2119c164816e84e300840c240738026462c0b280050dfe1af4358833500e6471c8d48185033e008414382710f2234cc6f68d571af6380412d9225061e377491c831b04ed09c637f818500420a1c8d4819f238e0594069918b0d721c24138829984b609842ef4277860e289a13ac277042909c6002870b0dfe1c246968d371a4a348c6978271063e19040f1812b1a822484233841f08b62472138c215000a1c2c3848d2d1a6e3494697831f083e19045c08d41011b119c22d40738026462c094816501a6001403987911a66388c6f68dc7036e019412d82611bba38ac18d81f7011a09b491b92c505c20264016927b1c5e17ac8c6408d80ca37b40468e01231219043c08e2f101e119c3a1827501290246138821480e7004c8c586bd0d620cd40488072852300f438586ff1a1d0a361ca919c84f7363c6c58395062e2d2c1398a4284e3107c1388319170109de20f8b8084e3363c6c58395062e2d7a094c05100a6363a039c16501a6462c00286ff1a5a34dc6948d2500a60b1403281b9063e00a46a086411a5e48dc15182a5051234ac68f8099006a0a3420f8ba680530194029800508ce043c04a873f10921df4014824503ea07ec1438d2e805300142f386730d1611c469f85ed1a69004e0028709002646140148dad1a4e36a40398dab04a20e846d282af07260a2c53d40738052004c00282551a4d00a60099185000a1bfc35e86b10e1200a46998e231c0201cc708825904a21bbc1d08ddd055e0c3414581290a9a38a42398290825328cc553834514e101ce0028128805300a400991850d7a1ac4384807304e20d5c13b825904a21bbc1d082af061a0b5c16a84650d3a11cc1ac835f065e09ec14c435f8d621bbc0a5839317aa2b7c1a3892e86b338748b48e1f248619e460142d79c2a0d646f042d58d7a0c341ab82d705aa37941acc3930516295216bce1b05ab153416b42999b420e4c18c8b4a84ef09c41ab80730026461400286ff1a620a641d0827707262f2a13bc00504ed0a660028d311a6e1c246a0839108ca1a642134271802646140398e53037e00a48e980050d7a1ac43848d2f1bfe096412886ef0742)) (q (ReplayFast.packedGroup 6 0xd9c107468586fa1c8c3424bf18dfa083a5f6c25b074d2f760f183a297af1c942554bbb8326062479b47d98fb221825d0c83509512e460c78f4296eb045c24a835b89fa11bc27f420f8ca609cc1ad420d841a083c3624b57875e0f7c96b842896a70ebc2fb83de96a303a418945978b2e161a5a6c5730a5a12548a24b41887210dc78a4ae38e46214a55bc2b9057a3e6a54fc04901f92a5e0de80b102e129c62f8838e94bb014495542d38dc61b12049c2b705a6024c91f4a338bc619843318086942f02f409149fd8556020a4fdc1a90e1d27b62bc807d03652776576837114d1254e29f86f4926f07a42b7885e926b11942e0493383d22472498c57310c524be4ed836f178d248618c8fd8923b0b7c1d349118d6e0c3a485c56f0e1d23162b784be91831b7c3de48b3893a0c72080c0b702f903ee080801b01f5222611b830c90d31afc2ee4867892e12fa432c6ff0f81218e331870e90bf170442ec4650b75216632d869c90af0df4391868690a3011c225884987660f62423c6330de920fe36085e2906b15941c748338dba1bc2418c569092e1302415c711095120a624b84c4904f08dc1884823846e0c4a410c3d109891926329916b09a6192240fc117103b1b94281481b8dca0cba40cc2e50d2d130e24a84c2901f08c4189480d8bbe1ae4387480b86fa154c32543b58d7e177c2ee804d076a0f62402c4950981200e17883108ff70f442f147f38ace1fa637f870e8fcf079c1d147e59026167a3f1c6e5022e14c427e47df8b96009a3edc06100ca1ec424888010fb31fbc25547d585ca0e9a3e9c56b02dd1f4607884c48f03172c3c047cf89a645aa3e6c49705ad1f0632d870e8f7f03440cd47bd8c661bba3ddd16b05da43c41b047b99ade1bb23dbc4d910051ed617683608f23019402f87908f67213c413479188fa1102014c79100520c6c82347b18922155a3d7c0530f8a47548c78975001e09023d2c06522f51d262b582fe86ef153c1bb41d983b21d24037438386ae0e0a3d0c05109ae47cc88981108e671d2c399479f8ae606ca3cbc03b01011e460148fe08f1b164424e82d68f1302f40be47878cca11722adc55b21cd1e062e480268efb12742b3858b05ad1de605b819f02f91dd60308053058a06fc8c847718aee1c3a3b7c3bd07761b123b6c73d07b11d8e24a84be8ec31acc377475d85e20c323adc57902dd1d5e3a591b48ea70e3409446918d221c3a04bc097005601623a8c5750e1d1d3e07c810101720c323a6c0b502451d2671987668e8f006c02e435b8e8e0d6a0edd1bb03b51d063a0835486a30c6c1a84747a1e245aa3a2c3b107b11d0e26b81108e831dfc1d2834a8e7f0c6c1aa919f06a11cf61db83b50d891cee1c785f10b3d1ce604d8035052e1c9a39bc563071d1cd624883c709511cae01f805c866704b41a8432b86561adc199472780be478238ec05323191c6e029925c8e33019493747178c3a446a38ac57722391c4e0db92928e0f103488b4059809e0162324c6f90c91192e37c864a8c8f1be432346458df219122aac6fb0aa9154637d855082e301840b8423f80a608fa0b9c06102e505e6030817880df017c037442580ca10921efc05507bd05d60308174848b014c122424180a60902121c05304850446028811082170144085410d80a20432084c0510211108e032842280e3017c03846f788fa436a184c6cb061112be36484ae895b1b2425644ab8d9212aa214c06508510d6e37e835a8aaf1bec2ab43618dfa0d821aec6fd06b912a636484a88d5f214440f468b90a21fea1bfc85f06fd1a2642f87de8cef217c3ae466f90921e7a31ec8490e91180e3dd87ae8beb1eec3cb45f38f761d8a2f8c81b103117be40d88048acb206c3f9456390361f922b0c81b0f9d157e40d87608aa720fc414454f907e208226cc83f0fc5135641f87cc89a721a441144d190d22072266c7b9106910ae3dc87e8884f1ee43de4421901e1dd21afc83106bd1076418880c874b20c43d0439790b21dba1c8c8670e0d0e3e432870686ff2174383437d90c61c1a1bbc8470d5d0d7e3d883768253027c027812886b30d5c0df82c106f90d560298d1086a302c402891ca866b1bec2a943218dba456218ec6ff0ac10bfe37f856285af1bfc2af42d58dfe159200cc41b00310b460209108800b00146a042c9800a34f2158c0051a750a9e0028d38854b001469b4291800a34c2146c0051a5d09ee0028d2c84ef00146954275800a348a10cc0051a3d08560028d268403001469941fd800a34fa0b7c6610e1d04a69238058821f05148d240d3907e1e2204ac14b023501d618b80748127477c3c34091901e1eda046c0a124d901d61628053037e0d54932407386361d4a014c31706323f5a00cc0130d7a1ac410080130716004c1c392cb0032004c8de870b00e606bc01480d30dfe339c603816d143d01ce35886bd066223148e280128053004c35891bd0e161bfc35c8709035e00a423784730c36002c94886411bd2370c6a98e03031617dc5068465083e116c4fe40298e16004c8de83870e1200a46d18db91b524a446a5846708b636d42de859b08722f7c13982df150100a600991bd24ee01940148dc11ba6370c6a68053057e153432091a308ce11c40fe8dd11b92025421c83af0e8a108c01cc7b90fb500a600980190d620e1c18a86ff0d72) (q (ReplayFast.packedGroup 6 0x1ecc7174e7f8dda39f636886d3173539a648b834115b9117e230845e9c8b168489286ec98a3391462847d18aea0f4c3e84e6186ca2f4a72fc1e71a9d1f963ff87e497970d945e54bd586d60d945ea4e5d868a0d1c49f4e59868a0cec5b04e53868e0d144a44b6586762d92726cc590686264a723c2df056939161a1898a9c8708b42f14e41867e2be271fcaf1067e2b32710ce2115ed2b4619f8ad09c7b1b8427c4e3b8d621c3a71cc3c1251938de4dd836f15f138d629a84f89c630d146294e2f8c3e352a715c6250dd938a62e3862b0c2138961a28c229c471ab42554e21867e2b4a70fc5f10b4d38761b9836b13ed386e4df836f15fd36e63148db89c3311fc5384e17904a20e4340408b85be022a70ac0d1019e23b238bc4a10d891c1e38b87069c2712443d89133095138466758d0519a60f742bf90b29c1f128408c881c90231ff4408474d8e9a0582706c6691951382e1ee85f89c131bb43688b249bfb193c6fe4b6b868a2daa703c345186138161ea82390bc5380e36386c9163138061ea845e9bff0dcc1b589ee90171be44054dbd83aa29c256fcdbd15be0da44d949eb9bfe0dcc1b589ea9bff26dc1b78af09bfb11fc42b4dfb8a1a322a6fcc1d711b937de06881d51f2137d657e8ad9067e2d12481c56b0fd1240648a8903067e24023ddc3650dfa1eea6e4c36506e60dac4eb4b6b86762daa6e2c6d315b936f61b78363136136ce19f8adc9b630e840f84d5d8df22d0a0edc09f03b5353e2b98d4e8e4f026c3934333813e0cca5bac2bb1ab91e862988b74870707143d042c185820e0a046c2b90119369623b8da483330da40cc40af815e37126d0c3fd1b4105e60e081788f2319543c84589838e16226d4c05523e5369e0198dc89b3315e46cc4d318c9e34c214fc06100ca36cc2348db100c636a48c28da708da36f435c86b1053d0a761b2829c8f6b05340f6429d80c2018c3da40d3853a034c32d88d481a7227c14e865b01a50a7e2fb861b11a1034e3658df51bee198c37c864d111a0df4032805f00c6034c26c8553053e110c3258213078a170c2e285e10c5623426fbc3710cc6196c4464d3f88fa167a14ec29d113d224636586fd06ca0df214ec8d71bea193414e8663112119260f38d3e853b1be4365806500c60dc4324806500be018c877829d0cfa0df426c84409beb198445d4df39a66043a318c631226937c618d8dec9bdf1b0430b474d82421d340b14ded83ee08fa6a9c1fb1aa537ae02480fe925f24bc1b1836913d52a3e54786571955374e1b9837514792e466e98b91200937a62b784c09bcf1b543688d049b6b1b9437183e89b4b0fdc30c47179b4a1c5a383cda51df61c1c77f4da59b6a36926f2c5671bc7125c18e4de18d8a1cf43abc5cf004d108e49689170676264a1d6c3ad086e108a103c20705010cce0de812d0eae0cca6efc13f013e01626eec1ff0499376e023807e9acb17dc6b24dd98af206ca6ebc5750989375624884a890572134248882a94e329c42d3455d8aba05fa2d8c5b10e1d076604c81d89ba7064c0c48f389ba314ec0f54dcd838a135c08546198c32100c20490ae8c33426c20790a08387070c30c4dc9832602640384dc78aee20126e2c033031e03526e1c5dd1b831afc2624dbf9d6a3ae41f58eb69b770fac7524da187ea36820edc12d03b601626dcc5c70bb91c9639286ec8ac315842094db78d6e140a6dac3fb07ee0ff48624b758dca2dd26d7c01507bd0a9695f828c803300641524dad9dea10ec7394dab83b6498a6d2cda5081a103c85a4da5a15610448574da38bb239fa6d0c3ef1dc5367e2e385de8d271afc35984fe8ac3158442a4619858a1a4a30ac6190d6618526cecd9d2002063c79f4d9d8326062479a4d9b8aba112c0d54821892a15d44104d998cca01f422f4d979b2e39a40c78eac9b2f064c0c48e669b2b196c2ee4d93891e45326c8c3f707ea3c0a6c7c6dd0ddd363606784ae9b17123c2544d89826a3a626c2c12f1cf135fe74c812b1cf9091609f813b02663dd2088c245233e04426becd7d20be415c2f490609afb35f485b85eb217135f62f685f7219d35ee36f86ee9ae335c426e4d798ada1c3a6bbc663046e35d641f830c9ae7171c30b4d718fee2042039c13300e535b6276814f023935ae2b681b29acf07dc6b2c2c70481358e07e80f70aee12fa470c8eb11c20d1446e4d5d87260b6a0bcc54d02f1355e02881c50fd935561e086c49aa70afc1224d518ad610b43c64d4f835e1e7c05b81849a9b0d145904d2f80da0dd46974d4b8d9e1bb26a4c4951a831b943624d3f8ae616f269ec49d05ae11a4281400b8ce6002a69bc3751a6d34ee3868d39835e06b402180829093177c2ee804d109134de32c806d1a6b0df426c84449a671b9427c473785ea038418846f78e6e1bda698c6690b8a1912697c19d226e12b2696c047010d34ae06483129a5305441d34d2783d20e8a692cfe7062e3f72601c0cd1805348e2ba816e9a3f0de41074d1d88f61a0268dc38b0741346668c8f2d086e3ca268cc43908763fb268bcfe50636412a68aca710b41344e29988329a230b94687c1e9074d33762bc845a99b703b44074cd78d820c3265bc56f0a5a20122a8c41f0aa1318628e8c13892212aa601c48f0a1612aa5fec5f50fe92fd61be87230d012fce41e837c8f9f1f3c323420f8dfa) (ReplayFast.packedGroup 6 0x9a4395826495f712442478cb895af2bec19f834515ad2bee5b58afaa5ab0d145a352d38da24712968c6f9195d4b3e613833f1715382e3348e0aa59b30ac58d8337171d4b2e1a18b18a59314fc37852c78922124c64752c58aee130290dc46b243545ae37c916aa5870d0c4bf47578dc21b142e68756a583173c1248616a57f144c58e52bd8692243295dc3cb098937863708de0a5730d1453752b78682244a91dc91b247530fe61f8b2ca45736cc19d834516e12a16542922aa5670d1458d51e59692316419b8bc29a6734cc60d51538dca454a7ecc49f0b9a46c25b2cfd916692b465b2834515a12d965b28af49a6734cc58647b7974a2cb2323c6670c8d10fe3db843ea3a314bc3794dd9a3ca474203cc0791bb125de19c8976a56305940d652af88fa29c2956cce9066a3342955c0e70a7a1302671c6fb0df2338a954c41f087d4a9606484aea54711ec21f52a1883634c294fc34112c14a76420859e9ae335c42cf529ba3de437a8bbc41b22ed1a16167836d0d094a6611885e0a52f127c36252958b3e11fc6404bf3859e2fca949c6ef0dea1b742a15143878e11e428c91431ba921062f88840a5230cdc620528f883e34c2946c2cf0d0520de2688836a5171be468552898da21c948915287878e448a942c6f906fd31860678c60a5070cdc61a52818b8e178293ec1e30fa949ee32d8f74a4f3196c2f250058922107c28c83c708f212a421f84d90fe12c2658486590ca22932584cb7b0ca6291251cd005161228e293bc083036149d624890e8a4e7007401283d8a4e30f1c8d9526f8d462e82169c5c705a547fe37c91fea4db147c8c6526b8c6a08cc2f25267879a178a8edd1db15fe0db451e52658a42492a930c52519312a3e547864f0ca62a42649c6fb0df2324a92fc6572389497636986cf170d496e2e582230bc538062bc866100f2380292bc5251941495628c8baea1fb043c87e52538a4a3082589cb13166a146458c4b138a4a147c58952518a3e2e12925c97f0a32258a480c91b120149262478ba09913322428c852524913226644851f249549360d68a1702b932266448513193d492e2838cc2a493143464752478da61b3c5db52458d8e0dfa3f2c3350afe1f92921c5c50cd2191a920c6fb0df22ca291dc91515b60cf457f45558b3e20442aa52318da647128efc4bf23be1312916cb2f0afe2c92915cb0106da28fa914c62516652c2632c8b0892cf14ac2898966a44b172c1084b6f8da61b445b1491b92362dba90dc46923d1246e1c6891b066e0d0c4954b6f9236486c5b752238df61be467252218df61be461d521f883e486290dc3391295117e22f845ca3cb0dac8f2516ba2d61ff4874520388d60bfa7eec65b1fb931ee19d9202957f2afc328865315112afe55f865918fd2b0e63d86530c9e2b0a90cc57f0fca437a90bc347084548561a38958950b0dac1b88a7a95072a0c32886530c9e2a12552c4790a4a167a551caa319c6194c5524aa38c9e195c55151f7a3ee194c3278ac0a427484c3288653150d484e55e865918f94846329864f149d466e073919aa41f1b8c12585c70c56184a8bed17d19f12ab63278653155948367ec833b068a2d9a82fd05f1589482619d8a4ea40f0cec5d3520586762ec2901c347124547fe37d8ce6a31b1bec8c651f79a0e195c55e4c7ba3ee342255dc4791a6d2a0e5418c7b0cb22aea8fec153074547de32b8abea3eb074468a51f3876610ca541c6550cae2a0a8f8c4db23df1a2c40051ed8da62ef28f5c6cf238947a608d8502928f0d1c4a351e586e229ca8f1cbb1066e312261fcc3f068625e28f0c3711355477e0738546a3b70dac1b88a789fb33f646234ba5974a30fa8e9c349121d474651a836d15ed473e19f90d69b6736cc580491b868a0cec1a3891aa39b11e42cf51cb81ce370a8e3c505238b1b1c3dc51c3881610141fc909aa3830ce45bf49378a7624da8dec33b16ed46de2e582230bbd46d632d85c70c4e17728d9c6cf18f146c637086c4a34f0d045644dd18b7a37442dc51a388da1a6a1e0c65b078142e632d90b8a2d3196c8b451a185c20ad28cfc4911977123c65d5001a00226541b689b2a33b0dac1b983711335466e0f181b2a32b170c2ee519381920c228c8cb010692245a8c6c4911741462e19d8a52a3130c04421517d868a31228bac06d033945be0668916a2db11b434a51018ae244028b4c3c10865412e32d904aa2b30cfc536514589a2212a899c8530a9e17e2892c6cf15a91f7e2f285df07aa1f7a88ec6350d39446e10985dea23314dc36e86f2a22f18cc6c74ba18d922e82711ce230611444e372811709f9444624485bca20f0d145215101891216e2879c4890d2943c60ea81cf1219439e19d8b8ea1b7011404350d583d216ea867c6b70ddd35561df8d54a17318cc34a5061849e1a6a82fc34514f5412e230846d208f18d434a50058ca61944516444380da110a800c37506de28aa7f2c06d071e3f862b1844287830f041d98fdd8c6a177279bc3d90bc5396671f8b191e6e30a271fce591c7d3f6619b8bae9faf0b845ff4f9b8da230da699c33716fd207640e8d33022e15227bac5c70c4e177a4e3c33b138d20d641a84ae9e8711e45384f398dc2184279bc33717192e9619b8ba49e6b03443ed4df39be613ea796c4610b713c0e1a389429deb037c0134eb99a62)))) (q (q (ReplayFast.packedGroup 6 0xbec0098de112024ba498c824f0ce21852480d00d0ce21504480869b0c2a11dc128812302c207249a391ff2602380c2738a85157e29c2806c54104b6093c30a868d0e0d36ce669850719690cb6196865b268236ca710d00d1c413d2e8098345147e3d2c59e5013989a29ec7a5c6231e95388683a839b202536ce32d8635065a458c8b4931a865b196c31a832d22c1139e9068e20865b196c31a91631c9a196c31a83b509ce458c6d9832d224246dc8a1935107b20ec491d8c89078a246c12d82131c062a1455f902706fe0e4443088130bea1fbc978932f05da45f418480c902c6072468a93390afa0d149749346a4774cac40e4db38cb618d48a1891b04b6458c27391b726020ac46d9923b0bba1724901523ba2420f649a882fb0e7a1b9c3c6c56d0f19246e2f285df0b920f62480d23b12362402273c65b0c6a458428291430cb618d48db82e509ce177419685c9240636ca982d20322d1139e17285410a0a450c32d8635076a46dc89083d926a217242ef825b049e006498282fb0e7a139c9748db2a6170cfc1a28adca287196c31a823324d6010413582e52616196c31a91b7046649ac020826b04ce093417285df0d821ae40258047003e450c9ae93610d220fa436093710e0d450e32d926b008218d411985df0d8209ac13391b7049a0b949b883b50ada4cac9b98463103a32248a19309068a4d1a9b9c69508e21c1a9b8c54926c215029b7c65b07ae49aa196c5e50bba093c196536d8656093c2ef936b8d821acc19753698b96088c1238210a6cf0b44133460b8c161b129b2c1e70f3d4d8e24884aca61715cc32d870f0d72212498b4db3a6124c2c1a28db28e8b18d432d8f750b8e092c9ad82330e894c162a48541070e4c129b0c11726bf0e1c40d535d83e606ca9adc6e30c2d49569289254a4cb0f5c9325359892e126c0c253578b9608942ef432d8d821acc196533d809603f2901d203004d4cae232910ea5d74cf462c4f378b963cda971c49f07854a5e372929684f3035c13c51a39bce4baa11dc23b26551eee13987baa333147c971507b8b1622ca16cd19901a90a4614882d90431418e3118b3ca0570f7466950278dfa1be46034f5b879e12642624f578cb2194c60b47178dc21c5a79bc65b1e6d3d0e32c8f429e9741ec7b88297051e40f488f907087830f04219848523450a9615290631eb60a5481542a5854a0a2c14b8f56854b3d2c147902684ef0a4400982a504ed4ce6624924b18394bbe0bd92ee9a8312746a0530ba6124c2c99c5355809a177299ccac5190a32d499c8cea85b30a0c16c828f05194d4e05e811aa47b48f40d753518766009a5f3c5250a3e2f9a9a7c4330b920ecc2f14a5f86e20d9452f534d86ce0d9451f5347996a4d1c67c4f37803a009479b4e13996a384c675534b815a042a9a4c65b0e1e1af4186530ba61632129a3cd0b190a145c67542a585060a929a2c6c3061d4d0e35f85e2a4a3149492853418dfe4b5a701c6cb1c054cfe234846b09f141b61ee906ca65b4cb4562533d98160dec5e1533b8a0a13ec6445309a61220aa963c46308e21a6a901c56d094a05ec901856d063a05ec0134cbba58e32ec64a4d798dfe35e2708c5931c214ce61b6865923194cae87b932526554cde1d88026a66b0ec499249678a4a259a998d33119694cce19880c10d894cc69458cd31a16123c3298ba0a65f2c6c8918b24a65b342c1398c0aa657037418750b7a16e364486453298dca1c5a66bccd70bbd4c9e06e8026a64b0bcc17a8026a4cb0f3c932531d85ee4c72991caaf0a322a4a990c49d25d14c7e9738c9ea63b0be4013531ba62e4b5a98cc47308ca1a6a932c0f32625075e0eb924b88f2169a64fd2652496149c64f5317870e004a98acc49186e15fc62053138e6e0c441798026a00b31cc20f8cd88a2f1944802450b8a2e142a988c57721ca009c06f84c0a61f2c4c1a292fea61b06140d852fda5fa495e28f92569c23384467c530b878e32d2984cc1d078e30aa983c07d19b94c1608b832aa32303941894e4da60a46447265305929a31641a38b00a3230d148c8481f8a92207c2a053038d961eea980cb1325fe0d1419b9255a4aa2e3297fd2531852146462352538a3e494a97eccb50a3233e297dc1e50b7d4be692386ec905731646268c2b188220ac8a850d188f64342806c393072a403249dc37b127541de4bd90158afe25c2807d00f07260e6c80a500fa0ee0e5480752f780960f6407e82f10e794bd65b8834912594bce23c8c82a5e32fbc8918bea817302e405d86c4a287450c59747878af21e1a196c38706594ba62b682d6a45b11e49745143966e2c3c58d922d22854bbe252831ca5db147c58d52eb8d9e3322974c3c70a32428a959d2b31855142e2858c288a2f145c28485170a46250296fc51316414ae62898c369fd34ae45184517983e145c49f495fa5be257a647cc8f0a423fa2285cc350a16252a973c51f0a5623d24adc51f0a56256a972c5130a5623da545ca8b0a12148c47b4a8b9516145c47a4c8b8a3e144c64552e38a26307a643c51f0a26321a96fc5210a0e25aa4afcc8b0a2a257a647cc8f0a2a258a7f4c50712dd3a7e7f68e9f07ee3fa296ec11b09fd3e6e37683451f354b663688cd0a34f1b4c5e049018dd224041a491a6a5af15cc3874e4d9c9a2d22378c6b70de132e61d883e896d7) (q (ReplayFast.packedGroup 6 0x5cc2308d850b563a1c74883f91d293a1e1fd8e8587fa3f0a740ce7907fa3dfa73dc10b273232dc0e493a90302019c9b288e71bca0b142308a111b0b36141fe8e930a9a3a326c2cfc70a9a3eea473ccb70ade16ac260849b02390b160858595273201541c68099036a07743b2805f22f6239c74382bb058a3a1412b8e8091cf0e3404c81b503ba1da4396802b1bbd160e2a6813f11cd0606231827500ce4d940e48e7b1f020fec1fe8f851f1216ac7c3818106520e8a0c0cd851ee6135c472410b8392061c0c5819327424eac231810b0302156c7c283fb1f01060608593a1275632dc23181c927324ea489c8187031608540c9838d0ade165425885ab03023e047c383fd03763e2419485831ee50ca6090811d064e0c9419485d126654ebe0dd81b71ef906060c38181275b118416b45838056026409691bb03bd042e9d093ab196e118c0e4809927324ea40c3818b03260e342ca8e8b1cf64e5c73c81b70ab616ac74984d72746077c3b4876523ba202408585830156152c0bf455b8ade16ec2ad84c0a37746ec02c4215a35208529d5d3a10ade072425d885ca75314ec0b153a78182048a9d2c3f71eed4e860e4856f0b8212ec2de846f27324e829d1c13f05b24e5c73d53a18326062c0339365273e16340c04e8384fe3a0a9cfcf811f060fdc73d539d82720b626c2cf73025a39ea16cc1c9048a3612049c1f90516024a093c0ad036e049c0c9803305b2077a90ec1b724394e6e0db812f243b4874084517f80c60adc145917ea73315bc0e491670a76217a827c2b705b541068208641209d4e5e05e811ca72b00f407e539385e2012418753918022005c38e52018cb6480230fc61f0bf94dd62e39374a71f19ac131538d816a047a796c58d1e5a0b5a5afd38d16be0d14565538d867e0cec577538b822e05829c4c0ed062516862bf85a0a70f185c98e9152a19f08c4867830ca70b08c49c1c65b19ad4e06992802701b20c3a30bc5cd07ca185a1dbc65b046246dc87f85df06220edc02580d9004d4dfe079913ea6fb1b0c35b84fca6f71adc18645f9886e1a021bbc3770bf10c062478300a6f31b7454e5377a1ca12fa2b0c5610dd948061729200a6eb18ac2ef53738c6a45829b8c6310c6e35ec9afd0e104c94d760f1839e9c2f385c3224743838a1d0a6f1c5691bc54d5e38887ca8ea319743a846f78caa1bda1aec2ed06ca0d729a5c3f1214d4d062b4870e9fb70c6418b8fdaa673034425753318d821acc198532f8dfa497a994c56905ad4c6e1789172a63318dc6bd4bd797ae1bb2985c65f05c61a5a977c081056938763318dc10bc53726106828695bf372456f4e1b9c3a386a160c1bf0581023618d808ca557049c98546f38dba1bca3c3c07d0f0d49ae2bb92aaa33b196c9355001a33a4002702c6651c091fee33087faa0f7159c83d52c98ada4bba8c3c66326ad219e2b488668dbf1b7c9644dab80a2461a22cc09f1b55115e22c870d08ad4c562fb8b531532090a985c1b726951bce29986f2a60b08dc15a52f180960f62913c12323970bd418750d58cb618d42ef4f4b8a7637a279cc6fd1c270da41bf4e118922033425591370331210e29d90d4860321843f784ab17420c041e291951085378628f852519350cb61968d070caa31f2196c64f0ca23202062c65b0c6a03141188cd6818b196c19680c500fa08b48d040c58cb618d419680c522fa122434a846d2635314e234846308a90d6e08c835a90a31b8c125882b82320cc2062c0c522fa39320d0d31d2651031619685790c6a196c06283d123950316196920d0cb618d48db80c50bba1afc2e48de10cb618d406285dd0b921b0435f91b5236e0cb48be920d004e035c42881a1018e044c08a854107d248ac70841a181ae196c31a85dd0af2117c05e81a1105615040ae482b8d661afc32d8c53090a1152062c32d241a196c31a91b7079a031435f882b1bc3009c2bc817b085a0bfa415c0c50baa171c36086bf065a0f341e2865b0c6a45f43ef80d710a2378406381131055378635986c1017a489c2e3882a98a711a4235850290a31acc35f8505191204541ad481d82260cc21e0c11722261b0c40d40c5865a483432d8635236e0f3401380d70af22144196920d0cb618d48db83cd004e035c2ef83c522fa15e406281ad03920f042a08c89103a4c74089923b02be0944198481d9c062a1440e93311589207654291ff09ce4c2c629931514f6194c68a43c1804e035c1e284a1022a48ec063835b263a141441583e70ce23ce2062c32d241a196c31a91b7079a009c06b85df22fa15e405e80c50a8232241e0815f02ba096c0d0845b08c620741c2900d1e96384240ec5791bc10316196920d0cb618d48db83cd004e031406180bd02ca45f440e935f0af20e146f0c0130e1d20ae415930b1bc22f0a40ec635078a45f420d846908d611b479c933b103a20ac9858e1290a312940bd874910a206c291dc6b50d6e031a1e0c0d70c6a21441e081b104b602f40af520d8cb60f54935517d8c6a450e32d9162865b196c31a832d05c24582809c5c7201b1b8c7bac24b10b5378619b8b489203020c0d9432d8cb618d4196857722c646dc9b78745260a4c5c38747458b920f3c2ee432d8cb618d48db83b5065a46d47ba85c70e8a08cc42489011bc20e1400992d69bc3079c3ea490187b20ec48909163070a) (ReplayFast.packedGroup 6 0x493a9e1c3271e191e3e2378f170f1e4f062398f22a77701941fa8f2107d63c541308f11277e4ebc78480a700aa06ec2cd917b0eca4eea9dfc2b927694ef615c8055015211cc2368f1f1e3201949d78f090376166c8bd876507d63c549ddd167024a4ee61cd81dea7633c146d7c14f1e392ade0918f04953311b478c43939e260e4c1c047c584b205ae1fc8f20821b199c0b58a991e0a098478887c5024a4ed415e85f70636090c3bf8783040a1f1c6d7810c8f8b01748b38f1502d600fc78593b507570eac2fb87c5231e359a54ccf2302d6052c8b38f1504be0174785801b04c2096404a8f111e1a2adc18a83ab153237b20b5c4c9276205ac78253b189ae3c7c13084651e224ec478d416b829605aa9dbc2611e214ed612c8f0ca7670e741c453b187ea1e3c79053af87ee0fcc1f58e631e3a0b4478a478f8f1e4e829d6c3ef1e292d5e2f4864116ae135c2658f051e3a0fbc1fe8f151cc6053c8b348cd80c623329d5c1bb2753119478f53a580ca38ce2308f188003090c38d91bf000238ca9d1c2871e1d02360468f04a7430fdc731539f88d63c7a3c7c2bd0cfa02a412c825f1e1a3c2c2fb8d6707d60fcc9058f151e3a1e3c168939d85b60e6c784539988ca3c6a1d5c5f707560f7a9bbc2a923f536066c08502a683130489d8100a5834b0477283f721454b061f583f11ded327e64f895d8a3e14ac292895c920b241496083470686306a960caef06922c325f8c36705de2fc27e8cc4d18020dec5db44e189d613843624ebb94f6294c1bd8a68927724b449d894c9b13362475d81331fa136260a18d88a3bb377413551bb985227dc0688afea35738544b25139a63a206a897d12f2272267c0678994a273032c0668a2ea25f23d446d80d111dd24f62bc8454920b255c48283451279449e5a08fa6a1eb43d47db843b1e3543d621e84371e31388615280b11c42266a83bc1170a81373e02580fe9b7b0dbc6e78dbc9fb70dbc6de4d179fb6345a70ace1522de2702823c0c302f93f1e5c78beb06f630aa6bfcbef17360dec61b4245848a4e746bf4fbb87ee0fac7744fb3880242aa7d6cef907fa42b27c4c65122d53e1e24a91b09f030f148c64f7f82aa09aa7bec47d0b4d3de6247850909552e4624880cd095502c65c880b09ee70b8434b4ef38cca43d2389c6b70d82184230cc2df0e2505de036844482d318741fe861882cf059c0b481769b3b17b477940af9b3a02ba6f7c6b71bdd244637a815512221bba753c56705fd1f7e33087de9d47009401182fa9d2719842ee4e8d845246426e0c57507a237043fd4e8b8df219441bf4e878046128c0be87489d07020415942258b9608943fd4e8186ea0dfa73dc1e70b7528161b98a049cf309841d34e338e520162705c45125b5379612682629b472c741a28c2c9b0b00ec0b14d21940a033c4df4a97804209324a1c1e302c5239e83b898091c70f9c27d45f98cd217e469847e388f6215a3b3c043010d1d4e37e91c48e5b0d144a14713845a198c15a463d845a198c2ef45ab8aea0f4425f41a18342009a2c1c65b208d15762b582d68ab718847054551837a06d474c44cf8e1a06ba258c49506671b9408b84fe86531bfc9a042d98da215fc89342c58ace15cc0bf426f8aee4dda01dc03b0105078624a87e283bb32dc2b7852d03b7012c25f41819b16123c8974175892615420b8c11702bd04de33085e4826302dc05d831c824f15dc262410b8dc24b0430b802681ab092c13240b38d920dfa057c0af1e2d02c678e8f8503163e42057cf8d03163e02038c12f027e050475340038392000c2b784bb10bd01be106827e8007000c09c80992732042c0339365000600cc2538595071a049c03781c9275232dc2b781e10ed21d9c31e8e3301aa02bc03880ab016212c405985bd023a3a5c9d6817e816716ac9278ea51d2e10e42ae8ea2816315bc2e085bb0ab6239c74b406f8b2a0e3404c80030066042c09b91bb03c1000e0e49399275232dc085856f000601bc0e485bd08de00ac058813f0ea502c60da81b7273e4e5c9d28f7a80df15bc9cc810b196e07249d480030b8216f42ca806f016239e2037ce8f08de3a2c1fa8e9500aa026402f838d272e493c9cf8021015606d40ee87670eca46ac719917b02e202cc03780351b4502ce144826f1d0502c62b79399021607249d4800300ce4d9405980b107a2238a058ce8f016216f2059c10305b102c621c846b1d19000e0e493992752019c9b28cb7021616540018165272e156c2d580b1275e02cc73c8e9309ae4e8c47240b3805602641c681dd0ed21cb46ef40b1a72e118c7458f77005606dc0ed4003996e118c0e493992752019c9b2810b0302000c74584651bca3ecc23085831f59000e1c68099021616549cc8cb703924ea40c081b503ba1d9c71992692356019c9b282c506f202c400185ab11ce04c2001cd211d26118474683af0a9a10a40b98175000602cc107806e81630b141c68099021616542b79399196e07249d48181036a07743b38e3323561da48ee827500ce4d94015807100de11942dd8de50a72118405883330652361408e80ab02e50cce7be85831ef102c632c83fd07f62a5c0588333025a1bf41b387130db2471447542c5871a02640858595273232dc0e493a9030206d40ee8767235639ec1628e8082633a4473c8131099e2392740ce810162))) (q (ReplayFast.packedGroup 6 0xf7a054c0a91e4602f478b81bd88da11cc2338f191e3e182c78d40a9817a3c5c0548f0d0bee005c78281bd063605e20dec0171e0a02a4786831b017a3c5c00b8f05037a4eec03080a91e1a17dc38d4179817a3c5c00b8f0501564ef478d846508c23c7c1c18f18815302f478b80171e0a02ac01080a902f24ef49e48f1b1e22119c232824d08c23c8c78f831504ae3c6479085e9070505e603080171e0a06f49dd80510152112410280bd1e2e02ac010824d062a12043a180c7a7523c6a054c16502f2005c78281bd00c202f478b8051277602a40638b4104a6398c8bd8f0b0e5204cc93140a9815206fe05e84811e2d05e605e8017279205cc7888257018f48ec38986110d7e031a05ec0bd02f202847894179a37202f20a5c01706363c12060c31b1e1902f62378f1f002e3c140e284631e364ef405593bb08d23c640328dab024a006c02e93ac8143052c00bc3591e1a005c8eb8f0f03f6014c05e8f0700c203049dd80a11e2e11bc23484711e3e0b5478c8f230382153432087ed0e3a463c2f583551e42203c31b8b2906763392050c0a11e36006c0bc40a1802e475c78783591e1a02f478393bb08c6119c2328f171e463c7c2fb81c11199005e00b8f1306b202f406093bd02e63c6c231846508c23c5c16a81bf1cc6028404f8f111e120e749e883fb1e3906fe78393bd1e36118478c84651e3e15342318f23012a3c240d580a51e2206fc1308614837f025478480a51e223c349de8f1b08c63c5c2fb8a0d039a096c4b9800d1e1505e61fb83f31cc636bc02e4017817a3c1c0558021002e06fc3ac847308da3c7c78c817906ae4e8a0dfc01702e602f478381bf06b23c340298061277611220b9d3bd0151005e05e8f07037e0d6478680ab00423c8c00b93bd1e36118c23284611e2e3c7c78c854d04fa132c78e81730fae1c649d14173a77a3c6c2328f1f08c23c642a68759083a05cc2c281870b2a074c3da8f0884fb2d4c3e18588802f3c8c05e8f07037e0d64786805300c24eec1c087ed089225d48c7841d23aa0b0426483951e2e17dc1ef801704f90e5626480bd1e0e06fc27984ed1e3e3c742cb810c85830d647868023058217dc1f48f168703179c160c0bd1e0e0d647868021050e3c3c18b8d530efe496416043598c02092c3078f170c02046405e8f0701820d649de8f1b08c2119478c82d51e3e15349708cbc86b3183c78b8055017a3c1c30083271e2606fc18a806127760e0478d87ed01220d641ca93af1e110d66010835927450e0605e8f070c020c541938f130c1e3c5c3bd8055037e01849dd87ed08924a9c0488759083a00e42408f1b037e4eec0558d431a8a11842328f191e3e0ebc2a681730b1210a41c08585099618ec7ed448189024e82307c0bd1e0e18041938f13037e0304089831500c24eec23884691e463c64231846f1e363c7c16a93bd0e8e15344638ce912f61fb4460809119d60d241c04601818202fc0108d47049a180478b86078c12183c36246019a8e030405f8021049a181c79180bd1e0e4eec5a08e6316ae18040e08f1f08ca4f3e1fb8f1a96af00849de80a11e363c44230846504ae3c6478f8f210a9a2d5c9d146019a8e181c5a08e6300aa018430093d296833c8c02a83db00c202549e782591e123c4479081b5073602943f6871f16814f4e8c083fd005e3c841298f0a8c03351c09281210dc21b1430083fd1e414eee9e993bb1e460b0c9ead1851e1d4eee233847108e611b478d8f171e3e3c64305c3f72776398a303c6070c154f4e78682bf23ae3c3a9e1c2c70ef7119c79144e18ef6351c104820b09c23c7420682591cc51dee01283e8848317ac16382410f0613343bd53b180ca11a478c4dcd88de3c7a6b2c05100a64f0c782401584ae4f32006cf0d03ee3c5c6b2877f0f06482c8c782050f8e00540068f1f0996135c9d8400d9e1a3c5c0fb8d650efe081490582c7024a014c04a8f0908ca3c6c9de816b1e3a053c9e28f0512ea0c6c006416b87e63c5a00ac2c70bee014c04a8f0907be004400a816b1e3e119478d93bd07e61fb49e28f1c82d7049404a8f09037637344ba8f05014a053c7888f1d04c205aa9e8c14d0f094f3e13082550c294f362078f20a77b028c05393bca797007c02e53c9814a02849decf09012a398a5a0c2bd16814eb60998e628f8710743e152698ade13126abc13f1e112d0633d82da8ef70b1c33647478cf219f479082571e21120612c83ad87ea3c82084c77f241608144ba800d801a04220a5c3191e0902a62338f1a812b0254790814b05a23c7420583f9015108fe2318f1682973c5404a8f2107de1004054c10d1e2d025604a80a91e2d04362318f1a81530434791814b1e1a09840548f10829708fc12c8f2102960eb478b442ba75e3c6a1d6d10907f23c7211fc04104b23c840a593ad1e2d052e2318f1b08163c7416884011e2902a623393bd1e3502569da846908c611bc2388f23276e0b1c12f8f0b03ee08f40298f1900ca3c7c78d80a90cfa052c78a8b41012a08fc3bd8783241649a42158975075a1604240414b9e1607dc11e916702960254782823f231e355a088c4711e45025618a8f0d06363c1404a814b0e8d003e006800f022106e60db81b9278f3c141938f12956f132426b8ab68f1f4eec78f82610f1e3c429e2c1b7036a3c14783814f09d24e5a927cf1d029e) (q (ReplayFast.packedGroup 6 0x4f240068e63009e000478b84691e321e943c580071e3611c4791867d16e9001e11f8001801a398c00783fb1e3a00040038315002e3c14091811b09d2053405e8f1e802f001c00a80c0800f00040638f1b0022005478682b908ce3c8c0038017262a38ca00bc125001e13240828038800f005478680c71e3601cc0068e6300220ae412191bf0e521e0c3e3800127920fec78e800f00b2001c9d583df1e12132495a8f05038a4ea2000c0151e1a031c78d807300220ae40068e632792003c00b80510992048c08e8315024a0002039c5f70ef501460638f1b0022005478682b9279207043bd401780220054786800d002d00e608e8f04802b005478d84611e32014401c8f1680a300540864039802a3c6c9d480151e3600440068e63001e0ff41fd8f2108ce3c747918039014206ec0e28f091e0a053408d4039857a0ebc03293c9001a398c027800f12ea1fb48ea8091007236a41ef8f05156e0c9c18a839280730af49e48065001a398c02792a700721e943c5872904a63c2c93181251aae0af42db8785071a0b6c33a8669091610d42124015801a398c9e68015018e3c5a00ac01127920034731804f001e1814129846f1e163c7c01784711e46138415e824d081a0c540508f1d08d23c6403291e701524602008c0731e363c440088051002a3c8412e82571e163c3404a8729237e359c0884095801a398c9de800f24c610340928133012a3c72039cf1108c6004678b8051002a3c840068e6304ba095c7858f0d005e06f47918d670f0646fc3e387291bbe3c241fb8f1b08ca118478f8f191b522d4c0088f0480a3003473180511e1a01cc78b85f71e46119c9e74073821a003473180511e1a179c9de846f08e23c7c79182c708063c541d883e9081a3c7427680731e09031e00693a08153049404ac1bf1e09014e210873080a302a400ac00d1cc6014478680531e2e118c00a8f1a80a700341fe8e6280a30254791800d1cc60ff478b84631e3619e412081fb1e1e0a8c0fb8f0a801b014c9de8f1b08c63c5c0638f1104b63c2c12a8f0d00a23c8402993bd1e36119c79185eb1ace1e0c3e3800f08c2119478c8f1f16a636a42648f05001a0472029c0c71e22095478680511e42014c9e182c71e363c8c238814080a7014479080531e460256233847102823c6a029c0511e42031c78882551e1a014c12d8f0b012a3c242f58d67241604244ba81bb1e3e11949e2846f1e3605ac78e41099e423c342f5866700ca234478c84690c29031e0638f1b08c63c5c0638f1b00aa4f240288f21012a3c249d284671e4619ec15e814b0f164eac8bd40c7812a3c240848f0d0736031c78281b7025e06e40b98f1683730144790867f2792025478481b903be1dac38f904f05ba3c3c144820683730254784859b1b9905ce02883ac818f025478481091e1a0e6c0288f21001e031c0e3811b03720c9c78982bb02e605020e3c0511e42053c0e3410980a23c8400781091e0a0fd478b8d6d038f102c78e41bf89da04720a5d3c9012a4e72084c0511e4204240a0c3f51e2d042604a8f09036e0ae402980511e4219fc9e493b124fd014604a8f0902823c1402881b702963c6c9de826104b2097c7888f0d1e1604bc9df831b021237b20a5d3b702823c1404a8f0904be3c2c0db805127924efc12c8f0d063637b490593a512e905060df84c902963c6c12f84671e163c8c0a08f1d029e13b48b38f1704b23c541d58f0c8283052c78d81bf08ca3c7c0e384c9012a3c240a0859904c23c440e687651012161a0e6d3c92771071e04a93ab1e1106fe007811d038e3c6c0a5c095037e3c5c3c78f1902963c240dd939e838f06fc78b814f1e3a097c2338f0b1e461f1400641bf812a3c242378f1f037604340a5d3b7018e4efc16580951e124ef423b800f02963c5c1cd8173024a053c23781df0b7e1d940df846902463c643d28d65073e22ba0dfc0951e120e6c09281df0eca4efc1658117037e45ec02993b4837f22c40bcc38b073d05ce78493bd08ee003c08e84ed09e63c742df814110f621e48d7414b812a3c243c78f19001e0fac78a804126a201549de8d4707360fcc78e814f04be047478584ef09c645fc1068f0e818f0254784800f0b3616749278f1e817b06ec78440a1838a071c9e3408d8bb2098a00bc08d1cc5004600784c9099604740a68f1c801f003c78f8011017a3c5c00b8f05001e3c7c05081b71e12119421540a1802e3c140508f0d0636003c78f93c101423c3405e8f17277617dc102871a814306fc00780c680234ef49cc400f802246e40078f0d002e3c140e280bd1e2e135c9dd80ab0142465c03193d4814302f40a58f168023003c78680bd1e2e3c4c050801102974ef49e48f1b1e22119c79181790bd202a612b8f2080233c4c05e8f170156005c78280a10e861d543e3800f1e1a071426b80a91e0e030c9dd8021232e00441ef85e7049a206c461400f829602f478b81731e4617dc00b8f05038a135c9dd80ab02f2003c8cb4173839a3c4400b8f05038a02f478b84d7277602ac0b982c1232e09f418a831f1e124ecc78942c180ca2a6213ec173002e3c140e280bd1e2e135c9dd80ab04f9073600b8f05038a02f478b84d7277602ac9e481cd1cc60254784820504fb04bc52e42058042018c9d141c18bee07020e6d3c9002e3c149dd8073838a01ca0e0c7af2722) (ReplayFast.packedGroup 6 0x1ac2ba800903220b0c328831f096e12e42b4856f0a0a065c6698cf90a6211e419781ed19f2264c0e8835519f2264c0e890210faa122a1aac46908661184011801f1f1e406480d817f010201741f88d96865f33e44c981d123fe07bc62c8dbd1fb611846e5419780d615d400481910586194418f856923fe12e42b785050a7a14bc4b88cc503a211e4197913f032e2c92197c97117360cbc19c8b24865f0c3c18986b705ea1bbc08f825f05b307b412242c3990a14bc632419180120c7c25c85750ad215bc28284c90b2606446358c8518e6124c29e857f12b207441618b8109ba1a2c40a85a0858731cc4ac81d1227e2c3c06581ed1f25065e365837314e106462b78569001201ac0cb82c3063e141426481250a8e0b6466c81d108f219448ff84b903220cbc53886cb227e2cba197c5050ade15a418f806b032e002416184c9024a151c16c84b9174e0d5419c8b2e85b3107c24982d90afe33c4197855702da2fea1abc76f07d10cbe36a83dd0b8a200434586af09be156c0838cf711822ec216cc49302ea20043ff868b10264534678847903a21692161c50503320b0c29e8ceb1a0a107c2bf849325364532161c4c912f6239c4c3849302ea47bc8a6419780d6002425b85690ade1c342828197033236e423c921f19d5066667c853d1301065e26481251b72151a035c009063e12dc2ba85690ade1c342828cf318fe339c685853d0a5e2634666847903a215fc24985a5102a1a2c8a68db919fd002618f856923fe12e42ba856f0d8e00246798c7f19ce065c4c681d100d6204c33b8c071c26066455f80cb01822d0a0cbc56919ce15d463f856f19e612dc2828531199a11e4368857f05b245743118d09236a33fa035c5052495002618f80090aea15a48ff81970e1a15bc25c84b7200a01ac4ac8341068e0b0c5c0406b98d61414298859318ca1b442bf849300d60b64376884d109621543ff87f70be20cd426d85a103120fac7d541978ade15a42ba90050d8e1414328841f032e25ec2988cbd08f21b447ed8c41065e29c48e281c90c4a1f54674432f86d22fe20cbc41f0ad212e40cb400980120c7a0cbc347165e0d0489f8ba6801315a48ff84b7097215d42b7870d0a0a00246358c73032e193c55f8c83018246d40358b0f23661bb442687ff21be31942989214832f12dc25c8505032d0b0e89f8b0e832f15d42b48c6b0d8e1c340358197071e47142f786a30aae05b45f241978aea0dcc1ba8b0f01822a22035c61d0c4617742e38c7880131b1c2b491ff096e12e4282865100d611e4004819114e20df4430838f03a2136442785ef12f611048a885310316338465e91b50da238ac95641918ad20dcc1ba8b2f01822aa2035c56f00d611ec67b8651236a33c4367862303222ac40608b3706e647120c8c6cf06ea4712045c70d05ca4472035c6510ade01ac220806700da022c55840c1846e0302045c56f0e1a08b404580c1189206361a28b3680d71b1c26c837d06d22fea004c56923fe12dc386850508f2063430e919508f2063431186250ca21b1c03584410fba1364269881706fa191432585a706ea0da416180630396074c004406b8ca2017c036806b032229c41be880b0396154c32282c30cda1334953888f002a233a0c8c05f032e0da40c885a70aaa204c2c088250c8a192c16180098cda20b426688d3254e002491f418d8ca21b1c0c68441065e1a8c37691c510aa065c70f432f8ca20cbc538818b22d50cbe0cb81910b4e2044874418d8ca21b1c3f087dd09b2213c3fe881706fa1bb42d3818d0d4643a218fca1f0aea28042b78a1508f215a4508841f0a0a0cbc18f8a24865f12e419789c106ab08c4060432f8aea28042b48a11083e15bc50a850508f248645058531068e23b218fc52f2432282a060c70d01820b8e41f831085bb139c5b242db8a364712163c1550f450b063c085e0857f11f434042bb8cba43aa115c65f0456468215cc65f05c61a72151d32506210a5e2f086c106210a2e1e98dd684fb4e4c3ae42438d461a843ec42418b9a0f94308423f809200fc0af4235846a2cbc3678ce10da62e9c12586d1197a1b342e3862b0c2e08fc98e823304ce01042f0423f8da232f43698ba722a60d1c4bd42358da64c6c5d3420d8cca0ad2102c56f0b8107ee06687d8839b008c00f80f6838f071c06680cf1379071e50180cb162d07065608aaf08fa2a1a007c00f1eba3d341458f58837f28840658b44837b06f47bd813b1d4906f609581331d1d06e62bf8cd082e71ad4361832e82d71b2c3dd414ba582100c77641418ca2107c21f817482230afc466410d80e23622084c635076d041624a85aa818f14c440240c1879e0f5c25e9312817b0dd432c8fe48153193c92140a18cd2188434040958d56170c1e887fb1bae0246109919280e7198c2f140518aee477a027c36715c900e611a80f50621005e3329306802b198c11693748023112c8f9400f801e419414a902c801f0a5c1479028801b1a3417340078a1e146c60f4001801a398c00780011e2e001c78d801108de3c7c0dd81c51e123c1400b92b50029005e00880011e2e11bc78f81c51e0a001c78d80011e2e003473184ed002b103478e4011801a398c02780112792005478682b900023c5c2348f190f4a1e2c0038f1b08e23c8c33e82db071a005c1c38f12802f004400a8f0d0572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10412383b10496009c17c8cb92272095423880890342170c2508259258e118c2378db5078a0f6c128823d00ae444c0f0850502aa14dc29a876d1006380c6a884d11a06105c3e584d50e22214c2fd847f0bfa329c58a8ca319261894327837d060640e22fecdd519be12a43518e2a8bf733546ea8c98882f105c20a862508fe33ba268c5fb1a1a188c36784170bfa13443e445fb8c3e188420b87cb0f921c4426885fb0bfa19a435184a91959187e3678e2f228a187a1f7c3ef1f65256e85490b507d643124a4d33901a21e3a052c0a507364e6a349c6e509fe1a4c35d86c3034124d62b784c69227439426241a1a52e0682481c6ff0d8a128e25284a3004d0e0668c83811e5610f47fb48e99bd6373c2f148e191c20dac1b989e891c32bbc1b789b491a70da41b289be919f14ac289896c919b190c4a4834715f9190e1a28642918f263c62a83431689230e870826291630d1459845518aa23ab40db8e96915f2ea41ee8b928faf1f5c4f347b39c5e1ecc054480b90164432447c327049921ee24e84fc90f3071c47480d11225216e1ba8a589097294451e833911f921160d58d6b2305116e2b8848908ab116c6ed8454908716ac35f87fa907f11f434348358ca20e4a258c495018e14c42588783076212fa419c22d05c249e43b78e0b056920b632786511615206e3278b42902f38548d58a0701962c6a408c023003e03fa405c46f0d25202657689e701a22faa3ebc7d713f11ff60fc81f720851fb68908dce8fd3125446247e18fc2348406680cb16311f864b188eb01a224523eec9f1068a26ea0e1d2c3166906fe0df898e813f027c0e147d786f627520c9c0b310261b241e384790a320e4c2d381931a691f4636486cb15e11f360ea8d14816302c43e3c8e10f8e26fc1a489b28f8f23841a3834313ed1f16244869c8f8718dc31e47bf90661ed23ddc257230a0ab23dbc6d317011ed65af8d328f5f1adc27f47a5868a31123c7cbfd06111b6657e86438692244a31fc17d20f5184e2d39141267113a627487891165158623484fa89b71adc35e86c31b9106662928ad282eb02fc091414182fa0bfa061c0c30305002629886c100121adc1f482090c56216a004c7a50a7614c429e8783024a050400486d10a0a05d4363846f08e20ba41ed8199050e18fa0ccc7a50a7614c429e8783024a050400486d107d211c423184690d860f6c894861318e6066467b4009801233120ccc62508f61e3a004c6c303321b4c5cd8009263a0f5c262419987d211c423185050d860f6c00484c5078a15843098cd082eb3334234846307b633cc24986d10afe136c3458815239a44a463f41419a160664234846319a6124c1f484710a0a0f6c2bf814102ea136c34588152252184c94a41418d86190c004931d098a0a2c1e281411909190e36c8bc28c7f124c37d857f09b61fe43ff884521be18fc321907282eb124c8f88174828315fc23c81408ac3189423f85608c271b0435b927b0c4e418430947a58a621e0c234846f0e860fa423884630a7a14ec36086b707b644a467587a50c3a18943098ce90d36093c93d47a599d61b0c3d28c6b08f233623d2c78f0da232f23c7c5050ac20f1400484c48f1718942b0478588fe11ec633478381b603ac013477f8cae4a32004c57700111dee31c8f728edf196c88e476b87ea3eea3b2c42f1d0d1d662b38f2c8eab199448142418dc20902390c57525750a463908290896314c425846178dc2185a3a3c6e923451d0e2b487cc80d7069c03541dd892a077239ac637219d1cc689092f68e530be4999471f8cbe48ca342c6570d091c761b987be8e371bfc6a0444b8896323a38cc6631fad0a66386815f03e20a641d046f195a21eda0bfc495227a4ca40bf46af80924522355c0f701f6012c433426f8092009c07b8a9f079e09ba0a5c14b25820fec1f983ed1dc5052e0a586ab080e0ffc77546aba136103476f414b829642721abc6b30d821ae41ab468d81da031a33fd26f05b519f633187708cf71b748e846798cc20f443a28d950d7e172c09387d11de919de33087e8857f195415f466d8b8e11cc30846458d921f6231dc5731269183e07381628c1714ec89d46018ae644c22f7c0c92561179e2e387fa8b4b0f1495241fb8d9207ea2d0c5731cf5167629f85808b33147c39a459786ea195c43045898a423ea22c3d12d09bd161637480c48b0318dc37a455784460b022aac56f108513ce2b8911089cf144c8e2414b829642aa270c66305be2ffa26ecdf509ba2db41a28bbe89bb0cdc19d8c5489af0cec5da44d3a4564792266cd051a1a19a468544cb8ad6198421783cd08b9120661580d113f10a861ba806d21de0a82225c51312b511262dc90fd0b7510fe2e391b0885713fc05a92dc81fb012c25d912101f910a63198420884b0bb41b283088843196c2ef441d8de20c321efc5390de90f4e01d8158825304b40db8128876f13a409043ad8df237f21d5c3ab13360d8c4cc43ab86da0d9c4eb439586ea0da453343938d9220d21c1cee308723b821c0cd191fd500de0158035006e3afa1acc01d004203e21aac021004a1f7c939432f84e602a218fc58f0b7e118c27d42c38a260f748999150832f15bc07684c10d86126424d90f7062106463c0823700e501ae0218080801315a42ba800900d606441618197083e33ac2978cbc832f) (ReplayFast.packedGroup 6 0x18742f082970d5f17242e58d208d3b1b3c55c458399f6194c55a445188de19b2195ce5d10d105363c18f4a8163053437480c50162196c30e8c210d2a11442b784731ba10b1600d83d7048a18743a285dd0d7e1ae435986ae829b1ba4062865b0c3a20cc05886e9018a35ac61085831ada11c46cb861d0cb61a7412d824f120e08cc043881f08a220746ca91210fda36e4195861d0b060474238814d0b0611cc23885bd058a1ba406287dc903b1ba430e86b30f0220742a287069adb1b9430e865b016230842c186e9018a241c40f8451076a11c42398d6c9b2f02c430e8d9710b3121c42c4d978cb6187405886e9018a35ac483881f08a230846d88d971b7b0e1c9b64d978dd2031430e865b0bca448408e858308e2246c0208d97029b05343834d978c3a196c2f2858308e2246c02087ed1a5a44840be87dd8c461f7405783fd07ea365c7474db18162160c37480c50c3a196c23989070bbe11c4359881f08a20ed46b6ce35185b1ba47264c21890e02c24a2c5c71ee9241e30e8d6490d3241c1a48af0855b1a8c3678ba11951001e0038c2d0a123082058c65b01620ab440fc61d236e0bc411890ff0bbe0c442e48d2125e10d6e372835a8ea3075492543278a3e4982156cd6b08a235b41a29062848b18742f285df07ae1e020c5cd95096e1c3a058cd6b103e187432d91b7241a36c401183e90dd203140c5875108a207bc4b38245272e02d41568231064e19ac05843278c3a121438342ad8c3a196c8db920d1b6202d49cb802307d217946498327230a1214383866b04aa0ab471042458c3a196c37480c5031635ac3a8886908a207bc6de823101f625143958244928b188c4878345128936c630e8db09b7b196c30e85df26d636e622883869b6b03241c9486987a221a42d5481f8ea2196c30e91b7241a207c08c8db1804e1e041e68d94903f483430e865b103d36b630e85e5079a1f7a3a8c18b0dd2196c30e854907a2177435c87508d3707c40ae418b8316187434d825b090a216234dc6e9018a36b41ea865b1b5618741e6869b0a8211448db8027022636c2228c65b0c3a458a0c5cdad07aa0f3430e865b236e009c08986e90d3636ac2a08d6b018a177c8be86b3103a36c412a865b0c3a36ac42c86e919121504228818b055a0a943118ab89b6307c40b04dafa616119c15c4dad8cb6187409b85dd0d6646743c0881d049e121434e4dab8c3a1d141e885fb0bba172c3c1469b8d3636a629881048d37045c32d861d0d36202c6ca83d5103f46dc6d286928d371ba432d861d0d360f341ea91b7004e12846d2881f090a11cc2c14da588c611c434a469b8cb61ba430e81370bba1afc3609153049e4b1c40f848508e61a6a6c4c46308ad35b63118c4c9ad7171c30e900c9acf25141a38af89acb130432e846d08b5355e1b980d10c8934f61a291d2963f0d1458f4a55868a2cf21d5c3ab1a7a0da41ba8a549aa72cf41a389869aa3006c0414d4d9bc611ac6a342058a7607a41024d47892e15a46a2c141016e0bfa6a1c0470365350637f84970d89348607a8d209a7b0dbc1d544c18cba43ca0edc1db09811abe35784c48f9b0dbc3e6460f83ca183a3d2c7a5166534d66a68c329a674b5462b42a18cb20a82690c0e1004d207617c881c8b1b163416b84610c911e3e24780d10f1e12aa3abc49f0ead347623e8d36832f14ec0cb47c58cba1f12224c4950ade112268cc3c50fd314b43f44449996e14b4224487b8b1621ea68ac41b0ef933be16f938f1c8d18ee19f92fe8b43079c31d85a099ab15cc0f281ad23060572355c70d056904c609886aa994f04cc0958e94886f011c4fe4383870204cc1c18dad086e10f47384ca39dfe04cc7fe420b898a328c10545c181ce15dc0f2853b036617048fd820a994712542a34c93a2ce099a647c0f3268931ae168866b0f3d319e1ac831098ab11ac22a4c458a4607ea60fc6d305b50ace332807d0565301e11482df062609ac5ffd115074d2ff60438d2d008613125fcc34516852dd6298883096db210415f43cb8796456a5b2c0ef264d2d5e715862515c606825a9c0b502390e0e1c18e6c968b0e2c3f34b418c6e4a4a594c3f120a5156e2e2855a95cb3aa409f8fd2956f04cc0978ebc95531a843528bd6953f123c3224a99846e198c66b4a0d8cc243aa3d7c6c30f5d27e60f183a693af0e2c1d14033806607624cdc6c31bd120a62b488288eff19a43bf49998b1634f24bac0f30415083603e820c811b02341344973825e3ad24a4c56f0b71200e32786690d011f264d4837314751dae1b383691355187e2fe8efb269642ba303c0ed104517f66d2876b1de10f4e50b83d28bf719841e885751b8513c61b9894885331acc2f0420b8aee131a0d0c6551a39062e15a8206831306240c7818b1f1d062600081891e8102fe0368000801300240d0824b04a2096402083b100120684268820b0242051c0a78123017e4e9c260870b0c0d082e00483e70343010412c8251197213dc278805d028e045c126835522ae1c2c063400984b209440d0825522ce002465c846f049a082c1aa84950a6213f41c586dd05320544076839f09a50a6689e8531018e32dc14c815c8013459c0d0825500820ec412c825109a211a412490e50012181c1c58012801343943c18009262237a40ae838b1b6113461ec84178cc2367a0d0c04100ba)) (q (ReplayFast.packedGroup 6 0x27c671b837306d627c25aac163016a0582115c07704552cfe00e821f25dd248e369912489af1b3c26b45239246148c5c24a6186762cf24efc9df134a0da453049df86ea0d9c4ef4ad595aa0cec7204ad596d20d1456a4ae7963e30ba563c2e5156b09ac6ee826894d30dd453448b3893a22cc16b87890ac128a68238101061d27769a689dc943f287c1b38365144d287e5208371158d08ee11d890e9433127496491e893071b0c17a92dc921f0c3418980ef2649216642c836d06c6290242ccb4b06ce290a419c33f0682253240cc34516c51aa61798c668c77007c03f462586ea0da451445838df22ef2224c6f9143d05368838a26808f053430e8a990d52011c3128623029a11240588bb501f20d044c144498c4a1aa43118047029a11243ee8ca4889318943548623008e2ad450c814d0b06112463b83750462147c1e3863a889308c42248dac8d53053430e938489af1b443698b94858b0b145bc444985ea45ca193c58b0891053602390630c46189402380b109ae16140a642c5867e30520a6c6a9008e0c9c40c833b0cb615bc162861d0e8a188c05891b721ca05341a389248a03196c24483d10f8a140455092789033188c19380470fb20cec30e865b0e8a188c05886c7139a2ea45d98a4b26de46dc37c8653071e0d1c0138563124a036c6d58b7908f201b469b8441078a107c4148b9e8dd704544054327808e02c43128623064e135c59c4327864e011c058861d05c208b49af87188d531874323c65f10650d8630e82e510b102fe04280be864f1bac3118047064e372c1b043278c460c9c02380b10d8e18745a18dd1146e2c546ae8ae715aa194c19f8af905ca48043e28667160e0f1c70543618d520d82193c0470c461f6419386468fb3372c6e646478c46011c05886470d522b546e8833f15f249f41a0890e8d53188c312804701620cec5da8347124a49f41a28b688c8f188c0238b3d06c3011c31186250162187419d86c716aa2e1c5da89cd1766292c37e82730cb603441a2865311221f645b485530d52191c40c42ef85de09cc0b683609407324c940492984920a0c10843b38b8e37b207cc2312321011e02387dd01f2189405883b317811f763ee880f0f3345cc34bc3cf05e63482338c67106764ada338cad9068e24a21e9c577227a039c0f181b307a606b21d9c33b168d05a60b48da11dbe100477540f9a4f6196c30e80f886474c940b5cd21061d03e63388696808f00540238e150c4a171c30e816b253208c46cf8661224202c45c58a9101f2464494f40f98c4a18741188d9f0cc2316c2e39299078a02c45c58cab0df21b1c5018d3708f20cfc64e80f9184d05ae0238e150c4a02c45c5833b162d011e0b58231008e187470a816b05fa1894191851f25020f1431d823d847a0d8c1b68a64847b29dc1b38bd2808f08f40b5879904621ba430e92811b3e19848908047003e0ecc0f39191105e16844fe8545099e1df40c2479982d608c411e816b1c2a1ba430e92811b3e1984245861d23220c34189854901de4cd46f7870704aa2ffa11ec61d1c2a05ac17e8625064602c411e8231061a0bd407cc61d25020c4c02580f90c230e2c69343238c9a2cfc6cf423d8c4a05ac70a80b116b236d4118861d1b3e1984245928122420f14369851f0b8e1ba4186831326f61b0c17480c9009603e425793350fd618446f78799047a376c1bc84730646040c28185410e0e09546944ddb874247f412a87069b6b293c1ba89d096b3147c3128e150c3a08c494083c50c770c4c6dc8db4882f08c420b44d18dd218ec92a416b82d6385405886e90c4a1372023c4d125e2011c9b24abb81f600022b6c6f9032505ae375816b1c2a02c43128dda82d738543128db901622aec2e3861d1cba39c45a3834706762ee4527892903c6194c8c68ba30ada0e4c06481ad16b205940b54e5d9c2a18946dc82130b8e02c430e8e71168e397419d86ad1772293c4e886531aad39c61e283c71d2634565be833b16152aee30e92811b3e19843268e150c4a36e468a8aba9bb7376c5a34e639baa2caa6edc371241134560588b4706760d1c49481e313ad2aee31283c515761f263e48ddb06ea26f255dc62501621b1c8c68ba10d5a123c55d8e5d161626f459081931a2a2cca72ec33b09e2274255dc62515761b1c8c68ba11cba123c5908d1594762c2c4de8b2b1a2a02f272ec30707252aee31286c707260c1c51d8b0b137a2aec9144e218d4a12a270ad27b046238547104e33868a28e2710c0b12455387e5b18345159d1a5e34b824f0d2a118c30a478f86e61e3a0a0c5670281385633892009c270dd41b889b09c170d9c1398ba10d521f3a6fec6fd0df2298a6fac03b03652ace1e68e92905b20b45a145839566160a67dc6fd0df22f4263acc7519f6194463b44a189420d6a6d6c6611b5937b61e88e929ba318946e847dd84621f726edc2fd06e21f226b5c71b0b96480a610c49b10d1182e3058050816318940588d6b184137463118b389b9f0b7c4174ab38c9e195c5594dcd946e0d9c5734c758c9e195463a4dcb86e20d945304dc98df233fa6e1c375072536e637c8d089b632c2c5a1841f1655365e1b8836514c935b61d886929843188c681490784960f9c6b948698466088c013421da1ca0532029c0530439207e0f4885e88a3367c38684510b79207633193048fbb) (q (ReplayFast.packedGroup 6 0x436402388330da6367c2bb80e70dd21bb44268f5b1b420f446e08c210c15368637c86e90d8e0dfc0628bcc9b3f1b4c02386ed10a6153c374833b018a29645428015127d365e289894e91cb144c472428b85160c3a2f3c2130bcd35ce992830c9ad30f946a6c54925b934ae23c8b0a81e303c406f8780802f36649a8801699270054116866312b90dbe1b7836b135d323e1b5836d144d31de0368c3894ef194c3278a7698cf194c43cc65114d5071e43c81c712c130e623d84449547304c5514be188fe200a5e9c66126e92f363278bc78ca23062545ca8b15f129b65e3827314d90bbe61c82ef17992f2633482be972b19445be4ab3972e2e543bf8a48951b1be41bf8a438ca619445224a418c6a49e24e1c36f06c6270a4cbc36f06da265a10bd0f1042d276e3298e80834319a40d0495d855e0ad4870938e927f2bcc57c835f15f91abe54186798ff61abc6e040398e6e064403986c10071140633c85008c8f18d4323460f8a76183a3efc3250fbd237e1b38e128f9f00bc6ef477b8cbe1dea390c70b24790c962e48ab282eb0c940ba469f89321c820b3c06102cd19fe37c87ce8c47146c33f45a58dca4e1a161c6230585090e34f82428ab7193c70b40a18c9e0282268d359268107660ec932286bf1b542ad43538c560eca149c3711485085e6fc89b8836f11ec871411da636134406e811d19b606dc00a861117ce0d9c0ecc51f0a4a2a320dbc11d01ba06dc117891f07ca1b84315880f1ae638a4233838b1bb506de08e80dd19b61ba40db813d01ca078c308854102ea05720dbc11d045e134448f85cd19b6011c00a8a4110b61bb442687110c564a642d2880e823b4c6c08e8505002a037426881b725ce25741ba83670b42147c4ed41b7823a14140db85c703b218ac94c41d984621cdc4078bd307ae24fa0dbc0dd023a141400a84d111be16844b3411da636037408e823b00462f2437481b70dc2127c1f292dd168a15220dbc01501ba047411d8025050a2f241c684d1008e1ba447885450c5641c47fe8231030e0bf4189903d052607e410b877306be0d4c8058779034640947b8812f036e00d40ec4bc994b2047608e8b6f8c56171c1189299169f203c025874e90b72d3c1b4885a969f276c1b3899e94831b443698a4906ea272a08ed31b0462047424a86e1061a0c4c1798d2107ca10ac4f0c4bb0a1524fe370842b07ca324a478d38d2396047a08ec8f10dc60bc4125913f0662038408e48f189a2005446f423d847a0dd41b389e091bf23c41ba836711bd23c64788a4106d2265a478c93f06d20d04478493f8682236a11eca6306d2269a06ec0dd09a2005407c83aa81bb134437480dd002a24fc11e850507562d3498f89e906da0d9c28d8bcc969b03cc6e34a818b8e3e1a11ec4d1002a24fc5a7804714b21ba42a4862b0b8e08c420b927b253240f4939823d09160a14862907108fe11ec1498a8094b303cc64781270462499249fc01501ba134452c8b4f169a4b9c1b6851f0a5624fa5a7c0150756134252cc23109a2005406e83ab169a27a4023875d10b21b4c376884d0e2218ac2e39299078a34ac25749e993d229b41b38bc693d30db41b18a588a1718ac94040dd89a2011c00a83ab01ba27a4282850b169703cc64792c494df27141ba8a4294b72d2c1b489c491bf270c1a088de81bb1b8c178824b227e0cc406e811c93d30eac42c89e90dda2134388862b0b8e08c494c83c524ca296c5378367178e362c5e44a6fa2b2362c5374a5b86da0d8c8ac8d8b14b5173e29585ce882f18ac20b49f3969e29d41ba89f2969f0db41b789a693d31b443698b6f06c62d3a4ecc9d9178a0da44f44bd197c22f441b489f297c30dbc1b189e0976b14ac289896a93b30dbc1b189d889a300542684929808600f43dd8262907b04046a6473d8d7a2222268c0470dd218ac2e38231253249ec6cf83c50c9a198498d873d01f24e248b9937b062634b436180c9176a4bc41d88e290cce1344336838b1a4e0e848fe83a3059637cc644883c89a318ac71486670192367c386864d24f6011c268866d08ce16e40a98450907b1b1c1be883d1ad11346363837d09a20e4c39191c51ad21b4c3418c6716c11cf631582311b3e4c6c384864d0b8e4a6402390270e7a203c8b9937b0172012c3618929266a0f3c714866d0e9e119c324811b12ba140c5f04929a64a24a4013473da63620ca25ac6c50e7a12d4978496598ee47124a0c51f0a5625922e7c513128105ae2e7816a906720cc97a4d698d8e21848e287ef0d461b4c2558b8a9a531ba428289671bd2112a655c5130a3e324264ed0272389324e99a90f885171b0c390828a98ef473c86c4c67859e291a622cd2121ee0c4a145c2f31a420a2c9924c15a0e21d0482e4bffa38a1a8c369892d171e31144ea491fa64a247a5f0ce7d23892f4e361849b179f126487c4bb58dfa1be46fe8d6913c201b45f04b51845a0b7c1354a8b86d60d945e7450b8dd22a2c1b6850a95d3039c2bb81ac94cb365c4f1cae906ce28ea4d8c9b11cc22bf24d8c36306d62ba24d4c47323d126564ca89e306ce26a24cac36906ea2992113c2270d51247e9c0802121f10aa60768cb681070aa4041462583d21d32117c22f16a114a6312899506ce26c2291c5230a3614a448f4bb395a6146c5664b9f81a23de25acc9d1067626f257dcafb0951) (ReplayFast.packedGroup 6 0x139e3038007008e2a14346851b16be00542738ad51076213c6a5451b8d1a2ecc28d836b16c11a365b3836b15a5181e4198cdb2455166606e84d689cf1ba40ad801509ba2f2456a44c18456181c1b7c36f15920dcc4e242a99386296a115c99714dd001e19f82a909ce08ac00386d31066011c53a859913e613041458c2508b6313c67d851f24bd130611580070b3227cc53a82a909ce1b4c41980471eae065c6128cfb0981139e19f84e70456001c2cc89f305521b4c419804714ea310c67d828b184a0b6c32b8109189d0a2e076828a89cf0cfc11580070b3227cc369804714ea310c7ab84e68b3320cc07c82a889cf33ec15fc525238908ae419822b03220aa2115c33f057e001c4198c1709ce0aa43038c25045630c429a859918761a3432a8647189d1a363038c251aee0f145e8926c84571b4c02385090e4a08aa273c2bf000e305c3698833008e310c15482370c0e309428d86ed109a1c44346882719f62f4436082f3248a01cc32a8c4f25b61c7a188c51b0b4d0afe4198e8d0553001c56b41bb88fa195415f8f7d1a7e1a1c15e81bb2359001e19f8006806719741544007800e48ac419803309ce0c4437c879f116629dc61583ab0da6011c26048b390660424915479fa4561c6607c8832862320cc019922b032308dc15180e901b206441e68d72854708dc332831105461b04933468d819203a406c89e9095d0a8e11b831105461b0470244e78aea1a32260c51f23890bbe23f88530e46200a154c5350ae2122462a910082b70054116803b85c21c6431a935e80670cfc60e82ef09820aa454186f900661b1c1be855302b603744b24033800e00cc1778833055200ec1d5415b800e00cc419853505de0aa42cc803b8a6a07942b980e50f3e06b401d815b230614d43be858b08c24bea260c83302120bbe19f82ee85530cfc15442bba0961df2154c007106600cc29a86f90d8e139c15480f90b320aec5e6837d0aa603744ed42bb806620cc15480f905750aa627382a90df21b4c02386e91cb22d7c28f84c089cf0aa40038833006614d4369804709ce166449789d90a3e1bb428f83c7109a1c446ea8c408b33159c2c588b289cf20cc74680330552001c3698833008e1ba4062859909ce1bb22ccc535109a1c4441288e1183a30ac2cc8c4093d7309c60c85991879276e4b28c1c91c31df42c5849d11c226c62348e3c92cb310462b928f189923863be89b125422a2a273c51f1cb10aa6019800710660aa4177c33b160100ce19f80330dd24bfc2738c6711c220cc0038033075614944f78a730df21ba4363839105ba180c0768b7505dd238619f80331066001c89e925289cf0cfc27380330dd24bfc303883289cf00cc374852505b9065637482dd0a363962019c33f0df21b4c023803318ce06541d591c4832b20cc07c803318ce1b4c0238a850df24712019c8330066181c27386d3008e1b1c3768a2b109900ce37c86d3008e1ba44b286d3008e1bb442a85f110a61c8c42687110d12139c144800710660494470819513b627ac1e38033095d276e470819508f2198c419853113b60054116864713e24d3c24580a12176107c61e41959bfe2bda019c705239a11e49258445032a00ca4edc6630651139e4198e8d09cd24fe6068dd51821139e37c86d3008e1ba4376884d09ce24fc9224965a38a24fe32887b489cf1b4c02386ed109a1c44003883309ce1cf449f8dd5078e2bbc1b28bc4927f2f2c57a473d8cc635e2019c1bb0065139e89e8e3e898319448e24007867e001a15dc73d057508ae11b89651b1505ee28f8513162103063298a3a8167196c31a822b1235001e369800701821304273893f1066466406e86f9008e1b1c376884d145629dc0bd83ab0165139e273833b15e5139e02380070982276c53b90010df21b4c27349db8982005436986e90676137456a8af30cd20b0e2e282c2898320cc08484c092cb3de41e280c913b601ca260c0c1000e1be4369804706762bcc323845b2002319c273445b8cb618d422d846d09810aee32f882304520b8415d80e925dd24fe0cb88328183001c3698833008e24fc06090d90df21b1c376884d14560eac4b2810914ed28ae38882371aee0c3418983c505ea0bcc06480e9004e12bc1e6892f1d163032060c93f000e1be43698833008e03b401c80c107562592084c10904621b0486a49e9878a06424edc6c1104d030601c828b18cd00e606082370072209c7ad83d7264924fe00386d3008e1ba436390d9067626cc376884d10a61c442a789db145636d400a8e5913d224fa4edc6f913b527a6374865b0c6a46dc42688330d8e2b7c3a28e8b0f0617ec3da4007906603e4003417b94da4b3c3d98c22800f0cec419800703ca1b4c02386e915e6144c6e389e91b42198406284dd1c56213442987110a9e24fc2e3862b26ea3a4c19291b7046621a41e280d71baa2b440bd84a32592366c7534dc786762bcc36985130dd22d7c4f48da11b571c949434d9f864a43dc3ef49e98ae60794073853b2499001e37c86d31066011c3748d9f000e0cec6d586ed109a214c388854f13d2368416d865301f236d66da8a2a9b4303e472c49e98da6367c00380470dda214c2a7884d0e220cec41986e913d236847468db595e6448c1168015078a290449f4dab90661ba407c82dc9b4303e454249e99cb2039441189e89b3f)))) (q (q (ReplayFast.packedGroup 6 0xe3417e825505be0a0c1f18611191100fe09280470dd20e3417e803f04b609446878c890a8208a43a6891f0046417488f8123182a0c6c7fe474d84a204941c682fd062a447c60a451b873a146c39fc31302a239e228dc25f073b08c418980e90eba016402386e90d8e146c0f48c89073a047448f92f9109a214c391866f07421b2637c82cb05be2a0c1bf89df132a19a4341466f8cc20f346ba439d8a3608c418682f30eba01641ce811d1bc9146e02c82310eba18443ae86e90e99016602c8231061a0c4c360851b0e9e012c2f0451b84620c4c18682f305ea1b0436180590e6a03a42f08cd726a24cd438686611a8a146c0aa8151268e21748b2451b8626146c0f4815309161c1a28dc75d13ad0f8e7fe905d063630521cbc3e31bdd026647882f10a35016639a861d04620c343ae831305d201643a78545089623c401e8b6f013219cc2668fff02663c0204cc6f9131e25bc4b189850daa123c1ee86c90b8a19a41bb405984621d7418682f306261cd43158059074e05446f24059871a0bf4092834f0f3a0e5c117830d05e60c4c130825705be0a0403f805902a607a464487fc80b30e3417e8125069e0e94397866f0ed21e741cb830d116616546938a2902ea026402c8097005e3ccc7a28f470e7e3c9a459cc890a821ff62668673207e3c043fe802f04351d362a0874c903b0c4c07481910102207243dca5714fe267453e8e1111e521667608ec307d63afa41acecb1d8e0fac76447dd861e05d40ac47bf8f7e100c1fb90508f7f2ca482a479b9ea2100c7a7474b9cda39cc1f58e6e80eb3b2c75780751d9d187e189803d0e9d05a677b81351d49023e0b4861e80b30d3c3cd83a5237e1cbc6ef8059012e023c79d8f251be23cf21a8c13306a23a7a2a8c9731d3d028e1a783a50e5e016404b80a31eca0fc47b1407580ea3b521a8c40307e23fc20efc34f074a1cbc6ef80970fb902662a8834f0f361d2c3df83510132077a148c291074120ce025804d0625209e12f841d02aa0c4a1a8ce651cd60d4473342d185a20e9a3eecf4107ee3cfa3dfce991d620d44756459988fe16623dac72b00ba03d4189477f8bae16dc1d3825d0e6e0c3436186c105e6311438fc46107851c6638c85270a1a25ba38cc97f0a2a330a322c3d1091506e60dc8cf68b9b1b041e1416b8d8217340b5462384e619fa303cd0f0dbe14fc20e825b0c4906e60dc8ce88b334a74343451b861a0c3c02491028a13123c284450f99b632b494586448a131bf41b486448983130428c8507197d13066fd8c9a86df11ec1e38176858b05445f642c38bb21a5c18642bb9a0e18843ee8b6f19f90aa623783c2807335dc25d8038852735dc11b8b4e85170b7c411822912521d3a121c6e50a6a045c43d40338df2193c019422b8f024c746a442259a062ae40db8c78808b37041e885750cc2117c0228913044a01fa0adc6cf0da230ba06ec6d1058500ce12191c4800f00cc0038bbc8067001c01988330df2011c363922b0f3e056c0c8822b24220dfc06e415b8f3e48ac00380470d8e0a2c1158a8d01bb20e4426815b0066143c003804701ba0a4c28f8b61148e1dfc5c342938a3e2e2a145c00700660b8c3cf922b0a1e1be411b8d7706260f1415480c9171e147c1c941098b161df424e89b0806720cc084803282b7037497c414d878a02f2019c6e91066053414580c50a6a143c023815b00660aec8b48e590f7e2b4431a841f0a3e4302145c2930a1e1be40038833008e1b1c1b785990a1208ac260860706fe471441c828b058a146a303c83302120a4a284c2930b320dbc287814d0df2001c41980470d8e08dc0c88d7706260c341e292732242032407486c305524d440a0850905c60e3c8e28565190e4d8c28dc51317051426040871e86df1c64149c50f029a1be400380470dd2146c70f8e590da21424149836f0c0e116c39242938a1e1ba472c80071c3e123c28486d1029a20cc28d86f9008e07943118293018a1c9690891c48c4727b40648bd68a37143c00380470dd2387c72c87b50da214246d54293991e0a4c564450f829a20cc0cb922a85c7193c5ca42c58a120374559428b96c214245b141959b821fec06d80eb0f010536162800710661ba40a6828b24aa065441982c5029a0644003851b0df2011c26091c505c61b3c06e8ba88983042490842e38cc21be431191c5078a1a8c32280c904620b8a0cac833058a05340c880070a360a2c37c8047148e494432987252389053616280070df2011c37484c105ba065472c850f0c0e209c329814c904f471431186cf078a2b542e3868d8c563a4a303c6e90df2056c00a84dd15aa193c8f5450f8dd20b74542815b002a137456a8e2f08fe2b8c05044c1858a001c37c8833008e1ba46d484c105ba387c368850f238a194c32784dd02b60532260c3d109822a14273c78708c23662162c0070dd2181c92a84e70c0e001c37c80470d8e1a3441a8a43071e47142b286a3058a2e145bb885909510b1602380070c0e139c34686f9106a290c8e286cf104e216406e82c490b31be402391c5078e1c9241ac047000e181c273868d0df208dc6bb8313078a032442c8b85106a2dda42ccd77078a1be40038833104e193c328810916f9209e02391c50c461c9606e925c8d1b1be437482dd16be396432883c70c45139e003883309ce146e1548e8d10b1) (q (ReplayFast.packedGroup 6 0x47f427c410b847a00bc0b58f8705ea0bcc622801f05e2093c12e810a85e300bc0b58f870dc2336c4c189e106250b068698c8108f233d2158c23105150a5e882810f09fd09f60a484f8847b203c8b982f30616098c1269173061618ac135417585ca05d2113c833266905d601783a703fe346c3ae913f04fa0bc408b815302e907fe0f683a682eb1b9419881ff0d26094c963414b821e472c08d4129969a327c158411f89ca11a43a1411da436008c21940318062089c208840508163b8a01fc11d007e0fc42019082823b41fc76883f720f903be08e8ea881331c5c3ab802680b343d48938fa48063089c018840707fe3bea018cee9081a429a017c059005e00c4189825b074e078c3954059805e00c407280ef00b9012e3ae838a805f1cd4017803100961f9c11e854526fe0e2a025c54119b6151a017c7350062012c01783cd047500be0258031169600bc16085a110660162017c04b006200bc2ec83cd121d00be01883230b42028c02588330582122c5a585d70bb244841ec875d0626047c1d880990562061c1c6817501023bdc7fc802f025227ec8114099809600c45a583230eba448408f83130b42028c15889fb0219012e02580310462178414b85cb0b922d92025c03106464c6c01889750696180464482b10eb600c411d801f004a23c44ba834b0c023224160814b08d20eec118862b1aea379423789fd04ae4ba41c5809900960e0c5c0434b80621684018897519120ac4160875b09150c8e0728942844f089c191840108063bfa191cef708124312160c031047a0b0432d863314b21bbc94986b125ad0b060628030847b078c072834a83ef18cc0624141852e03d4160411d9ff6100c7f7403f9da60fac76a4031807e336c3da80308133164c04088e72185020608e897d08f62542018c03f04620c341898697028211b40fb808104621d7401f831301ea0c341798323069e098c1cb8141086211a42b786bd0e1e099c347861d00fe1b0c46285050752193414286c10d6e336c47884a705fa186c33c8469071a47fc0188099047a1e720a0c397069e08c413181f7007e15bc18686bd0e1e099c347861d01020c4c07a807f0d86231429c85050eba0bcc19182850d82336c478873702fa05041e184710c560e2c22b83c90c3e0aec1a0898c8793115c01480998e8e1b1c28d86ec8053115c16283a500520c6c04c43a588ae2dfc1c1892a872f0d3c11881f7007e15bc18686bd0e1e099c36188c508c61dfa1a7c231061a1b043ae8d1b04ae17821a6c2c502660c6c475895711fa01b43cd42c5870227fc5f18a8718d209cc0b68fc88577262c1c18c7c83ef00fc118830d06261a5c118830d0d821b0c01f81f7043712fc38685e283ef00fc66d87350a8d00de6df82bb0aa100c63df803110b21d2c0fb803704361dcc3bb83a5084e0d3418d8e9f1d4a10f41e442bb825e36ec7504151883a054415d40318f7e0d440184081807e08dc331830d05e648cc186831301ea1b043fd8080823b11e423f89548147259c38c40978aea1172018c34f074a1cbc08e80a3012e00c215dc2bb1d9217a47664151883a04fc0998fcf0bda3f2a018c03106363ca201fc03f046205443ea9115062505460a882310d521d7401f82e504d618bc6f24227a152428c2078ee482eb3b1481b83f72069054601f817502a2096c16283a1227e0e2a0bac227007e4e0c1138175061645ca0bac30f0d6e1bbc1a581e90a8205d21a5c7dd07450aee2f58d9c82a30c4c0a887d485170c341798de4844f18d401f4175a27e1da208ec74106960e9439780971ea6100c7aa4099a0820c6469286411fa9012e025831b062e3f8a025c921209100fe04c8227013200fc1c682fd024a047415d85091a1e349c12d830d0626136c12a82f502ea03240aa826112660f8c3a68dad0516012a15dc099023a049401f838d05fa13042a082bb045e08c4186831305e6051c0a8891f180e0a141d382550e9a0e5c1f18d070c4233f215dc09904be1cfa145ccad078e31f208ec8271221026601f828b023a257c603823d0e6a151415d8e5b013225ac4c5885b25a5107655b8ae4823b0a2c01f841d0c0e349c0f489330fba032428482310eba0c3413382f3047a093408e8ccb195a47dc28745099916332c2838cac883b0a2c01f84c10e6a08c43ae830d062609ac13382f301920b7c126811d143a332c6568c0523ee1422145c03f0c3a08c43ae830d0d7a10744af828b0c4a1cd45068a8310b91efe3df88348c4b08c4189841d0e9e007c5a7854316de35d41f486610916052a20ec231062603243ae861d007e08bc48f841d0c0e18944998505047a19bc3fe44d789ae471220ec2310eba08bc48f83130192187401f84c111661074337881d047a1ff240ec2df103922ce39a854090bb217468542bb808e0aea04cc0991945217611e902717fd216e4c4865711f51ff654190270f3a332c656850f891e143a3ced1ed23891da6913815e8c3f249c1c18b7a8097287465691f7157a4a2c6e1403f807e012c113c72b0c3d01661ec848b07621c1a025c0590dd200fc2258227023a08c4407931b0e9e012c6ba86611bca011c364c6c725f2146e42688530e461b221cecd8b153509964268711109e12bc42d8860807f01641ce851b007e0c343ae82f3023a1d3412682648e9b00fc189875d02aa051c09280470dd2) (ReplayFast.packedGroup 6 0x18ac17a824107ca26a20f5c77d0b1608ec1dc8e35143104f6072853519a903d601b823b006e03d409e80c483b3426484583fd1db903d607a83bd0762076494c41cf8bd617a482240f583b200a41c280370f3e03d40f58a590e6a03e497584cd039d07ae389917283b303d401b862b0e6a07620efc6c30b990766014879f070a4bac2668a5901f2073e2a48c9f212903d62388029070a11b400980370eb603d209ec8470f7a1adc09e830f01e600fa07ac73501e906a65fd8c4906f62ec207ac03701f200dc06280f4832f0e140cb90751ec20a3c8344197870a3aec846908f1ec210e454440f5806e065c5a58c9f091600bc014838501ea001c9754197806e29642a4419199663834657403d807a33c20b5cfad081e3644777403982d6470c01c90a707e642820b5c95b07de428c1fa909c80730ffc1f690ae806f00dc01c822f045206443318e8311120bcc14341419db6047e84883f7211103a676e90810806424a029c797118500e601c82310c6a4e0a01cc037045e05ac01b8053032e00a41c2873504620c4c18686b705e6001c14292eb01d219cc01c40e98a1618ac9ba92f107621c34714866d08ce0b9c7bf85b880a71cd402940d9849a099a029c231061a1b0486a8053061a0bcc01b831301d2047c014838502824bac686828501b219bc9c040d98916021c869902f211e3d7c833829503b1014e18686c121aa014a037c06f1525014e01b831302a6055418682f301d20364014838505fa05049758d0d050a014c337802680a7122c04390d3202240bc7af90671daa1f3c01a829500a505060148006823f336c01b410d863a0b54386846122d903860e881cf188d01be656820f17d100de01b8293101e1cd401b835900520e14118874f169e46742858673000e0a149758039899a4cb48354037806e00e4037899b061d01be01c80370ade03840378799097d03d68478ed707ee4212037c6c3179d00e6407802903d600dc25d84b301ea03842b782310f020c3499280390b7a11ac154403988c61c7a01bc037052600dc4448229104601bc01c8037806e047c407802f00520e1400381ef234a043449d8735193e23f449c892b1316389c5f8411f806e1cd42a44037901e08c401b806f061900de1188037062612ec520403784620c4c186803700df1b043618697043500de0178313097212ec18686bd0d861adc03782f30e6e311436080f50052001c3fd81411466142c31b848b0ce6151c26681df070a001c0f780370772047c0be82bb074a0b140d4893b0102424a0d4c3190351077e27484ed023a0f0a0d4c1a9027e04bc74e41a99f9a04cc759403f8a86445c2a44037870a00fc01b893a82eb1d9401341298ce6022412e825b03f9042e23e8856807b33842bf8cc8805f1cac02e803d062500a6014802f22e608c440790fb0d6e1b0488a87a302aa051c27f82271cf2178203ac1a7074d00a698d802900ea00bc2d085350476008c24f91730236163c1f08db680eb00bc01480750d7a04f418780f30216363c1869179034e0974148410b8a9204a203ac02900ea08dc33183130e1e06a44eb40758e6a01d2041c47f16f901d603a802f005229640f18549029645cc35b937d08de260a03ac3a7005208ec00f8023005e43ec0858d9f00ea03948c881590106211203ac02914b200bc03a82f08217203c014823b0b92008c0178a5901ca152412e91730cde1adc4c1822708d2178c3c681851a7501d601186e11ad100a60ba80288097043c6c04029a63601d401780290096343c1d3814b0f82196c2da85b30b521a6423884fa80970b94014403786a200da014c23100ea00bc02582df0051012e18686b70d860c4c1d3828b021e042c6c0402980960c4c8b8830d05e609fc03a82f50d6e1b0c0178d131a4e0e8c08787791b0241ec1f3846308d20f84113847108de09341618c4526fa187428281df08ae1b2401441df88ae2a0c01780751a26217203ac07502eb1af48b940758e6a4c6c03a40c38ed60e544f2407580ea030c158410b821601241858221013217fc3048268821709ac302826280eb042c03a846302ea0c4c1878aa105ea089c22b83b921ed05d603a810b05be45c41188469061a089c6c4410b821601d48b9802f0d861adc17a8d4d045e05ae48f82310cdd042e03a82310cf1030e20b8075a6361cd403a80c3046200bc189830d0d861adc179810b01d20f849c0410b8a9211bc080d1a509f9030e118802f092a336c085807508d208f416f8085059605d42458313061a0b0c6a386b70d82089c30e825708e2030c037821b0a0a13b435791ff02020e9415d84cd058a0d3418d8ecc82031b1c92392f9109a214c3918101132a4712080c68708fe11ec50a8f3917bd01d608582f102d6042c11e82df010a05d4017861d04ba095c18690fb0d6e0bd40378d4d06460f14017830d0d6e0bd46a6831304fa11cc0808125052e03241c682fd00962a0c2458265099a0b0403a81df00563dba132d02725fa1b1c13292f886470c4c87d830d0d6e09f417980e927021b0423592e284fb09f4281416b821608f40b582f184620b0e186826705e609320b5c02f092a336c12e8313061a0b0c07a86b70d824c9497184310239042e017810b07ca05ac118831325e2142a0b5c16b1f0e0bd41798c448217042c3158231005e1b84189830d0d860bd46a6866d0716))) (q (ReplayFast.packedGroup 6 0x45f406e8b13009f357451c838d238a1bb402782f1109a214c42a86890e4617c43c8889d037506660cc90d7227a149463d434f852644f4292890c85c7000c5a2879e85630b8c1588bb8869b0a1c939925a86970d2c1b2837114be372c5318bc914ad0d2e5a1804f05e22f246e6408985be0222193c3c50a150af65958b0b162e0af45a1430f8b0a000a17ac57700e603c470e42f39cc62c5a178ca2d06ce2b8206ec9e301b90af693a85ef1825013e0278a34829b053451d865916150ac6327865516f5053632a86571459000e00380030cc6391c270801505be014a084cb1718262caa001c00722fa000a06ecb43162e2ccc56c86f9183d00ae06e837306e2267a001c02b0006042428f90e6821300ac001802f25d903765178375136d00ae5418003005e011c01581090f92053454180dd06762ee45c58bad0ada27420a6cb43162e26f4585856d166504260a682b1057a471419d86a3171e355c4ea403381a200ca015ca83005e011c1788a83000600bc023814d00560ac415e8bff238a491c73e853502110af619d8582856335746e291c4829b053411ac37306e226b20a6cdc50dda0ac44e0402ba3fe000c02391c5248e1b4c11a850b1f022e3a001c00722fa000c15e802b05e600bc19d814c85e714945d6414d8a4a2cca015c02f057a000c2828007064634543e48a83029a338c363837d067613645dc89d1149e2e8c015806d083e0ffc220414d99c61b1c96f89bd147636c40a687e8857b000c5418007005e0c3c17a802f000614140038a83061e0af4179831d907a20c2187c505063a0c8c1878b0f06762e02191c4970eb10c7649b83138a560c4c1b9837111b50c4e477837511b90c3e8ff83130a2611ec363833b06fa13645cd89d5061e294a189d1ff0d8e0df426c851308f62c9451f89c1061f1fa41e2817685eb0bd429291bc85eb149458242bd8a4a0af44d1837113710af61ba82bc85e700bc17986f9005e1b1c1be84d90aa60bd420f8d31061e142c1e292a2861f0c3c19d852517510c3e2928b3085eb0bd419d852517390bd62928b2685e72d0c19d85251755000e541802f008e000c178c7c91b72469c8e2400380062a0c017804705ea0bc43db86ec85e30bcc4268a8305e20a6a17ac02f008e1b1c17a92f90dda142c35086d305860f144ea8d1d14a50bd6363884d05ea0c3c224837e861f26b41b889c085eb213417a82b1909e1b1c15842f58d8e0dfc16ac5830676357215ec3731469000e023802f0006469c6dc87c9040f2a0c8e240dd86762df2015c44302ee107c23b8ba3040a25da001ca83000e0e34017804701ba171c31593750a161c241e28d2d07ae000c73f8e7d109a214c427868909aa1c8c015820705371b1c1bf86f918fd081e2858d2d078a18ac0238b5708f6199c3c5868707b60b2c30a8207001e37f48e2402b80560bc4500402b8d8e2d5c23d84450d0e106414d802b057a0ac43934003996e14b437080b91ee203dc00181e9204903760038a83071a00bc023924725f2213442988250a9e1c8c189832701ba0bd418782d481bb001c023802f071a2a0c189832701ba0c741e2883d105103761938c7f01ba2de419d8b0681bb19a406e8b0306762dca18ed2f910a6135426b86f91b9243446664313a5f2214c391854f109a209492391ff238a0bd416a8d19061f0c3c1898371134226941af89a686272d0c2fc89ba861f0dd41b98b430bf228da17ac2f105e7271c4da42f186ea0dcc51642d58dda214c39184d5109a1a245ab847b08321a1c222802b057a0a6c39383731686200c51b42c58e221a24363837f0d4a12a454a8a0718ee317a161d205166d0aee37492171cd10ac6380859706e628fa149c525257d09fe11482931b1609fa0bdd199068a05ea154cd7f07ba3f4214bcbd91b162f6a13fc27f18c50a56254827c8527195c2578d8b134203445184291994a0f74646428b9c420dfa13fc2290cb20e7213ecc2b19662a540db8c5e84cb1c6c2e48d6a8483409c1d5823d957e471211dc23b14d2279a11dc36706d226b211bcc5d00da2a4a118ca730ca6310a0bec7811205021e043801b02f908be29884c2845308a462d8659152108a632b865514f9088633481d10441089e0368c68832f065c5438655158108865b68f7c841f159460941eb8a72452a07ac65701e9077e89b8c028347128c217874925d2068c2328cdc836b467c256402fa63600ba0cbc6590cae32020a5c6c710c247143f786cf19c2261c6548b91143504f640191771d7104be47c8c1311e903e6234846f0e8503864a580e113ed03d61b68bf281e718d448d40e98a7a211a037c5050ec6028a025d353076e378a01bc46108b900be118803701ea15cc9a4803704761cd401280f30ce600dc014879f070a03d42ca92eb099a296411880f906260c3436182e90d6e00bc1c2879f25d6264c716806f009614842a29094805f08c4818831301f2061c331802f24663b740d181a7200e405c0da813f08b1012e3cf92eb070a38b42b9806f1326148484a812f202e012c88a85b7076203a2097c12f027e3f9c76e866b26a6052c0d740f3a2e600dc07c80370476203c31586c101e60ec494c40f3806e03cc31582f30c6204f401487130f3e0a1c233846d25d6077c20b80150896151417391f9032d04f68b986e101ea00dc36181eb027a00dc11d86e10d86) (q (ReplayFast.packedGroup 6 0x43520b9c00f005e000c02386e902e6060c0ed930f1506400436390270142471441c86cf044b0894626418382f6060c3a38a83200209de376884d238a0a6c1e392d083b714d42c783c082e72904007802f2002000c02386c7078a1fb4939912103b62a0c0c1811702e607e48138505238a0dfc43086a310721fbc14a41db83b600bc3f6800f00061ba432d80f3008207c415b41dba24249cc01787ed078a003c001804703b6060c08b853502e607e2120c1170a6a057a0edc00f0006011c86a86b90d821acc2e4804f0ba21db41f487470082121c38385050481060e0bd87470dda214c391884d0e22400414a86a504fe4712078c6bf01e2049a050ca8301360dfa03ac64f0caa31fa037c5c50c45003e03a82df001e141403a80a10dd21684001828324ae15dc152896700de20141eb83cf01be4c7498881db0f024894384922e814301d416f800f03060284292852b1301076e1eb83cf04550286007818301420d2c0014183814201d4165800f0a0a000c01780470d8e15bc49b831305ca0c8c54181db23fe05e43f188ce8143003c4a0800f0dd24bf400780750a0a000c0178cab03d2013c178938b0fda09842f04075801e14140178333014215dc13b8663056a0ab40c1896700ea20120c1c663055e060c17a42ad8aee039c0f184d1035909de2bb800f0a0a000c37482a5105e259c03786e5100a0f5c1e780df263a1e041158d410e124d3c02e8276854b039c0f18d85054902861568333001e1414001802f069a02844b381db0e2a0e9a050c02f001e0d34189833300061b1c813830f25ca05e432c917d01aa233c1bf883908f614ac2898bb5014225a21a6c333001e000c687834b8f420b8e29282e28667003c37492fd001e343c4a042a58aee466a0a5cd511cbd003e00782df029507fe5a383651811052e001814b03c31b8c315894482971ba40a580c51506003c1658003005e011c36381e113ba409c19941e1837607842c7864908c2118c3c68e0f0309078637480c51506277411a41bb83ce15cc69c414b82960054001814b001e00bc04d927b15060b2c02386c7204e06ec1be91c50e46078436892d918ca20fc66241e18dc618ac48341bb8296000c0dd862b0496280a0ddc0030dc607a4315920f08ce11420a5c00f05be06ec541814b005e011c0ff4167a29e06620a5c02f0006003c0b389370596011c0dd8a830136409c0a591c503c21b3c2be8cf10b32340a102c4650409059e00782df005e011c81382a502ce00bc04d800f0596011c363902703762a0c199d1c506fa1b3c8d9872319e220fc68142358e8e32720b3c1bb02ce14d411a4167801e0ccc0dd800303d2409c541802f0136011c0b382610bca1c3442f416783d24e2c0b342a583762a0c1524333878a00bc04d8047204e06ec541823a856f058c83b815883770b9400741838aee242c0f38d0f0b420a1c07e92350359003e001800f01ab18ac06a40998132009c36183e50a05003e0178047001e060c2bb82b70cc60abc15a918505ea0f1441782630cd644f4073935d03c61d1c0d683790dda05940dd42b78dd2060c062882f204e2a0c01780470d8e0e9c0f182b683070ab40c141ffa04e0a920c1c183066607fa0c1c333001e000c0178047061e060a199d17d0006003c3d08235950600bc023814a83b7125440281db04690c3e65b81dd092a14b411ac35b01ed003e0078663069a0aba007c6e9046a0314541800f005e011c36389f9204e0ade0cc884d10a61c8c1bf834b14c9060e0c18a830297409c3a3814b11be471211ac235055b198c15782b5230a1e5c1314235808e00bc0078183046a0e9a152c6c70296066446f8d6e84d709ac48d80410bc908ee15691c4829708ec0a54235a04e2a0c36381c90136471436791b319e24abc68141f9822e057c1998041266d060e32d937282971a748e2400f905e000c0178047001e19343318d0f204e026c0a5805502cf1d1c8e2414ba04e011c0a5409b846a14a202ac6e50c7e046401a400f801e178c2e5805501270a1c1574055801e1fcc6878085269e178c2e582850d7200bc07d870f074e07242d985b5054a44bc02c887a809f045c29a880a806b159c4cc400f905e003c331804e801f00bc3f69273008e1ba4696830f006a175c142800f1a1e0d3a01ac30f197234b401787ed224249cc1c686e90fe64d3c14281831a1e1514152912f1f2a00047cf8fb11f423ee47c28035013607e415b805501260ebc0b38738869f15148978fc2861f45f40018a83005e1fb4890804705e2409c31f89dd02950bc60f48535022e0572171c513198906ee42688530f4e13540dd835d17de30045f290dd17f506ee59e8b25161e437459b41999a96354a0c3c52b11c905e62958d96809f4b6c15a400380061e7c02786630006005416f89f912b9037616f8c9303c605e2027c003005e011c37482e3009e03740628199143e160c584879f15ba0d1c1c681870d8e0df41c787230be206ea06ec2e3009e1ba492a86c705c6000c017804f143e160c584830f071e17c41be8723008e1e7c06e8347071a061c0ddcbc105862e0445288a30375037650f858316122b4c5668dc505b5013e00182e3005e011c374834106760374062834f06760d04369879f030e1b1c376884d009e357451c8a6506fd037601782e300060cec51c83410da61e7c0c380470dd2) (ReplayFast.packedGroup 6 0xc3a189c3130b410e962418c550b790e760dd814a861f14b42d0830e87370e6c70c4399964625bc1a18c34872f261462583431675070e0e18c46872b31445a1437b91fa28f41a18a7886f3258c9658c2886db00bc29a85a104690dae5028b1886cf234c575837313c90d7e1af8a3d06ce2baa1afc37106ca299a03cc1e300f10d765ea8b48812f025c5f0435b891e462454f435991222faa1a8c36b07322cd441f8b0c812f20dc1af407f80fe025a1a4d02b1a090cce59a8aff161a1d444df432b8b420c4c0a584830c92163c2a243138ae6163424e854485ef14142b8881e84f30bdc13c4305868a2c3a179c56f03ca039c6fa860e834706140d1802685e33e6c70442bd9c622d0a132c34513ea30cc5cf8c26816702cc132429b80fa15e44f6829b035d069e22b81a71bad0a6e05b933c81c74cf422f407981c601e20ddc4970341052e0dd814b03090a5e0688308852b0dcc4e7428ba11217dc826424385d61e3a098c52d0486162c0984279848e454a132cf0315ed094e129833b1031094e579833f159d08ee40883e8846b07a429a82f12716128402d80fe836f44f40db422b803a155a112c499079506de935860a834b094c3dd41318ad204c441841a18ae6163206acea31aa901de28f9288806b00d400a800e80eb147c1e38294801f000c007803500e749ec17380d480cf2d0c1a281a0806b00d40338073001e0d6a039c035001e00bc02386e900e624140c986cf018a233403b83510dda2d5c42986690a9e1c8c03a81a080ef00d4033800f0dd200bc0398077018a0c4c0c986cf008e1fa41ae815c8343251c5a140b3868a4af203bc6e9000600d40338073001e00bc062804700ee0d74115835080ef0f140c986cf0dd22414376885309aa153c39180b300ea0d6403b81b680eb0d141a4864300ea060e1af8b428167064c36783d7079e4c741898265150a060c8e24077a1a2394a039c067006a44f4007802f03421704191406780ce003c017839500ce00d40078003005e05ec05981da80cf019c007802f008e1ba43638073065624140c98a410d9e0a6c376884d0e220f1c14584af060a2d0c36c866916ad01ce03380350006068403986bf0d82172c33186b910c648cc03b81a504f10686007802f008e1b1c152837b150a0ccc8e286cf06fe20e4112415d950a0d2a059c1e5022e14d418f4067801e00bc033839500ce00d40078003005e05ec0ae81da80cf0db41e28035001e00bc02386e900ce0cac482819301661b3c376884d10a61c4439184af05360a541828b4303421b62033c6e9001e08d401a836d018a00bc14d8663078a011c39e818304760af442682970d121c44165839905e60ad449f806718710af63768d4b2366338467f8cf10a2e32a214bc84d10a61c4439182f30d061a1c0c88dd50f0908d6939803506da198c1e2800f000600bc02386e90ae603140f2815d0536056c376884d0d121c443ff923300ce1cf415e829704690db6017800f054a0f1401a8003008e0dec1b68a8503b60ccc8e286cf052a389458a436d86da05ec1ca815d83ca05721b6ca8506660a941e2836d03ca0de40aed2730a6a045c9c5815d008235b497843958a3e0caa1bdc58500690de60ad91c486db0cac189829486b7198c33e873d269e4c5a179c2f3068a27aa115c3d7092a1b94296933f06b60f3c98b822a852f30e414b40778cc601da1b4c0e31a8501de03985cb0f0201dc91942bd93d60d1415e43638cae195453541b7836e2bca14bc29706ca0d8c57741939a7a359a01ac00f006a064a1aec02f0a561494396890c86a3144c29585cf068a2422189c6e9120a053432a8e52806b00d40078003005e0c4c1a8829b005e011c3d0815b06460d321acc27f186630bc0d08c0e86a3003c0178003006a09dc1a892b9068a144c5924351801e0c4c001802f053600d413b834f82b6011c1a6cadf06974714199c6f91c623572189c035001e000c01780470f420c4c162cadf0646409c1624323a1b20d141494313806a15bc32d863510190b160ad91c50c8e0a9671982a4856f4d0c46242ad90ce20a43c18546854b3d5c43c8a7484ef1e8418741b795fa2bbc8688af880eb25b447b81b7129d00d6017800f006a0a6c03a815b008e05ec13b427f9c0e2d0a13bcadf238a09dc96840358c8e00d203ac035001e000c01780470c8e01d4152832b04fe076a152c02f001e00d432380470a3e01d214dc82d068a0a6c5e38c4e853719543278c1680eb2b7c03a92b304ef0a54938827680eb1b1c4168c75068a352c4268075189e3a2c60c42958d8e0a2c42686ed0d4249ba145c711051509fe331804f00e649cc3f682410f2e48ca11ec481160100d601a800f032700bc616415b8da21b3c58f815a830749041a2922082e729546264035801e00bc8008047006a076c0b98a8303061a8436791b3143632a40c98cf083072a0c3768277238a21341628db882e700d40b9865b1e6e03cc31a8a410082099c447818283b71ba49874183801e00bc3f6865b01e601040f88158806b003c01790010006011c0ed8a8303061b9408b803523fe08f454186c706fa1c8c28f827c847b47fc37491c50d9e295498441db801e00bc00181db02f6290401787ed0006003c0b981db0e8e196c79b9001008e03cc31a804104ce0ed4447815f02b216cc2d6904b05ae47fc11e41db809e))))) (q (q (q (ReplayFast.packedGroup 6 0x2140368d5b0f81021e01681eb16920784005802d03d6476c043853b044a0bcc04281970d9631646868a251a0a2b141a48c850c420b3c23d806d0fc635842318d58810f00b40f5800b1c9901be2b784b0801700b4005917d027e344c1af81e104ee0db470187e101f606349458a2500aa065c0db8001010e1334339806f02ea3e2a0dbc237036e12441138aa6836f065c0dc806d036e255a0dcc8fd036f14840fd418d827e078413b836d01f6344c3f085710cc213343398d870e1d01be26691f719ca337c553806f17ed05d60b6893917d20e3c290820e827f344c2d085350a5a0c4c2c7814b09061922005c02d001604f617284870edd002e016800b126e078436f84cd1c064a2c6868b4919a6341465a8c0b1a160d246f38621091e0bb42e28376801700b498c81e10016151422585a101f61f8426686731f89002e0f0802d263204f43f3839d099a002c691413da6322d24016813d010a078498c8d0d158a334c4c98d05144a32141ee8515019611ec0368001039a0fa47b38f650b6e0b1c79f813f1cdd04f698c81e10cc20f441d4925b07d21334339828519a6341499683dd20dd042637688530e4604f2051cd0b265a03e4682402d8212028c0ba80b3016200b41d687a103b633c46ec86cf06960634118402d82ea4c6401680a302121e9432d86351bb202c419181130782368c0db8541216a0f9c1ee88b1046106de0ba9319014602c4084802d0f4a044c0628635016604e41624175a2fa04240168cf682130424051852501624c640dc81b7018a05d40b983cb0d9e0d3432982bc81830eec1ea8345018106e68be81b6823308cc08c41b78212028c058802d03c207fc5a38d0318120d1c36786fd13221e846598ac305b5042608480a30a4a02c498c81130c6a196c0628747078245f480081b70a82396c85a91c503720f740b941b984fe194c7f441b7a6320424089917d014602c431a80c5058a05f609c8547044904e61f685cb1bd904260f0802d0146149498c81090272340c5328b470a4a1b1c6688cb315860ef209cc0b125b206dc6dc8a65040d042601680a30162149496c86ed10aa17c442687110f264c642c981b9154a04246418661027215042cf847702fa42cc2348cb907d2115c49e863a82fb0a441f58afa82732d1c330857507a2065492d82130466244c06484251811042629292d90dda21542f881b9154a2134388854702fa08947228991068e04e4084417d96160d1c4aa4175a36a189c93d804d0233092c30b931d10a221a2051c0a307c5044e3718627128903e62e2867e81474c645a481d52632028c07c8113018a45f407080c5076e03148be928b0d9604640ba921310c21e540be40e1993e1524070417d8232196c31a91b7018a1b9413580f302fa084c1748a25052e32d2135c1170cb618d41198dbd04d505d632d8635236e48340ba40f9805a4c64686863520264c640168d0d0c6a196c1e091b7050a334c2a08c89265a41b468240a383aa028c08986350cb64dbc3a291b7004e03e42c88e0e822700b405ed3191a19028e0ea8497005a4c6405e85050a1a028c89d8ccf22fa044a05ed31903aa06dc365802d1a1a18d432d80c50e8a46dc1db82ad078a45f4149857d0e86106c9458ac5144a02f464242938cb618d49b7874525161bfc24b931d05a6031490983e508f20f0a0dbc4970cc208941e8854724b620a40db82ad01d60e7a0ead31903aa2d22070c37903de1f1c3f080fb1bee03847c841d5805a4c6414991db06b2075428285190a1a0cbc06286350cb646dc0898c89022e202c25090d51b2a23a4434849f03f1044e32d8635236e4dbc3a280270f06044c34d41d5a4461b2c68680c50c6a196c8db8c59158a33ac51281d51e8632141f68cb509220b8c6ab416b82d642da1f6c3250f0617ea1f2cc1b0f9a27fa1acd3191c990cbe65887a1199d0a4e98c802d05250b8e3298d0a852745f46864183832a00d2016c02d07ca2cdc33a8183068e0fb40f0829315620dc405882e30a3e2f9c64c83590aa60cbc6f042e399e22fec367875285271e844c0418383c20b8c58e8b3105264544429854f03050b8e33a82e307db2ab432b8aaa85c72ac41b882e287cf1d1c1f391c485c7078405882e307cf1be467942e38e8e0b8c8e243e5805a0f8e98c8cf8875b18ac039824b046616921cfc42f00fd025e3108096805b0e7c01683ac87ab2fe41dd402d805a195c1e5ca7b068a28fa016c525016211fc33a83cb0dc618ac2e3920f00e6092c9ad8667005a088c11987290d02009c41d83e5109e0bc21e5c0b10a4a2a140b986cf06950f267278bf4873711fc1cd8856875b0e7c0f0931923b60eb43658b48875b34143108c59158a0b3c1d68d0a873f078498c839f0792195c51f43c996922cf44ee83ca873f19d41e48ac313ba149405886cb08fe0f2c55c8c010dfa0bb442b8a71059607241cf8d1f19fd0f2e29280b10d9e32721e4c675263247dc98c928b0d962b1468283710c4211fc33a84cd17e90f0e2cf873b102a1a943458d05229a334a112c225108630842d543c186ae32e42ee43bd8daa36e468485c506b5046600d802302320e1c89c43bb94ee29d432b8c4e838f44bc32b81c6835b460c5a981ac87730f341ea931c876f374c8f043af86e647d201bc03709150eae4d580cb11f90be617c882a8753073434f430f805e) (ReplayFast.packedGroup 6 0x8b4372848b2632231c0e1804f120a0b0431086550152380c1bc8c9f0a9248b472590371c921cc47de830715fe24541cd81d710820d42054c8c7072a1714334855b083e0ca461f4019801601bc016822d263202fc64f8549003207cc05440bf8ff61ae4691402d89c200b413c8286808b091c02240bda716098412f8259055e136c8a940a98af201f4332829b006e366203cc6e505f101be037807780162304062864680df01bc005822d00f200d40ca8077126605ec00a815b016202a413f8d3515ce193c3d9826d05660d32054c00b045a00540378077126601e401a819502f6056c699822d006a15c40ca80b11266198c00a86ed109a1c4495981731b160f1408482bc80f301bc03b86df00f23432052c26d015101e603780770dbe334c03780770dbe02946d9806f00ee029405e800b12661b7c3318015045a178c2e18d0b0c9e01e205ec06f00ee1b7c05e864f1a1502f603780770dbe002c49980a5078a32d4945835d24910296037800b00ee24cc36f8663002a08b429d8055065a0adc1eb83cf010e4c749b4826d06ba34145a48d0b099a1b2c07c40799c0632d45a48de725160d741ad4077a632002c00a822d00de03046448077014a333c6468cc7164202c401a8d351a9601e44268a090e224ce41e280e0814b0294058807726320304644800b002a33143a38cc9199a0bbc37640a580ee4c646694077a63203042a08c89001600541168077006a122c16080a5190232c467a8d01245a0f7465c90aa814b08b401a80be80ef02f405280c1001601dc1e280e11a6501de0588077196502f605e80a58016030498c8c89022602c436886ed109a1c443318015045a029424784a9078a178c07086b91de604661a6864f0579044e98c800b017f005405f8d0481c3198c92d804481834c64005822d00de065401a8cd3001601bc98c822d032a00d4686800b045a01bc0ca803526320054682931900de002c1168195006a02fe67c80971a1502966508ca9012e32ba03cc57900fa19940f180791c8e27b40d7821f01ae068a050c66305be138459f828680e70f4417a406fa632002c0078e4c809f064c1cb400f8cc6003a022c28709c100b6116866309c233bc1238286803303ec0f781c30fc203847c8821715fd003e11684e1230a33ba005c019005a011400781170a6a002c01a823f04f21a4c25083e110d10066016800f008a14d4250804f02e1003e016806f0032011400586e90c6a196c08980c5236e116c0078233010e0a940bd834e80df0064005806f0032002c016804500e617040bd81e10162056c0ae40738032011400580b1005a01cc01a82330446021c0bd82f1109a214c3888723014205341a2836304c9028680086c706fe09f45548075060a08f2043c56f0a76087487283cf097d01ce00c8045001602c401681e102b601540bd82f1109a1c441e580730cae09945a34073a0020d2a037c0c10c9e0f5202ac53b04490066022802d003204fc13c806f0469006601680451a2200b400580b103c2015441787e70032003c0a582330446128c0d040198cc21d6c241912b025219242ef846b04ae098400c4055805a0114005893700aa32ac04d81e10e8e24dc05886ed109a2a0c363837f0dfa4b444048aa880ab00b402282f703c2002c561902701361b1c3a380b10f7101160058c2d005a04f4016800b0dd2011402a807302950156016808700aa002c02280a501621ba436381e108960664426902701410296016800b008a021c058813103c2026c3a39027063a2a0c8e34087810e026c8ff800b005a0c3c0228035042602c40f089410d8e066442687930e220dfc114814d038e388a043c00b008a47fc04d8087006a084c05886e903c2112c3a386ed238a2134114814d038e1e4c3888e22810f00b40058045006a026c8ff82230466436c10980b10d8e165418a90e503c21d1c54191c50a0a4b946948179030e23141c880c904de0a8403685d90be602ac05a8f31014a0672022c02d0ae219dc022407383760c4a022c02d00161ba402284a706560114253800b013647fc05881e11282129c3638199109a1c441bf81c7154501160168571001602c4330804503ce20bc09f92d7035a38ec35e833104aa095c0fe4045801600b4039804512c20d1c58b4073805a026c8ff800b01621b1c039830f03c22a3c1bf884d12820662039c02d23fe002c05886e903c21d1c022844b01361b1c376884d0e220dfc0e38657025e0d1c51740458cc215c41e8845f008a47241d2400b8016021c05f862b023201ca05fc1750c6a196c8db8087005a4c6400580c504ee359405f853500b7013c250805a82eb00b498c800b010e05d413c8535022e013c03784a11c063164562818d00b6079418f418da63214d4945870d099a343434284770b1e16e202dc06f022e14d4474824100b6009c34983b10bc6097c2ee417184f201bc29a8661020a05c49c581e511d10416330805b004e0c941e6825f0bc503d62968104810f03d408980f5010e00b498c800b018a116c5a48cd30c6a196c8ed8cb524264a2c6f38e030a0e0c0207ac1e1010e002c98c8d0d263234140c693191c063164310928b099a03d20c6d319158902fe482837b0f8e03ec3f080be82eb002c1ac4087801600b42b781eb010e044c31a865b26de14048db83c10e8a08741cc837b072e24141ee80c50f8e)) (q (ReplayFast.packedGroup 6 0xa40778145029a0ce45a4414d828a03bc0058bc28297084c1934145828a0d1c0058e68828b00a409b414182820ce41a0802f137d050600589d3068e00bc4d740ef826e02a400583df226a1bbc01486b301f605040a289cd139627244d783dd019e03bc7da862113a22b1c8b38fdc828b05040058b9b001644d40a08bb7001604dc89a802901520f7c07d8141019a1bd40a283dd01de3ed43108bc081df002c65c807708c60fa42388025024209340de80ef0266329c2008e88828b36bc054802901f6002c1728ac70f8a19ac03b8145148a29245238a4b078e0f741688fa2819b03340658acc828b0b943e2800100da2dcc5bc83dd06c23ed20a0c339026e00a459283df026e00a419c8b1b067204dc014913502820f7459e4141891e041c054813700521bd428286ef0d9a0ce426f87f90e22300c4e041378152024c37a83df0dde1b6c28286cd005e04dc005813f06862b7209fc00b16e104de19c833d13662bc45798af9091e300c08383dd0b0d0386070800b15ba04c619e8b0081c3002c19c834316e102c601789168153002c5a280e108ca15cc23080930dde1ad416b86db00160e2400986f50b6e02a42438ab505ce1c3c1558d4e815303842b9866b00ba1e8c8b3802f00364d9404986f507be02c405440e182621bbc36d800b01c22ad437786db0d661bd43798077058e31ac09f40e182621bbc35880e10fce04da09fc08f027b1cac2f041378ae61f0449882e68263002c5a28092825f19ac0544079828201e484183fd1da904ae00586708253002c26e41278c66046637786f50d661b746f6854281ef1bbc35987c281e7416486685f7215d039682d85ed2161038e87b80fe81af11cc85c40bb8a9215dc10540b18b6e02c4232848b08c215e40d881850e864c842a140b1807e1ef435a8126813b03ec07b80bb097d022671d86ee80fb0c9443487de80e7002c06c405b8a0e364a01bc00b09a5008e0088a0c8033002c01784d28023005c33186bb0d621ae435e86ff002a191c116863d0ce602c400c80130022111c15a9233034a09840fa827b042a08641538201013a0c5c3ba401981120e1a00bc07d002e1c8477940178cc6005c01b8023003208b42bc807d0362337421682712465006600b8037004636641e680d7003207dc00b814502a601f43318037004633746cc83cd01ae11ac23484fb085a106c1e881e500b603cc99d800b09ba0b74378811908fe486201bc0e50545008e011807d0cc608b431b91872465008e01b800b004500de03e8663230e08b4919402380b6005c0f28579018a11dc0e4807d0cc6008c039846508c200dc1e282dd1cb24c042d388130e22448c6ea811926421bc2011c5d909cd005e03e8579025200bc07180250046007c1e684cb002e1e1c2db83bf1ac64c32071c02f0252120c11680e3004201f409492391261038e03e866319ba38042bc842d1b320f4401380e304e206c2094c05b03e503ce31b80188163178c38486c4811700bc2dc80b10016022c00340b1908e03cc2dc85670ae6252488085bf039202c44df8b2d161a2c6424883c7025234bc1168a3c82534404586894916320f1c2dc8567165a124437d8573137e380c2df87e103d2386c5a18651083e3e241c7818f1fc102c62dc89490252440405883c7190902c607985b90ace15cc4a491010b7e04bc0958c95141e034405887f5095e12b40da8521091a25e488981e9174904be70d836b01820dcc0f482b911d603ec3f085d90b1104ae4a480f30b7215cc88085bf02561f840f491bb0252034419b800b13a504ae2b980b10fea4d8c094c00b01163962058c213039217cc2fa830900160bac11680b081e716e43868949220218d493c80f308e2010438341198016094c59192831731045e25d933c81df03bc08b8e9b0bd63aaa08bc40f08123fb2089c00b13ad04165ee80e180160e2a06ec54b0b2503061db8dd3137d014e00a84e10c320b7c11680dd00a502fe42386390faa055c56340bd8c7236ba059c65b1c7210cc059855910c902ce05986bf08d60432059c65b06522122058c9d314a245d45bf407b80f6148c5c6851d175d02a60d981af016e4e52050c05902560e02049c02f1c9901ee291892a80f3103c1fa8ed280ef4f2c1f4406f930e0f744b8406787a204da02dc2df045a0832005c02f0015013e1ee803c808b0624801818917763e0a00cd187004e08e43ef400b80ee002c00c804500de013c3318535022e079440580bd0c79013e03780191a26002c0228dcf1c99011603780190016198c022853504f2016a022c04500de00646898e4c808b01bc005804501410066005806f003202c41168015006a019c03e8619009e09e40494067801601bc00c822d006a01146998019001601bc1168035008a0054058804f0f42076c0b986cf0231013e05988cd0326019c29282ef22a10116116866305be186403d804519de01e413182790f020412016c1c912390066005806f005a00648a387a1009e02a43318d79268d02a600a822d04f2451c160848b1c360cb43d08e03022e198c9458673099a3164512837f1cae40ec40988630af6127405485e30bca202c30e850517ea3f6c67a40a9a2421fb47e081f9060e141419940938af248e4431404f845a09e408b8663009e178c2f2933104ae024a027c02d07724d8200cc00b00de00b400c8663002a) (q (ReplayFast.packedGroup 6 0xa7405e405b80ee2004345889900b6225a05ec07710021a2c45388a900b715fc02d80958c62234203bc06100ca1ec486f88bc8087010c46c4045805200e2021c029115a011403b80d31af2227c030805f00c60a743d587ad09b2157c38e88850f224c0c32b804280ef0114465889f117e0a743d584d90f22154c3d4879506ca0194031849711ae22ec32780950c9501160228077005222b42c0806100be230444f8887114a0a7419c87ad10fa157c29e871d117d01de030806311562354014889b2606194c328888d0eaa22e2022cd790052034a021c8810eaa21fa01cc03906720d0402280430c5a18e400580e1158e02f43de86dd024a01dc0908b43164a041c59e8a3f15da0f7413982831fbd010e01c83390262010c01c8339068201143188a9d0dba03f40858b4281fb00e419c80fc82172cf404b8b2480870494021803906720d0431b80448073042c09280388217049431b80308203206c5a340fb875628f2077c0ef01f611bc24a810081df03bc07d40fd80522d1a07bc44f091500961f480250499037e24980de813b03342b786e901ea024c00185d90052027449a40f58016168400340f1a38a002c73e40ef892a10aa06fc5111ae1035e19b8030813b012404e40b19272002c48c833b0161027604e84c6819b210c01a40c58052245a05fc761085102ee00582ba814300841154099808e1e72047c65902ed022e32892a881130b2c32a810a802f08b400b803480fb18b405f407b8c6a36ba039c2df09c208b49b8406b8cbe1dec170915e809b00bc094404b8196284a020c65506dd004632d87f30c6a004200fc3c71b190046001800b003e14d429d80110cb6010435985df0bba3444003853f045a484c01791db1976488c1e2850500d50106688865b0082004400f853b10924c5c00f80110cb614ec1da80410bba00bc04283d90d8a002c7514041803e1ae400886c10a76012c3b685c70a6a0d5c00f80410cb616c4047404ba33a171c02685cb008201ca00fc07d0096007c03d85bb0ade0104008808924f24bc40b1408980fa01ec020804902c502169aa85de80fb012c03d85bb0ae600442b7865b123601045aa8163005e37aa020c04b002201ec32d807d0c6a02142ef92790d721b0435980410eda15bc29d85ba810b196c31a808384b6458203ec6350e56459c93c404b8cb618d4995401180f613cc24480d7018a01ec27984890ae2196c387801108d6012a03dc6350cb601ec2db86950b66000c0f4846d262e1f0203dc65b00f616bc887407b8cb6121c045869480e30e146bf807880d72e8465a40678b92178a025c65d08a900ee1168015001600ea022c02f1691010e018800300860ce44c04043800600bc59b40318062002c0018bb08073002c15d8bc2806303bc01480310dde1acc01c9167027900e6005806701de00c404286f500064a4c33d86ef0d621acc01c804300f6141408981c9024206f407e806b0bba023c15885830cc611a41c18acb16fa287c3658e1880871bbc35986b100064a4c37a865b031500e6001800b0916196c6ca81210ee203f48b382d8806303bc8a1808500ce020c07780030016122c293807b008600c401c8045234a3ef2022c13b22ce3bda01cc00b26a6000c2a480fd096e014c1eb91f924ee002c9a9814103da0112018c003001600e4025866b0062023c27685468097012c8518f6b087642ea025c0030016151c276808f234a002c9a980bb0282442c022403988d200e42a3854909c613bc025811c8087000c24580850106010c33591670f46028423480390a8e152424a8829098a02843868e390865010e001848b010a020c5a882a7037a032402180fd00e201f2021c003091602140058031011e151c2a484e509d611a41c187670086472406f80f1083a08ac04c81348107002c565834716fd01f600590231f7a043c88a8ff9026605a203dc4790105019e042800300160224033857501f604642a492550282074406680f480cf000c08c800301de022403d807d010a149c330800b0282074407b81270bf637b403383d1093605f405a86b3045a314c281857d026a160c8aa8815109e066456d91f70d960eba09ac0471a0a18845df4127810a0504001800b01f603342a48d830e1d03de1d980fb019a152407ac1ed1f2101ee04280030016049c0a0920105ca483402e8b6b158e18341d980fb00f6033401f8fb11d0a3a42044c00b01ea15e433080891cd22b6a07ac0850cc215e4044800b068e2f0a077c085001604fc1a1802f15b902a66f683d101e10216005892c8007000c05488ed000602144ac80ef0ae21bbc358816e810b021407a800f012503d607b8085800623fc04280ef81de000c4c94085815210d4042802f00da0f7c07d8817000103be374809300521ba40058423000703d402e801b00fa03bc37981370006024c3d18cb7015219ac0a281410016056c0368619109503d600180ef0de6024c09b80a916a204d450680f50fc203ec13a41358016212c0a0808502b601b40a2814d196e04d40a191a51cc9056e00591c1161905360058145196e14b48d28e7502663cba0a2c7e11575000e07786f3012604dc054814100160d1c1a0852b00062d445138145010a2b2c0368047026e03bc0548e771ee204ec2968aba828b283402381fc80070174395801b00fa000a09bc0ef0de600a404940ef826e) (ReplayFast.packedGroup 6 0x2f02019d1c50d46491c5c78ba10b8e0f14346402d85aa001c5a191ed01320cec3768b8917562ee442a847f0cae17c4188802d1499003e0178065008e00d400b82d5000e0d4c0079247006602145a14033806a0d4c9238007001e15d41e8802f00460194330804700660cec5a3810901c100ce01a8353248e001c007802f00ca011c00b82d50e49008e03280350cc2011c01780390ae2008c1a983d100aa491c48b812b0676249c0848924804700d4003802300ca00bc023801705aa01d40438b450066462c51f40338072194c01989170a6a03c2043c2d5010d01d616a80f500ea021e5a191ed010b0cec526925f177101d6019809f15b900ce19d89d5178200cc5c74065806a14141128084802f019400b8505044a495a00bc00713ba005400b84e104da021c03a8b4706e62d62043cb4306760a5203ac7b314c22eda032c02313b9003e05e800e806b01d401a8223045a08cc1098007008e00bc01c86e921ca026c052808700ca000c48b80b1013a032431582ed0a0a059c18440a5805e01d4023848b014a149416140a5800e00d4116809b204e2a0c91891c501e2491c8d380bb170218ac298847b2189026e01c8a1f01360cec1e9891680eb00d41168a83008e00bc0529257204e27748e286d300e9029601780bb0c22001a04fc09b0da60cec5a38aed265e28fa042c02f0a3e439c9764075971e2e0456e8a5306e201d203cc0d7122d01c6030899280d74aac3998da680bf122c3658e55019a2cda027c01509c20294682404b8c6a2a6201ec04b166d004607280f2801b0034319865b2655003631980110dea003429b8106801b003437f87d30c66042c37786b31fba1ad437a803d001a2304172802f002203f4059810d0a864ba450b81f10fda056201ec63304b602fa006c10b05ca23041c4865b118218b43198da5009e46dc085824d05ca01ac0088085007a049437786b30852096c02f800d1dde421c7f9901d013e415a006c071001a01e46bf81190351017e31986ef0d66042c214825b0cb623046d282e5002201c44608a17007a196c319810b0dea052437786b31fba10a4042862d1b4a013c8db824d05ca01ac008800d26ee01e40d580af0fad00f6042865b118218b43198da5009e46dc085824d0dea0b9403580110a864dbc02e805f001a01e4090893b01a6054401e40d39dde3fcc096901c80bf004432d86330dea150c9b7805d1b4a00bc02f816a810b18cc08582e50cb61bd48db88c10c5a093404286ef0d663f741e286cd04b63694027850500d6004408b80e900e2003403c8fc71afe06a408c818080f3422c84380d3007901c60388079035205ac08cc57f00ed045e00881f2810b18cc32d8116809f196c31991b7118218b412686f5009e021408bd3670bc9021608582e50cb6013c00880851af207c2042c6330216096c32d91b7118218b412682e500d600441c282a90109013e027810b05ca23041c4408587b6045a027c65b002218cc01791b702160b9446083db0dea1bbc35980851fba10a412d8119009e150c9a886b50c5a0934035811d0246056407f92e9022f01e400681d901a600f408b411d82160b94460862d0551046631986f50c5a00bc29e803900dd045e76c83fd212d013e31986ef0d663f7435a9121009e10b42ae404f821618cc37786b30852096c24288c10c5a0b9400883db00e2013c0b5410b8c66196c8b041078a5e4a4a035c63500d503f6059874281cb03942f585e920a9007e0e2801e81c32cdc51b8b390cae011c6ae87d90016248c15f40d3839e0a2a067c3cf00cd020e32d80830bbd007e00f8a5c819b11fc69540c5a28e031205bc53d0b01025e0f18ae8812b14e42c0407780ee025405b8ceb0c6e451c0668953197a33a466c863119c2025c67340cda23232f40178b2f01d223043de8c97174e1acc17590d504261e3c508927d252102f61168182816f00bc597800b240d0256017803912f501de03b897b0a56149c28a8ceb19b2344c65e40778a0a01dc2c08cea80ef141428f85250a26325c66c8cbd019a0774111808680cb000c2ec926880c72c344df806d1479011622984cf036602dc08b401f8016018c022801f068a00bc4494063803e0cfc022405b8c9e4a12022c0450016229419d801e808b227c0148045003e002c19d88a0803f007c017889e803f016c00f833711690186017803880bf00e4473405b80162292022c02f1129010e01c8916803f010c46c85810a7e14e4014801f03ce15cc097806300ee0a7c8ec828c803f010c46c802900b6227c05e80450b0200a4299853f0a0a017c876801f0129017e030805f10fe21b4032888a817b46a414f401f81a61fcc00f886b1e6a21da00fc06100be033c3ed801f11061fd42f9871c812b018402f888110e222dc032c1df0e39016e02188d90b0214fc29c802900b501162c080290a7214fc022805b807221ca022c5810a0a14fc299802900b60a2429c804510d6079c2b9812f00ca01de06992d680cb018c14f92370519016e1ba805b0ebe1fbc03280d10956123c01c887480cb245c601889880b7018402f871d22de066a021c0431196236401485810a0a018402d807700ca00e4439852f10ea124c2bf833510021a2c8a6809480cb227c03280610f62201c30188010fde318414e886e80ef016c01c887680b723242c0853d228e01dc403860300b6)))) (q (q (ReplayFast.packedGroup 6 0x8c4108cb70092122c0968037011a08bc063813b079e002489e8001045a34b47b680171ff600bc0608e4f024a132485e809b015a04ac37d841f01e203d4079810100d6215c1668069003e168a00bc11510d10026011808d045e44f4410822d1a5a0c84024812b079e14c465b812d091600bc43480c100c6045400488e30266188406a40098046023411783c5064232dc4108049025a022a000c023011a031c11783cf07ae1c2c190913d0a6200dc65b8821009204b4245800b092a3efc02c8fbd07f23ebc0048f9900ce005c7bd822d0f2e000418d80b1013d019e011808d018e1c3429880370bbe1bac12240599d1e3ef42088fbe807b3a3c7df83fd1f5d00de1908023006e031c03840378642008c01b85d900cd00de09d85770e1a18741908023196e2084024812d0916033c0178037007a023c0448083045e186404d8141083e01647b4806d01f5022601188210642034a041c08f0c3a00dc01e8321004600bc3868049104232dc0418b470112391c0704089825a122c0368001060e3d22041c3c50642008c017813b0df632dc4108049025a19540418b370d960dcc06b885705961aaa041c321004600bc09d86fb0aee32dc4108049025a122c04180750d561b2c1b9808881071bec06080630105023e1908577015d00f62bb8321015e008c4108577064200bc38680cf0276012465b808f098608bc282813526ea026c0a08133012604a401e82210195024e011813b064232dc4108049025a122c0ae8fb6811f008c2bb882125b5020e08386f6806f00bc1908036809318d401183210092019e117807080930c84024853100e10126011865b0e8a0f5c190807100921754041815f0cb61d141eb832100e2012408a865b0e8a21a2024c4210b961bac0134023864201c40248023079e036c4348067011e0234298880b21a9023e04781950119023e047832101260c8404780ed006d023e1908061026a14c4033808f26fa11bc3d7408f8642019c03081350a6202e4096848b092a02d40b082a7087e030c239846f024e023a061c0db0a620c8424a8df30ac211c40a5817f024e42fc804854d219502d6190806700c204d4298880b009202e4096848b00460f3c1e280db01d600a405a800b0f2e009c02980c10256018c04584fb11c60024108826d01f1022e190813f0df60e3c04d85630116034a05cc1e9063d02d6190913d00e1023e8588efd07f6431a046c32100e1019e19080b900ce0f441eb830d01de44f409780c3011a198c7418075002a09b4365811901f1023619080c300ce0f4409580b9061a03bc89e8767025e051c08683c5016a023413382cb05ce187449b8645025a018c1c788570ac603d4070808f01c902d619083d100920f5c077913d0f12051c00580b50f020f3c01384bb021e09240938673000a12d427a84f7005a050423a885f0c8903be00591a48187019c05a83d70f02435205cc06700160f5c1e780b5234a051c01382090d7a012438785d704cd019e0248321004601c2024c00b092a1c342bb84bd0972012410d80670d66172c3c18d2101dd012608e80b5097a1c3402480b90f02177205cc22d0e16174c05c85770aea1d9c30e802f0c6a030a08ec4b9097a15d42bb870b0e1a202c2f185dd0c3a05a40b58767017200bc061c25d0aea04ec190856f091604b42bb8063018604ac37d8673024e03e408e8f6f051e41e205cc00b092a1b8454080b904060c2c17d416b8972202c25e870d1c8505a625e8fdc81f304cc07c809a81af035c07940f9824e03e20b3c06107a604d20b1c50d0fc90476070811d17e9057620f80d2820f107c04d40b1816201b40834151820a03f40a8859d005e205a0a8c105005e05440adc07501a202ba0a8c0fd0175050e31b80d8820b0414001807081fb02540a881428197032c07e4151812a081403840cb819603c20a6c14d07ee0fd475e414d9d6e103c80f414b827600ca06bcd3701ad051605f857f010d050e2aa80708283152c219407785fe01da09fc59100ed04f62528076827715a403b41378dfe01da003c073000d01e601c8078821339441e440e38092038a059c00b23c5018e36580631abd027604e8108814b417c052404f85da0bac0594007800e013a01ec0070079018e003806281f7001c07d4135800e264a099c0071a09028e00380a28263001c1af40c1800e0302097c00706cd04b600382c08257001c0cb40c3800e030a094c007037d049e00384cc823b001c0e04119800e0cb208bc00726590436003928a8217001c8fb4109800e484a083c00716fd04060038a8681fb001c58640f5800e3202079c00718e103c600389fe81d3001c50940e5800e2882070c0071581035e0038aae81ab001c68640d3800e3212066c007181502fe0038cf8817b001c5e140bb800e32d2059c00716b502c60038a50815f001c51240a5800e28f204fc00713a50276003807b0659026e0038d0a8133001c5624087800e334a042c6cb10c21fbc3ca83930296388a03ac007169101c6003807080cb4b2403b405b892e01da02accaf00b632ca023c6e701a9001e0058006806b20a403b403385ae01da016cde300ed000e0018580804714c43b140038a7e18dc0014017822a13dc8a4400f8ad601da003c00f22fa001a007c047005e0b5401a801700ca008c007802d00aa04048e286d30065015619d80330c9e) (q (ReplayFast.packedGroup 6 0x14140108ca1142a18dc54e86cd0012012402084af0fd61fdc027815902060144278821300610146002800b000600d401685810a0a1ab41758b93115e137a027c0050b0214140108001000632848a386370012012402084af0fd61fdc0058a9d0d9a01141c68a15024a00d4016802f102200741f480d9029a084c07180a709e202ac35682eb172622bc90e84de808300d4022802f00020f142008403003208ec74a4009800a18dc00180011942008401c9147001600d4022802f0082004c408801d07d20364109804b078a0f1c011848b18da31bc3108008809700140228003142a000465080210072451c0058035005a160428284af09e21fc417584d517262ea400f8bac802700148a38035002600f47df8e8f197210247d34041800a00e48a3858102aa001431b800500ae000c01a85810a0a013c3f8804109aa3304676804b07ba0f1420a404f800a000c0008ca10042160428284af078a012a020c0050006008401a85810a0a1fc426a8cf10c423efc20c80410915012600280031cf21bbc359804908fe11ec0278bed0bbd013e3308c72809300148a3858102aa053c73c8039000633dc002804b078a1bbc359800b008a00b42c08505000211e40248b9714123234631804d85d6198488d84f080972fb401d4049800a11e402486ef0d9a1acc0058001006a160428283c51972012c1488c5b17163ddc330831b0bbe09447cb404b80960f74681404b8302166c7c64049874e008423f82e5007f0114016800119660344511402182a2011401680011942034450a40138016001408985810b6e0084230848b0716004c0118661089a1c3a014c005000200b436585810a0a29c46504021800a00042c0803f02ae00a200ec02f0002007401080fe808f1b5c33485c507ba0dda022c0050226079c00081e31681010e17682eb16b900ee00282990ddd00c606c8355014100b6018802d007300e4002402d80760014318802f0062167459b8001005a2c6a01dc02f000200ec1e38b1a807700bc5878035005e000458d803b00830f14011c005153a18dc011403b805e0034001802d166d000e0018004805b001401685810a0a00bc5928b47167a11fc01b4039918201f2018c02f008500b6002802f00720312014c005118200143188639158d00060028637000a00046bd838a80030e8c00280010b0214f404a81ec803317f4207840107ea3b7a004d0af07e23bea000c005000e35ec00c85770b0200a429e809500021bbc35a84c5007600b416389d7034e0024234846b00620102016c005000e35ec02289d7000a00ec2bb8019000e1bbc35a84c50b0200a429e80950002445400480dd007200b404090a52192102477c4045800a15dc00c80070dde1ad426291351af6160429e87a3158d00ee0028577000e00ec6bd80450d22346a022c005000e0254054848a808301047738ef907d63bba020c04108060fdc84f4041a14a0fc4856403b800a00642bb8581005214f404a80010d7604dc26280dd0f4600ea00cc0050aee1604014853d012a000400c870f026e03748b3803b859200c601c802c803300142bb80010b0214f42eb8d7b024212ec0148095226a32e48b38ac701ee010401d83a1049e00142c080290a7a00e40188917008a00641fe840f1f5e0c1c819401980320c6408f403ba3ba4ecc01d4045800a160429e8031005200e4000806f1d420c647694041800a16042eb853d22ce176c133403b8366011421b40358c620012016d0151301008e3598e9280333fd41fb8ffa802f18a400240158b020012006c00d0009001e31b80058032001c07e80070002021c0668007000200140a2800b22fa02fc06a80bd08fe058c06f816502da04d404b80ae8013016c09d819f005a11ac03b4005801645f40028023000e0054098800900ea013c1e880070216043436583910bea00d406485e70611002601d8023002a04c4003805b02760434005917d000a04ac245812d17fa018c1c880d301aa17d403a804f00120f1401a80910a15002600b80088077001c02d800100a20f44005800702ce005600a8004802f0264057806d1ac23472004c0d701d100168be8071004600240038575024e19cc00083d102720654330925b04be08b41198913000a039c3c1800b008e01fa004c009024e19cc011809d00be002c02981310145002607e80078032001c0148074800f033402486cb002e0d9437e803b072217d41be84d905da0bf433a80070176002405780990612084c020811701a62f4c07c4049819a0124003c0171122154c00c803b000e026a024c019020a012c02480ba809700ec23f80be809302fc36582fd0262012431585c7002e018409a810d071e17c42b280190a32167c2be80850192012c1198223001601342ee83c51baa362c09b8065010e21a417d8fd8809b078c38686611201012e0f193750a161c3433083a703660da44fe4049807619d400b8127014500ee00c917d01a9008e0148018802f026c32980170046012401d80a48093012c04c40238136194c00b807b0131005e04d86530046038402487030e0a005400b40498046013201bcd8b26ae007a011c64f0135007e1ee86210825005e03d80d50136193c07c826d09c100260ad80ba8003008c01b808d0a62031c117870d07ae00042ef86eb0f010006011808d045e0f3c2988017000211ac2b040018642) (ReplayFast.packedGroup 5 0x2200fc0050c620014017800d003e008c19b8b47003a2cf431091470c6e2c9428383dd006e42bc1e283c706ae3a4c5874023800a18c400286370052141c264802300162edc1ee80370c4242bc1e283c706ae3a4c5c0402980162e6c012d3790009008e005800d1781007e002800d004218dc00f40218002315a00fc0050002007401a80150a6e30dc29e8c2b091e00bc3e88505001631345b88b0107ba00dc31082eb215e0f141e383571d2631fc7288046803b0014000802f00c218dc03c894c803311fc97940138dde0012008c02f000202cc59b4009800200bc00592cc80030014000800316820004008803919660014039802d000600040088ca1003a0dcc00481c9007211fc54792d10051004600280390016011401685810a0a18dc54e86b300220f1400c801314462f040268c82802700148a38035002232e41e286370b0200240a98003002600846788cc50c420f747da4013800a00240e49147005a1604282847f0c26004a00cc005228e00d40088cb9078a18dc2c0800902a6055c01c800b000600b40008435091649cc06c8213003211ec025803d01a2004a00cc0050072000c21a848b0b0200240a9815719ee00fc23c803c8023001431b85810072451c0058003008a00b4282803b003e084c1e3804309e2006450a4009800a004400483c7078a451c00fc0050016011401685810a0a18dc011803b140231945c08213048500260028011078a002448e80390002000c01a8045005e00ac00f847f151e32a431086370046122c0c88108803f00040124011803e00040088025807232ca00fc005000200448a38c91000a002423f8011000224740178045005600e401a802d0d9616042828ca9003e01543e5401d800201145034011800a002401c9147008a004400cca230027011423f8a0b000a00d402285810a0a00dc50d4011800a004448e8039001600b436585810a0a4ce427887ef0d4e0bac5e0859714a500460028637000a00441098045005a160428286ef0d660c0c18385df0c9a11241c940118026001401685810a0a4ce43f884d501a2084c004891d0072000c01a80010206006400386ef0d66007402b8155082a0f6c2ef803b074e03dc1aa8673050209547c780111f3a3e640e581d3022100760058035008a056400e80d880330014109800b006a01140124013800a084c0058035008a004c00c80258092056400e81428033001401680d1042600e40018045005e000400386ef0d66177c01d866101ee1fb47bd4013800a00b406882130c6e00142c08149029e451c00580350002099c06c8013004a0d5400c4009800a451c0058001000600d4022802d0b02))) (q (ReplayFast.packedGroup 3 0x60158015004608cc884825104b6088c00c8007001a000c010800909160004232846108ce0c94013800f0062345c6be900f003d003e007813d00650086001800d005e0082015c023045a001c006802c8047001c01185df0d66004a011c003001a004633080108033001c00c802b004500b600e8ab4803300bc01b8007002a00bc00c402b8056004a00cc02d00f10046008848b00320022010c01108fe2d1c5e08337004100de5cd8337164900160918005023500c62bf8010800b451c002400180020e22016c537000900ae36e800480531b6c0024023800230da00fc00116d1007600082e68013001400f801d016e) (q (ReplayFast.packedGroup 1 0xc1348267045a0072000c001002e000401480128003000454b81228007000400a814f00ba006c0024001806a006400380030002132400680110781) (ReplayFast.packedGroup 0 0x16003401280070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37997 : (runProg 6 (evenMask 217) (s37997,get4 s37997 0) p37997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h63 h64 h79 h84 h93 h94 h100 h103 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have good : Claims4 f s37997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,Z7300,(R u1 Z4 1)⟩,⟨(R u65 Z843 65),(R (R Z5011 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1830 36),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2643,Z6460,Z2643,Z2643⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4079,Z7775,(R (R Z295 u69 69) u72 72)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5261,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R Z2054 u39 39),Z5750,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R Z2899 u64 64),Z6735,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z492,Z4784,Z492,Z492⟩,⟨(R u28 Z1291 28),(R (R Z5351 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2240,Z5866,Z2240,Z2240⟩,⟨(R u62 Z3183 62),Z6880,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z4888 u63 63) u127 127),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R Z1578 u63 63),(R (R Z5463 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2405,Z6152,Z2405,Z2405⟩,⟨Z3505,Z7061,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,Z7474,(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5054,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1888,Z5610,Z1888,Z1888⟩,⟨(R u36 Z2672 36),Z6576,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4319,Z7801,(R u7 Z340 7)⟩,⟨Z1102,Z5287,Z1102,Z1102⟩,⟨(R u121 Z2125 121),(R (R Z5773 u63 63) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2938 57),Z6757,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4805,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1359,Z5387,Z1359,Z1359⟩,⟨(R u36 Z2257 36),Z5957,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3333,Z6899,Z3333,Z3333⟩⟩,⟨⟨Z680,Z4928,Z680,Z680⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5484 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6232,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3585,Z7124,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3831,Z7569,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5208 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1948 u46 46),(R (R Z5631 u63 63) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2735,Z6656,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4595,Z7838,(R u65 Z428 65)⟩,⟨(R u7 Z1143 7),Z5310,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2185 u122 122),Z5799,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2962 121),Z6799,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u28 Z565 28),Z4829,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1404 28),(R Z5413 u117 117),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R Z2289 u100 100),Z6028,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3386,Z6941,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4951 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z5507 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u128 128),Z6300,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3645,Z7166,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3876,Z7631,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1015 84),(R Z5230 u93 93),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5717,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6712,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z476,Z4738,Z476,Z476⟩,⟨(R u84 Z1221 84),(R Z5329 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2217,(R (R Z5831 u63 63) u127 127),Z2217,Z2217⟩,⟨(R u121 Z3058 121),Z6857,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z597 u92 92),Z4865,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1472,Z5433,Z1472,Z1472⟩,⟨Z2344,Z6083,Z2344,Z2344⟩,⟨Z3456,Z7005,Z3456,Z3456⟩⟩,⟨⟨Z784,(R (R Z4975 u93 93) u117 117),Z784,Z784⟩,⟨(R u103 Z1802 103),(R (R Z5538 u93 93) u117 117),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6380,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,⟨Z3674,Z7259,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3750,Z7391,(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z5026,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1834 36),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2655,Z6480,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),Z4201,Z7780,(R u7 Z302 7)⟩,⟨Z1076,(R (R Z5267 u63 63) u127 127),Z1076,Z1076⟩,⟨Z2070,Z5754,Z2070,Z2070⟩,⟨Z2910,Z6740,Z2910,Z2910⟩⟩,⟨⟨Z514,Z4790,Z514,Z514⟩,⟨Z1313,(R Z5369 u117 117),Z1313,Z1313⟩,⟨Z2245,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2245,Z2245⟩,⟨(R u126 Z3197 126),Z6886,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z653,(R Z4898 u117 117),Z653,Z653⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5469 u117 117),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2427 u39 39) u63 63),Z6172,(R (R Z2427 u39 39) u63 63),(R (R Z2427 u39 39) u63 63)⟩,⟨Z3531,Z7066,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3806,Z7510,Z35⟩,⟨(R u84 Z901 84),(R Z5194 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1897 u39 39),Z5615,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u114 Z2694 114),Z6592,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4387 u93 93),Z7813,(R u7 Z344 7)⟩,⟨Z1114,(R (R Z5291 u63 63) u127 127),Z1114,Z1114⟩,⟨(R Z2157 u46 46),(R (R Z5782 u63 63) u127 127),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2945 57),Z6762,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,Z4810,Z548,Z548⟩,⟨Z1386,(R Z5393 u117 117),Z1386,Z1386⟩,⟨Z2261,Z5972,Z2261,Z2261⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨Z691,Z4934,Z691,Z691⟩,⟨Z1659,Z5489,Z1659,Z1659⟩,⟨Z2484,Z6248,Z2484,Z2484⟩,⟨Z3593,Z7148,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7601,(R u65 Z69 65)⟩,⟨(R u84 Z947 84),Z5213,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1954,(R (R Z5637 u63 63) u127 127),Z1954,Z1954⟩,⟨Z2743,Z6675,Z2743,Z2743⟩⟩,⟨⟨Z440,(R (R Z4647 u63 63) u127 127),Z7846,Z440⟩,⟨(R u7 Z1149 7),Z5314,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2189,(R (R Z5810 u63 63) u127 127),Z2189,Z2189⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6811,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z576,Z4835,Z576,Z576⟩,⟨(R u28 Z1413 28),(R (R Z5417 u63 63) u127 127),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2294 u100 100),Z6036,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3415,Z6954,Z3415,Z3415⟩⟩,⟨⟨Z758,Z4956,Z758,Z758⟩,⟨(R Z1737 u50 50),(R Z5512 u93 93),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6324,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3652,Z7176,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z261,Z3881,Z7656,Z261⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R (R Z5234 u63 63) u93 93) u127 127),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5730,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2826,Z6716,Z2826,Z2826⟩⟩,⟨⟨Z480,Z4748,Z480,Z480⟩,⟨Z1235,(R Z5337 u93 93),Z1235,Z1235⟩,⟨Z2222,(R (R Z5836 u63 63) u127 127),Z2222,Z2222⟩,⟨Z3071,Z6861,Z3071,Z3071⟩⟩,⟨⟨Z605,Z4871,Z605,Z605⟩,⟨(R u62 Z1510 62),Z5438,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2380 126),Z6095,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,Z7022,Z3471,Z3471⟩⟩,⟨⟨Z803,Z4980,Z803,Z803⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5549 u93 93),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2619,Z6404,Z2619,Z2619⟩,⟨Z3696,Z7265,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,Z7456,(R u1 Z14 1)⟩,⟨Z859,(R (R Z5035 u63 63) u127 127),Z859,Z859⟩,⟨(R u36 Z1838 36),Z5600,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2660,Z6500,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4251 u63 63) u127 127),Z7789,(R u7 Z309 7)⟩,⟨Z1080,Z5274,Z1080,Z1080⟩,⟨(R u57 Z2089 57),(R (R Z5760 u63 63) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2920,Z6744,Z2920,Z2920⟩⟩,⟨⟨Z519,(R Z4795 u117 117),Z519,Z519⟩,⟨(R (R Z1339 u94 94) u122 122),Z5373,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2249,Z5902,Z2249,Z2249⟩,⟨Z3318,Z6890,Z3318,Z3318⟩⟩,⟨⟨Z660,(R (R Z4902 u63 63) u127 127),Z660,Z660⟩,⟨Z1608,Z5473,Z1608,Z1608⟩,⟨(R u103 Z2438 103),Z6188,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3550,Z7078,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7538,(R u1 Z39 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5199,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u103 Z1908 103),(R Z5621 u117 117),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u84 Z2701 84),Z6604,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4443,Z7826,(R u1 Z398 1)⟩,⟨(R Z1126 u94 94),(R (R Z5297 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2164,Z5786,Z2164,Z2164⟩,⟨(R u121 Z2954 121),Z6780,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z553,(R Z4815 u93 93),Z553,Z553⟩,⟨(R Z1391 u92 92),Z5398,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z5988,Z2272,Z2272⟩,⟨Z3357,Z6915,Z3357,Z3357⟩⟩,⟨⟨(R Z703 u94 94),(R Z4938 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5493 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2491,Z6268,Z2491,Z2491⟩,⟨Z3602,Z7154,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,Z7605,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z999 84),Z5220,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1963,(R Z5648 u117 117),Z1963,Z1963⟩,⟨(R u62 Z2780 62),Z6683,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z459,(R (R Z4707 u63 63) u127 127),Z459,Z459⟩,⟨Z1198,Z5319,Z1198,Z1198⟩,⟨Z2200,(R (R Z5815 u63 63) u127 127),Z2200,Z2200⟩,⟨(R u57 Z3021 57),Z6848,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z583,Z4852,Z583,Z583⟩,⟨Z1450,(R Z5423 u93 93),Z1450,Z1450⟩,⟨(R Z2316 u46 46),Z6052,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,Z6966,Z3427,Z3427⟩⟩,⟨⟨Z771,Z4963,Z771,Z771⟩,⟨(R u114 Z1755 114),(R (R Z5517 u93 93) u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u114 Z2589 114),Z6332,(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3661,Z7198,Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z269,Z4007,Z7683,Z269⟩,⟨Z1027,Z5239,Z1027,Z1027⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5736,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u103 Z2857 103),Z6725,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨Z484,(R Z4770 u93 93),Z484,Z484⟩,⟨(R u121 Z1265 121),Z5342,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2230,(R (R Z5846 u63 63) u127 127),Z2230,Z2230⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6867,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z620,(R (R Z4875 u63 63) u127 127),Z620,Z620⟩,⟨(R u62 Z1518 62),(R (R Z5442 u63 63) u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2388 126),Z6112,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3491,Z7032,Z3491,Z3491⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4986,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨(R u36 Z1822 36),(R Z5559 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2626,Z6424,Z2626,Z2626⟩,⟨Z3712,Z7273,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,Z7463,(R u1 Z18 1)⟩,⟨(R (R Z887 u20 20) u50 50),Z5048,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u36 Z1844 36),Z5605,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2664,Z6520,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z4279,Z7796,(R u7 Z336 7)⟩,⟨Z1089,(R Z5281 u117 117),Z1089,Z1089⟩,⟨(R u121 Z2117 121),Z5769,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2928 u128 128),Z6749,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z535,(R Z4799 u93 93),Z535,Z535⟩,⟨(R u28 Z1347 28),Z5380,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u36 Z2253 36),Z5926,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R Z675 u46 46),(R Z4923 u93 93),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1617 28),Z5479,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2461,Z6212,Z2461,Z2461⟩,⟨Z3572,Z7102,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7559,(R u1 Z43 1)⟩,⟨(R u114 Z909 114),(R Z5204 u117 117),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1928,Z5625,Z1928,Z1928⟩,⟨(R u84 Z2710 84),Z6636,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u65 Z421 65),Z4543,Z7831,(R u65 Z421 65)⟩,⟨(R u7 Z1135 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2175,Z5793,Z2175,Z2175⟩,⟨(R u121 Z2958 121),Z6788,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4824 u93 93),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1397 28),Z5409,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2280,Z6012,Z2280,Z2280⟩,⟨Z3378,Z6928,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z713 7),Z4945,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5503 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),Z6284,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3613,Z7159,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3868,Z7625,(R Z162 u20 20)⟩,⟨(R u84 Z1006 84),(R Z5225 u93 93),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1973,(R (R Z5652 u63 63) u127 127),Z1973,Z1973⟩,⟨(R u62 Z2792 62),Z6692,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z469,(R (R Z4731 u63 63) u127 127),Z469,Z469⟩,⟨Z1206,Z5324,Z1206,Z1206⟩,⟨Z2208,(R (R Z5822 u63 63) u127 127),Z2208,Z2208⟩,⟨(R u57 Z3034 57),Z6853,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z593 u92 92),(R (R Z4858 u63 63) u127 127),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1464,(R Z5428 u93 93),Z1464,Z1464⟩,⟨Z2330,Z6075,Z2330,Z2330⟩,⟨Z3446,Z6980,Z3446,Z3446⟩⟩,⟨⟨Z779,(R Z4968 u93 93),Z779,Z779⟩,⟨(R Z1760 u100 100),(R Z5532 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u114 Z2602 114),Z6356,(R u114 Z2602 114),(R u114 Z2602 114)⟩,⟨Z3668,Z7223,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z291,Z4021,Z7726,Z291⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R u36 Z2041 36),(R (R Z5746 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z2884,Z6731,Z2884,Z2884⟩⟩,⟨⟨Z488,Z4776,Z488,Z488⟩,⟨(R u121 Z1277 121),Z5347,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2236,(R (R Z5852 u63 63) u127 127),Z2236,Z2236⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6875,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z625,Z4881,Z625,Z625⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6128,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,Z7047,Z3498,Z3498⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4990 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1826 36),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2634,Z6440,Z2634,Z2634⟩,⟨Z3718,Z7283,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3738,Z7302,(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z5018,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1831 36),(R (R Z5581 u93 93) u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2646,Z6468,Z2646,Z2646⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4091,Z7777,(R (R Z296 u69 69) u72 72)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5264 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u103 Z2058 103),(R (R Z5751 u63 63) u127 127),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2900 u64 64),Z6736,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z493,Z4786,Z493,Z493⟩,⟨(R u28 Z1299 28),Z5364,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2241,(R (R Z5867 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u62 Z3188 62),Z6881,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z4895,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R Z1579 u63 63),Z5464,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2423 u39 39),Z6156,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3506,Z7063,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,Z7479,(R u65 Z32 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R (R Z5055 u63 63) u127 127),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1893 u39 39),Z5612,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u36 Z2674 36),Z6580,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4365 u63 63) u127 127),Z7808,(R u7 Z341 7)⟩,⟨Z1103,(R Z5288 u117 117),Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z5779 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z6758,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4806,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1367,Z5388,Z1367,Z1367⟩,⟨Z2258,Z5960,Z2258,Z2258⟩,⟨Z3335,Z6900,Z3335,Z3335⟩⟩,⟨⟨Z683,Z4930,Z683,Z683⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5485,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6236,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3586,Z7145,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,Z7574,(R u65 Z66 65)⟩,⟨(R Z942 u20 20),Z5209,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1949 u46 46),(R Z5634 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2738,Z6664,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4619 u63 63) u127 127),Z7843,(R u65 Z430 65)⟩,⟨(R u7 Z1145 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2186 u122 122),Z5800,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2963 121),Z6801,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4831,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1406 28),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2290 u100 100),Z6029,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3388,Z6942,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z722 7),(R Z4952 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,(R (R Z5508 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2507,Z6304,Z2507,Z2507⟩,⟨Z3647,Z7168,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3877,Z7639,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5231 u93 93) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5722,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6713,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z477,Z4740,Z477,Z477⟩,⟨Z1223,(R Z5332 u93 93),Z1223,Z1223⟩,⟨Z2219,(R Z5832 u117 117),Z2219,Z2219⟩,⟨(R u121 Z3059 121),Z6858,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z598 u92 92),Z4866,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u62 Z1504 62),Z5434,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2346,Z6084,Z2346,Z2346⟩,⟨Z3458,Z7011,Z3458,Z3458⟩⟩,⟨⟨Z796,(R Z4976 u93 93),Z796,Z796⟩,⟨(R u103 Z1803 103),(R Z5540 u93 93),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6384,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3675,Z7261,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3752,Z7393,(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R Z5028 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1835 36),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2657,Z6484,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z303 7),Z4219,Z7781,(R u7 Z303 7)⟩,⟨Z1077,Z5268,Z1077,Z1077⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5757 u117 117),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2911,Z6741,Z2911,Z2911⟩⟩,⟨⟨Z515,Z4791,Z515,Z515⟩,⟨Z1322,Z5370,Z1322,Z1322⟩,⟨Z2246,(R (R (R Z5871 u63 63) u117 117) u127 127),Z2246,Z2246⟩,⟨(R u126 Z3198 126),Z6887,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z654,(R Z4899 u117 117),Z654,Z654⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5470,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2428,Z6176,Z2428,Z2428⟩,⟨Z3545,Z7067,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,Z7518,(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z5195,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u103 Z1898 103),(R (R Z5616 u63 63) u127 127),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6596,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z387,(R Z4411 u93 93),Z7823,Z387⟩,⟨Z1118,(R Z5294 u117 117),Z1118,Z1118⟩,⟨(R Z2159 u46 46),(R Z5783 u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2946 57),Z6763,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4811,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R Z1388 u92 92),Z5394,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2262 36),Z5976,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨(R Z699 u94 94),Z4935,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1663 1),(R Z5490 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6252,Z2485,Z2485⟩,⟨Z3594,Z7149,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3858,Z7602,(R u65 Z70 65)⟩,⟨(R u84 Z952 84),Z5217,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1957,Z5645,Z1957,Z1957⟩,⟨Z2744,Z6676,Z2744,Z2744⟩⟩,⟨⟨Z452,(R (R Z4671 u63 63) u127 127),Z7847,Z452⟩,⟨Z1182,Z5316,Z1182,Z1182⟩,⟨Z2194,(R Z5812 u117 117),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6813,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z577,Z4836,Z577,Z577⟩,⟨(R u28 (R Z1415 u20 20) 28),(R Z5418 u93 93),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨Z3422,Z6955,Z3422,Z3422⟩⟩,⟨⟨Z762,Z4957,Z762,Z762⟩,⟨Z1743,(R Z5513 u93 93),Z1743,Z1743⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6325,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3653,Z7189,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z262,Z3975,Z7659,Z262⟩,⟨(R (R u84 Z1022 84) u92 92),Z5236,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u103 (R u71 Z2018 71) 103),(R (R Z5731 u63 63) u127 127),(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R Z2848 u39 39),Z6718,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨Z481,Z4749,Z481,Z481⟩,⟨(R u57 Z1239 57),(R Z5338 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2223,(R (R Z5837 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u28 Z3091 28),Z6864,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z606,(R Z4872 u117 117),Z606,Z606⟩,⟨(R u62 Z1513 62),(R Z5439 u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 Z2382 126),Z6100,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3473,Z7027,Z3473,Z3473⟩⟩,⟨⟨(R (R Z805 u72 72) u79 79),Z4981,(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨(R u36 Z1819 36),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2620,Z6408,Z2620,Z2620⟩,⟨Z3707,Z7266,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,Z7457,(R u1 Z15 1)⟩,⟨Z864,Z5040,Z864,Z864⟩,⟨(R u36 Z1839 36),Z5601,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2661,Z6508,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z314 7),Z4255,Z7790,(R u7 Z314 7)⟩,⟨Z1081,Z5275,Z1081,Z1081⟩,⟨(R u57 Z2095 57),(R Z5764 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2923,Z6745,Z2923,Z2923⟩⟩,⟨⟨Z522,Z4796,Z522,Z522⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z5375,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2250 36),Z5906,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3319,Z6892,Z3319,Z3319⟩⟩,⟨⟨Z663,(R (R Z4903 u63 63) u127 127),Z663,Z663⟩,⟨(R u28 Z1611 28),Z5474,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6192,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3564,Z7079,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3824,Z7547,(R u1 Z40 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5200,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5622,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u114 Z2703 114),Z6620,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4453 u117 117),Z7827,(R u1 Z404 1)⟩,⟨(R Z1127 u94 94),(R Z5303 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2166,(R (R Z5787 u63 63) u127 127),Z2166,Z2166⟩,⟨(R u121 Z2955 121),Z6784,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4818 u93 93),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R Z1392 u92 92),Z5400,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,Z5996,Z2274,Z2274⟩,⟨Z3372,Z6918,Z3372,Z3372⟩⟩,⟨⟨(R Z704 u94 94),Z4939,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1692 65),(R Z5499 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2493,Z6272,Z2493,Z2493⟩,⟨Z3609,Z7155,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3862,Z7607,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z5221 u63 63) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1969,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1969,Z1969⟩,⟨(R u62 Z2781 62),Z6684,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z461,(R Z4709 u117 117),Z461,Z461⟩,⟨(R Z1203 u20 20),Z5320,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2202,(R (R Z5816 u63 63) u127 127),Z2202,Z2202⟩,⟨(R u57 Z3022 57),Z6849,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z585,(R Z4855 u117 117),Z585,Z585⟩,⟨Z1455,(R Z5424 u93 93),Z1455,Z1455⟩,⟨(R Z2318 u46 46),Z6056,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z6974,Z3428,Z3428⟩⟩,⟨⟨Z773,Z4964,Z773,Z773⟩,⟨Z1756,(R Z5518 u93 93),Z1756,Z1756⟩,⟨(R u114 Z2590 114),Z6340,(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3663,Z7200,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z270,Z4011,Z7686,Z270⟩,⟨Z1032,Z5240,Z1032,Z1032⟩,⟨(R u103 (R u71 Z2023 71) 103),(R (R Z5737 u63 63) u127 127),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6726,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z485,Z4773,Z485,Z485⟩,⟨(R u121 Z1270 121),Z5343,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2233,(R (R (R Z5849 u63 63) u117 117) u127 127),Z2233,Z2233⟩,⟨(R (R Z3121 u92 92) u122 122),Z6868,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z621,Z4878,Z621,Z621⟩,⟨(R u62 Z1519 62),Z5455,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2390 126),Z6116,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3493,Z7037,Z3493,Z3493⟩⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z4987 u117 117),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R u36 Z1823 36),(R (R Z5562 u93 93) u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2630,Z6428,Z2630,Z2630⟩,⟨Z3713,Z7275,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7469,(R u65 Z21 65)⟩,⟨(R (R Z888 u20 20) u50 50),(R (R Z5050 u63 63) u127 127),(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1871,Z5606,Z1871,Z1871⟩,⟨Z2665,Z6524,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z4303,Z7798,(R u7 Z337 7)⟩,⟨Z1090,Z5282,Z1090,Z1090⟩,⟨(R u121 Z2119 121),(R Z5770 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2929 u128 128),Z6751,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4800,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u28 Z1349 28),(R (R Z5381 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2254,Z5930,Z2254,Z2254⟩,⟨Z3324,Z6896,Z3324,Z3324⟩⟩,⟨⟨(R Z677 u46 46),Z4924,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1623 28),(R (R Z5480 u63 63) u127 127),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2463,Z6216,Z2463,Z2463⟩,⟨Z3581,Z7106,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3828,Z7560,(R u65 Z62 65)⟩,⟨(R u114 Z910 114),Z5205,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1931,(R Z5628 u117 117),Z1931,Z1931⟩,⟨Z2722,Z6644,Z2722,Z2722⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4551 u63 63) u127 127),Z7833,(R u65 Z422 65)⟩,⟨(R u7 Z1137 7),(R Z5307 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,Z5794,Z2177,Z2177⟩,⟨(R u121 Z2959 121),Z6789,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1398 28),Z5410,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2281,Z6016,Z2281,Z2281⟩,⟨Z3382,Z6932,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z714 7),Z4947,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5504 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2503 u128 128),Z6288,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3620,Z7161,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3873,Z7626,(R u84 Z181 84)⟩,⟨(R u84 Z1008 84),(R Z5226 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1974,Z5714,Z1974,Z1974⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6695,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z470,Z4734,Z470,Z470⟩,⟨(R Z1207 u20 20),Z5325,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2210,(R Z5828 u117 117),Z2210,Z2210⟩,⟨(R u121 Z3046 121),Z6854,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z594,Z4859,Z594,Z594⟩,⟨Z1469,(R Z5429 u93 93),Z1469,Z1469⟩,⟨Z2334,Z6076,Z2334,Z2334⟩,⟨Z3447,Z6988,Z3447,Z3447⟩⟩,⟨⟨Z780,(R Z4969 u93 93),Z780,Z780⟩,⟨Z1765,(R Z5533 u93 93),Z1765,Z1765⟩,⟨(R u114 Z2605 114),Z6360,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3670,Z7224,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z292,Z4023,Z7728,Z292⟩,⟨Z1047,(R (R Z5246 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u36 Z2042 36),(R Z5747 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z2885,Z6732,Z2885,Z2885⟩⟩,⟨⟨Z489,(R Z4780 u117 117),Z489,Z489⟩,⟨(R Z1282 u93 93),(R Z5348 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2237,(R Z5863 u117 117),Z2237,Z2237⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6876,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4882 u63 63) u127 127),Z632,Z632⟩,⟨Z1554,(R Z5460 u117 117),Z1554,Z1554⟩,⟨Z2396,Z6136,Z2396,Z2396⟩,⟨Z3500,Z7048,Z3500,Z3500⟩⟩,⟨⟨(R u1 Z823 1),Z5005,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2636,Z6444,Z2636,Z2636⟩,⟨Z3719,Z7285,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3739,Z7303,(R u1 Z6 1)⟩,⟨(R u65 Z847 65),Z5019,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1832 36),(R (R Z5582 u93 93) u117 117),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2649,Z6472,Z2649,Z2649⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4095,Z7778,(R (R Z297 u69 69) u72 72)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5265,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u103 Z2059 103),(R (R Z5752 u63 63) u127 127),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2902 u64 64),Z6737,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z500,Z4788,Z500,Z500⟩,⟨(R u28 Z1300 28),Z5366,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2242,(R (R Z5868 u63 63) u127 127),Z2242,Z2242⟩,⟨(R u62 Z3192 62),Z6884,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z4896,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5466,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2425 u39 39) u63 63),Z6160,(R (R Z2425 u39 39) u63 63),(R (R Z2425 u39 39) u63 63)⟩,⟨Z3517,Z7064,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7484,(R u65 Z33 65)⟩,⟨(R u114 Z897 114),(R (R Z5056 u63 63) u127 127),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1894 u39 39),(R Z5613 u117 117),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u36 Z2683 36),Z6584,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4367 u63 63) u127 127),Z7809,(R u7 Z342 7)⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z5780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2943 57),Z6759,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z546,Z4808,Z546,Z546⟩,⟨Z1379,(R (R Z5389 u63 63) u127 127),Z1379,Z1379⟩,⟨(R u36 Z2259 36),Z5964,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3337,Z6902,Z3337,Z3337⟩⟩,⟨⟨Z687,Z4932,Z687,Z687⟩,⟨(R (R Z1656 u94 94) u128 128),Z5486,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2479 u64 64),Z6240,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3589,Z7146,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,Z7598,(R u65 Z67 65)⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨(R Z1950 u46 46),Z5635,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2740,Z6668,Z2740,Z2740⟩⟩,⟨⟨(R u65 Z431 65),(R Z4633 u117 117),Z7844,(R u65 Z431 65)⟩,⟨(R u7 Z1146 7),(R (R Z5312 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u122 122),(R (R Z5801 u63 63) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6802,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z573,Z4833,Z573,Z573⟩,⟨(R u28 Z1407 28),Z5415,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2292 u100 100),Z6031,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3390,Z6946,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z723 7),Z4953,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,(R Z5510 u93 93),Z1712,Z1712⟩,⟨(R u57 Z2518 57),Z6308,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7169,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3878,Z7641,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5232 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u103 (R u71 Z2012 71) 103),(R (R Z5724 u63 63) u127 127),(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R u126 Z2818 126),Z6714,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z478,Z4742,Z478,Z478⟩,⟨(R u84 Z1226 84),(R Z5333 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2220,(R Z5833 u117 117),Z2220,Z2220⟩,⟨(R u121 Z3060 121),Z6859,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z599,(R (R Z4867 u63 63) u127 127),Z599,Z599⟩,⟨(R u62 Z1507 62),Z5435,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2347,Z6088,Z2347,Z2347⟩,⟨Z3469,Z7017,Z3469,Z3469⟩⟩,⟨⟨Z797,(R Z4977 u93 93),Z797,Z797⟩,⟨Z1805,(R (R (R Z5541 u63 63) u93 93) u127 127),Z1805,Z1805⟩,⟨(R (R u114 Z2612 114) u122 122),Z6392,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,⟨Z3677,Z7262,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,Z7440,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5031,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1836 36),Z5598,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2658,Z6488,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z304 7),Z4243,Z7783,(R u7 Z304 7)⟩,⟨Z1078,Z5270,Z1078,Z1078⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨Z2914,Z6742,Z2914,Z2914⟩⟩,⟨⟨Z517,Z4792,Z517,Z517⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z5371,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R u36 Z2247 36),(R (R Z5872 u63 63) u127 127),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u126 Z3207 126),Z6888,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z655,(R (R (R Z4900 u63 63) u117 117) u127 127),Z655,Z655⟩,⟨Z1606,Z5471,Z1606,Z1606⟩,⟨(R u103 Z2429 103),Z6180,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3546,Z7075,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3820,Z7520,(R u1 Z37 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5197,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R u103 Z1899 103),Z5618,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2697,Z6597,Z2697,Z2697⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4419 u63 63) u93 93) u127 127),Z7824,(R u1 Z389 1)⟩,⟨(R Z1123 u94 94),Z5295,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2161 u46 46),(R Z5784 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),Z6764,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,(R (R Z4812 u63 63) u127 127),Z551,Z551⟩,⟨(R Z1389 u92 92),Z5395,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,Z5980,Z2269,Z2269⟩,⟨Z3353,Z6912,Z3353,Z3353⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4936 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1666 1),Z5491,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z6260,Z2487,Z2487⟩,⟨Z3595,Z7152,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7603,(R u65 Z71 65)⟩,⟨(R (R Z969 u67 67) u87 87),(R Z5218 u117 117),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1961,(R (R Z5646 u63 63) u127 127),Z1961,Z1961⟩,⟨Z2772,Z6680,Z2772,Z2772⟩⟩,⟨⟨Z453,(R Z4693 u117 117),Z7848,Z453⟩,⟨Z1186,Z5317,Z1186,Z1186⟩,⟨Z2196,(R (R (R Z5813 u63 63) u117 117) u127 127),Z2196,Z2196⟩,⟨Z3018,Z6817,Z3018,Z3018⟩⟩,⟨⟨Z579,(R (R Z4837 u63 63) u127 127),Z579,Z579⟩,⟨(R u28 (R Z1416 u20 20) 28),(R Z5420 u93 93),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2310,Z6044,Z2310,Z2310⟩,⟨Z3424,Z6957,Z3424,Z3424⟩⟩,⟨⟨Z769,Z4961,Z769,Z769⟩,⟨(R u114 Z1744 114),(R Z5514 u93 93),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u121 Z2547 121),Z6328,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3656,Z7193,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z267,Z3983,Z7669,Z267⟩,⟨Z1023,Z5237,Z1023,Z1023⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5733,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R (R Z2850 u39 39) u63 63),Z6723,(R (R Z2850 u39 39) u63 63),(R (R Z2850 u39 39) u63 63)⟩⟩,⟨⟨Z482,(R (R Z4750 u63 63) u127 127),Z482,Z482⟩,⟨(R u57 Z1242 57),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2224,Z5844,Z2224,Z2224⟩,⟨(R Z3092 u64 64),Z6865,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z609,Z4873,Z609,Z609⟩,⟨(R u62 Z1515 62),Z5440,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2384 126),Z6104,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3488,Z7029,Z3488,Z3488⟩⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z4983,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u36 Z1820 36),(R Z5552 u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2623,Z6416,Z2623,Z2623⟩,⟨Z3708,Z7267,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,Z7458,(R u1 Z16 1)⟩,⟨(R Z885 u20 20),(R (R Z5041 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1840 36),Z5603,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨Z2662,Z6512,Z2662,Z2662⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4263,Z7793,(R (R u7 Z317 7) u39 39)⟩,⟨Z1082,(R (R Z5276 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2112 121),Z5766,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2925 u128 128),Z6746,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z523,Z4797,Z523,Z523⟩,⟨Z1341,Z5377,Z1341,Z1341⟩,⟨(R u36 Z2251 36),Z5910,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3320,Z6893,Z3320,Z3320⟩⟩,⟨⟨Z664,Z4921,Z664,Z664⟩,⟨(R u28 Z1612 28),Z5476,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨Z2454,Z6200,Z2454,Z2454⟩,⟨Z3566,Z7091,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3825,Z7548,(R u1 Z41 1)⟩,⟨Z907,Z5201,Z907,Z907⟩,⟨Z1924,Z5623,Z1924,Z1924⟩,⟨(R u114 (R u84 Z2705 84) 114),Z6628,(R u114 (R u84 Z2705 84) 114),(R u114 (R u84 Z2705 84) 114)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4467 u63 63) u127 127),Z7828,(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),Z5304,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2171,(R (R Z5788 u63 63) u127 127),Z2171,Z2171⟩,⟨(R u121 Z2956 121),Z6785,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4819 u93 93),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2275,Z6004,Z2275,Z2275⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z707 7),Z4941,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5500,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z6276,Z2495,Z2495⟩,⟨Z3610,Z7156,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3863,Z7613,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5222 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1971,Z5650,Z1971,Z1971⟩,⟨(R u62 Z2786 62),Z6685,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z462,(R Z4711 u117 117),Z462,Z462⟩,⟨(R Z1204 u20 20),Z5322,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2206,Z5818,Z2206,Z2206⟩,⟨(R u57 Z3032 57),Z6851,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z587,Z4856,Z587,Z587⟩,⟨Z1459,(R Z5426 u93 93),Z1459,Z1459⟩,⟨(R Z2319 u46 46),Z6060,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,Z6977,Z3430,Z3430⟩⟩,⟨⟨Z774,(R (R Z4965 u63 63) u127 127),Z774,Z774⟩,⟨(R u114 Z1757 114),(R Z5519 u93 93),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u114 Z2596 114),Z6348,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3665,Z7215,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z271,Z4015,Z7701,Z271⟩,⟨Z1038,(R Z5243 u117 117),Z1038,Z1038⟩,⟨(R u103 Z2024 103),(R Z5743 u117 117),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2878,Z6727,Z2878,Z2878⟩⟩,⟨⟨Z486,Z4774,Z486,Z486⟩,⟨(R u121 Z1271 121),Z5344,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2234,Z5850,Z2234,Z2234⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6869,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z623,(R Z4879 u117 117),Z623,Z623⟩,⟨(R u62 Z1520 62),Z5456,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z6120,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3495,Z7038,Z3495,Z3495⟩⟩,⟨⟨Z811,Z4988,Z811,Z811⟩,⟨(R u36 Z1824 36),(R Z5563 u93 93),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨Z2631,Z6432,Z2631,Z2631⟩,⟨Z3715,Z7276,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3784,Z7471,(R u65 Z22 65)⟩,⟨(R (R Z890 u20 20) u50 50),(R Z5052 u117 117),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1876,(R (R Z5607 u63 63) u127 127),Z1876,Z1876⟩,⟨Z2666,Z6528,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4309 u63 63) u127 127),Z7799,(R u7 Z338 7)⟩,⟨Z1100,(R (R Z5284 u63 63) u127 127),Z1100,Z1100⟩,⟨(R u121 Z2121 121),Z5771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2930 u128 128),Z6755,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4802,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1352,Z5383,Z1352,Z1352⟩,⟨Z2255,Z5942,Z2255,Z2255⟩,⟨Z3325,Z6897,Z3325,Z3325⟩⟩,⟨⟨(R Z678 u46 46),Z4926,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1640,Z5481,Z1640,Z1640⟩,⟨Z2472,Z6220,Z2472,Z2472⟩,⟨Z3582,Z7113,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3829,Z7562,(R u65 Z63 65)⟩,⟨Z917,Z5206,Z917,Z917⟩,⟨Z1937,Z5629,Z1937,Z1937⟩,⟨Z2729,Z6648,Z2729,Z2729⟩⟩,⟨⟨(R u65 Z424 65),Z4555,Z7835,(R u65 Z424 65)⟩,⟨(R u7 Z1139 7),(R Z5308 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2180,(R (R Z5795 u63 63) u127 127),Z2180,Z2180⟩,⟨(R u121 Z2960 121),Z6791,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u28 Z562 28),Z4827,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1400 28),(R (R Z5411 u63 63) u127 127),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2284,Z6020,Z2284,Z2284⟩,⟨Z3384,Z6933,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z716 7),Z4949,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2504 u128 128),Z6292,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3641,Z7163,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z3874,Z7628,(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u84 Z1009 84),(R Z5227 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1975,Z5715,Z1975,Z1975⟩,⟨(R u126 Z2812 126),Z6700,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z472,Z4735,Z472,Z472⟩,⟨(R Z1208 u20 20),(R (R Z5326 u63 63) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2212,Z5829,Z2212,Z2212⟩,⟨(R u121 Z3047 121),Z6855,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4861,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1470,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1470,Z1470⟩,⟨Z2336,Z6080,Z2336,Z2336⟩,⟨Z3452,Z6990,Z3452,Z3452⟩⟩,⟨⟨Z782,(R Z4971 u93 93),Z782,Z782⟩,⟨(R u36 Z1773 36),(R Z5534 u93 93),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R (R u114 Z2607 114) u122 122),Z6368,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,⟨Z3671,Z7226,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z293,(R (R Z4047 u63 63) u127 127),Z7769,Z293⟩,⟨Z1049,Z5258,Z1049,Z1049⟩,⟨Z2044,(R Z5748 u117 117),Z2044,Z2044⟩,⟨Z2888,Z6733,Z2888,Z2888⟩⟩,⟨⟨Z490,Z4782,Z490,Z490⟩,⟨Z1288,Z5349,Z1288,Z1288⟩,⟨Z2238,(R Z5864 u117 117),Z2238,Z2238⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6877,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z4886,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨Z1574,Z5461,Z1574,Z1574⟩,⟨Z2401,Z6144,Z2401,Z2401⟩,⟨Z3501,Z7050,Z3501,Z3501⟩⟩,⟨⟨(R u1 Z827 1),Z5007,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1828 36),(R (R Z5577 u93 93) u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2637,Z6448,Z2637,Z2637⟩,⟨Z3733,Z7288,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3741,Z7369,(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R Z5020 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1833 36),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2652,Z6476,Z2652,Z2652⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4119 u63 63) u127 127),Z7779,(R Z298 u69 69)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5266,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u103 Z2064 103),Z5753,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R Z2904 u64 64),Z6739,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z503,Z4789,Z503,Z503⟩,⟨(R u28 Z1302 28),Z5368,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2244 36),(R Z5869 u117 117),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6885,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4897 u63 63) u127 127),Z652,Z652⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5468,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R (R Z2426 u39 39) u63 63),Z6168,(R (R Z2426 u39 39) u63 63),(R (R Z2426 u39 39) u63 63)⟩,⟨Z3519,Z7065,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3805,Z7508,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u114 Z899 114),Z5193,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1895 u39 39),Z5614,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u114 Z2693 114),Z6585,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4383 u93 93),Z7810,(R u7 Z343 7)⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨Z2136,Z5781,Z2136,Z2136⟩,⟨(R u57 Z2944 57),Z6760,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z547,(R Z4809 u117 117),Z547,Z547⟩,⟨Z1384,Z5390,Z1384,Z1384⟩,⟨(R u36 Z2260 36),Z5968,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3341,Z6903,Z3341,Z3341⟩⟩,⟨⟨Z689,(R Z4933 u117 117),Z689,Z689⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5487 u63 63) u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6244,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3591,Z7147,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,Z7599,(R u65 Z68 65)⟩,⟨(R u84 Z945 84),Z5212,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1951,Z5636,Z1951,Z1951⟩,⟨Z2741,Z6672,Z2741,Z2741⟩⟩,⟨⟨Z436,(R (R Z4645 u63 63) u127 127),Z7845,Z436⟩,⟨(R u7 Z1148 7),(R Z5313 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u122 122),Z5808,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6810,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z574,(R Z4834 u117 117),Z574,Z574⟩,⟨(R u28 Z1410 28),(R (R Z5416 u63 63) u127 127),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2293 u100 100),Z6032,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3413,Z6947,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z725 7),Z4955,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R Z5511 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6316,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3651,Z7170,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z247,Z3879,Z7655,Z247⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5233 u93 93),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5725,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2825,Z6715,Z2825,Z2825⟩⟩,⟨⟨Z479,Z4743,Z479,Z479⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5335 u93 93),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2221,(R (R (R Z5834 u63 63) u117 117) u127 127),Z2221,Z2221⟩,⟨(R Z3069 u127 127),Z6860,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z602,Z4869,Z602,Z602⟩,⟨(R u62 Z1509 62),Z5436,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),Z6092,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3470,Z7018,Z3470,Z3470⟩⟩,⟨⟨Z800,(R (R (R Z4978 u63 63) u93 93) u127 127),Z800,Z800⟩,⟨(R u103 Z1808 103),(R Z5544 u93 93),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2613,Z6400,Z2613,Z2613⟩,⟨Z3689,Z7264,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7441,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),Z5034,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1837 36),Z5599,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2659,Z6492,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4249 u63 63) u127 127),Z7787,(R u7 Z305 7)⟩,⟨Z1079,(R Z5273 u117 117),Z1079,Z1079⟩,⟨(R u57 Z2086 57),Z5759,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2917,Z6743,Z2917,Z2917⟩⟩,⟨⟨Z518,Z4794,Z518,Z518⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5372 u63 63) u127 127),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2248,Z5890,Z2248,Z2248⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),Z6889,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨Z657,Z4901,Z657,Z657⟩,⟨(R u28 Z1607 28),(R (R Z5472 u63 63) u127 127),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u103 Z2432 103),Z6184,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3547,Z7077,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,Z7534,(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z5198,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1902,Z5620,Z1902,Z1902⟩,⟨(R u84 Z2699 84),Z6600,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u1 Z392 1),Z4441,Z7825,(R u1 Z392 1)⟩,⟨(R Z1124 u94 94),Z5296,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2162 u46 46),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2948 57),Z6774,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4813 u93 93),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1390 u92 92),(R (R Z5396 u63 63) u127 127),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,Z5984,Z2271,Z2271⟩,⟨Z3355,Z6913,Z3355,Z3355⟩⟩,⟨⟨(R Z702 u94 94),Z4937,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1672 1),Z5492,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6264,Z2489,Z2489⟩,⟨Z3596,Z7153,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3860,Z7604,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z997 84),Z5219,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1962,(R Z5647 u117 117),Z1962,Z1962⟩,⟨(R u62 Z2774 62),Z6681,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z456,(R (R Z4705 u63 63) u127 127),Z7852,Z456⟩,⟨Z1197,Z5318,Z1197,Z1197⟩,⟨Z2198,Z5814,Z2198,Z2198⟩,⟨(R u57 Z3020 57),Z6824,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z581,Z4850,Z581,Z581⟩,⟨(R u28 (R Z1420 u20 20) 28),(R Z5422 u93 93),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2313,Z6048,Z2313,Z2313⟩,⟨Z3425,Z6963,Z3425,Z3425⟩⟩,⟨⟨Z770,(R Z4962 u117 117),Z770,Z770⟩,⟨(R u114 Z1746 114),(R Z5516 u93 93),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 Z2548 121),Z6329,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3658,Z7195,Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z268,(R Z3995 u93 93),Z7672,Z268⟩,⟨Z1025,Z5238,Z1025,Z1025⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5735,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R Z2851 u39 39) u63 63),Z6724,(R (R Z2851 u39 39) u63 63),(R (R Z2851 u39 39) u63 63)⟩⟩,⟨⟨Z483,Z4768,Z483,Z483⟩,⟨(R u57 Z1248 57),Z5341,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,Z5845,Z2225,Z2225⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6866,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z615,Z4874,Z615,Z615⟩,⟨(R u62 Z1516 62),Z5441,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2386 126),Z6108,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3489,Z7030,Z3489,Z3489⟩⟩,⟨⟨(R Z807 u79 79),Z4984,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u36 Z1821 36),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2625,Z6420,Z2625,Z2625⟩,⟨Z3710,Z7270,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,Z7460,(R u1 Z17 1)⟩,⟨(R (R Z886 u20 20) u50 50),(R Z5047 u117 117),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u36 Z1842 36),(R Z5604 u117 117),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2663,Z6516,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z4275,Z7794,(R u7 Z335 7)⟩,⟨Z1088,Z5277,Z1088,Z1088⟩,⟨(R u121 Z2115 121),(R (R Z5767 u63 63) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z2926 u128 128),Z6748,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z529,(R (R Z4798 u63 63) u127 127),Z529,Z529⟩,⟨(R u28 Z1346 28),Z5379,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2252,Z5918,Z2252,Z2252⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨Z666,Z4922,Z666,Z666⟩,⟨Z1614,Z5478,Z1614,Z1614⟩,⟨Z2459,Z6208,Z2459,Z2459⟩,⟨Z3570,Z7100,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,Z7557,(R u1 Z42 1)⟩,⟨(R u114 Z908 114),Z5203,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1925,(R (R Z5624 u63 63) u127 127),Z1925,Z1925⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6632,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R u65 Z418 65),Z4519,Z7830,(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2173,(R Z5792 u117 117),Z2173,Z2173⟩,⟨(R u121 Z2957 121),Z6786,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,(R Z4823 u93 93),Z557,Z557⟩,⟨(R u28 Z1395 28),(R (R Z5402 u63 63) u127 127),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2278,Z6008,Z2278,Z2278⟩,⟨Z3375,Z6927,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z710 7),Z4942,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5502 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2498,Z6280,Z2498,Z2498⟩,⟨Z3611,Z7158,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7615,Z141⟩,⟨(R u84 Z1003 84),(R Z5224 u93 93),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1972,(R (R Z5651 u63 63) u127 127),Z1972,Z1972⟩,⟨(R u62 Z2787 62),Z6688,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z467,(R (R (R Z4719 u63 63) u117 117) u127 127),Z467,Z467⟩,⟨(R Z1205 u20 20),(R Z5323 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2207,(R Z5819 u117 117),Z2207,Z2207⟩,⟨(R u57 Z3033 57),Z6852,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z590,Z4857,Z590,Z590⟩,⟨Z1461,(R (R Z5427 u93 93) u117 117),Z1461,Z1461⟩,⟨(R Z2320 u46 46),Z6068,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3443,Z6978,Z3443,Z3443⟩⟩,⟨⟨Z777,(R Z4966 u93 93),Z777,Z777⟩,⟨(R u114 Z1758 114),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u114 Z2598 114),Z6352,(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3666,Z7221,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z290,Z4019,Z7702,Z290⟩,⟨Z1044,Z5244,Z1044,Z1044⟩,⟨Z2030,Z5744,Z2030,Z2030⟩,⟨Z2882,Z6729,Z2882,Z2882⟩⟩,⟨⟨Z487,Z4775,Z487,Z487⟩,⟨(R u121 Z1276 121),Z5345,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2235,(R (R Z5851 u63 63) u127 127),Z2235,Z2235⟩,⟨Z3124,Z6874,Z3124,Z3124⟩⟩,⟨⟨Z624,Z4880,Z624,Z624⟩,⟨Z1521,Z5457,Z1521,Z1521⟩,⟨(R u126 Z2393 126),Z6124,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3496,Z7046,Z3496,Z3496⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),(R Z5564 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2632,Z6436,Z2632,Z2632⟩,⟨Z3716,Z7278,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,Z7472,(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1879,Z5608,Z1879,Z1879⟩,⟨Z2671,Z6532,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4311 u63 63) u127 127),Z7800,(R u7 Z339 7)⟩,⟨Z1101,Z5285,Z1101,Z1101⟩,⟨(R u121 Z2123 121),Z5772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2933 57),Z6756,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z543 u67 67),Z4803,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1358,Z5385,Z1358,Z1358⟩,⟨(R u36 Z2256 36),Z5956,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3326,Z6898,Z3326,Z3326⟩⟩,⟨⟨Z679,Z4927,Z679,Z679⟩,⟨(R (R Z1653 u92 92) u94 94),Z5483,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6224,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3583,Z7114,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,Z7563,(R u65 Z64 65)⟩,⟨(R Z938 u20 20),(R (R Z5207 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1945 u46 46),Z5630,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2731,Z6652,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4587 u63 63) u127 127),Z7836,(R u65 Z427 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2183 u122 122),(R Z5798 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2961 121),Z6798,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4828,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1401 28),(R Z5412 u117 117),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2287,Z6024,Z2287,Z2287⟩,⟨Z3385,Z6939,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z719 7),Z4950,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5506,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u128 128),Z6296,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3644,Z7165,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3875,Z7630,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1012 84),(R Z5228 u93 93),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1976,(R (R Z5716 u63 63) u127 127),Z1976,Z1976⟩,⟨(R u126 Z2813 126),Z6708,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,(R Z4737 u93 93),Z473,Z473⟩,⟨(R u84 Z1219 84),(R Z5327 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2213,Z5830,Z2213,Z2213⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4864 u117 117),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1471,Z5432,Z1471,Z1471⟩,⟨Z2342,Z6081,Z2342,Z2342⟩,⟨Z3454,Z7004,Z3454,Z3454⟩⟩,⟨⟨Z783,(R Z4974 u93 93),Z783,Z783⟩,⟨(R Z1791 u39 39),(R Z5535 u93 93),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R u114 Z2608 114) u122 122),Z6376,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,⟨Z3672,Z7231,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4055,Z7771,(R (R Z294 u69 69) u72 72)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5260,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u36 Z2047 36),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2897,Z6734,Z2897,Z2897⟩⟩,⟨⟨Z491,(R (R Z4783 u63 63) u127 127),Z491,Z491⟩,⟨(R u28 Z1290 28),Z5350,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2239,(R (R (R Z5865 u63 63) u117 117) u127 127),Z2239,Z2239⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6879,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4887,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1577 u63 63),Z5462,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2402,Z6148,Z2402,Z2402⟩,⟨Z3503,Z7051,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z840 65),Z5010,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1829 36),(R Z5578 u93 93),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2642,Z6452,Z2642,Z2642⟩,⟨Z3735,Z7289,Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37997 ok37997)
