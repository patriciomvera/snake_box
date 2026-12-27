import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s33769 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 918834384642424856) (lf 11208532131) (lf 11208532131)) (node (lf 4765294659) (lf 8633995059783214399540) (lf 4765294659) (lf 4765294659)) (node (lf 105784551419033653416149022) (lf 7969660049559096819724) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 42334217805837) (lf 3342681) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 7895981168451274506268) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564335753) (lf 8634058111277509328950) (lf 14564335753) (lf 14564335753)) (lf 1099008066820260036)) (node (node (lf 14161240211) (lf 126452897726475) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 6715425583125804515368) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 9150593979034708475980) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 15772475567)) (node (node (lf 120407194820755) (lf 1080981567373705302) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465886920854) (lf 9150404810258172526636) (lf 104465886920854) (lf 104465886920854)) (node (lf 122609976631447) (lf 9150621013826612281444) (lf 122609976631447) (lf 122609976631447)) (lf 2105581))) (node (node (node (lf 1335431) (lf 3424565) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 1116994970222805016) (lf 95119098552483) (lf 95119098552483)) (node (lf 55531042086981) (lf 8265123228703135580212) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967038159) (lf 5903651739295679725588) (lf 14967038159) (lf 14967038159))) (node (node (lf 647185) (lf 3539297) (lf 647185) (lf 647185)) (node (lf 792726454291169416) (lf 7527091322972686172188) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 120410282221763) (lf 9150666024534118629430) (lf 120410282221763) (lf 120410282221763)) (lf 15503777959)) (node (node (lf 117110136283269) (lf 1026906486007955484) (lf 117110136283269) (lf 117110136283269)) (node (lf 7583703087) (lf 7896125290236420390952) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353681) (lf 8412697198885266473044) (lf 132506252353681) (lf 132506252353681)) (lf 974965)) (node (node (lf 86322065875085) (lf 1080990361923141643) (lf 86322065875085) (lf 86322065875085)) (node (lf 991273) (lf 7896161321232462676012) (lf 991273) (lf 991273)) (node (lf 53332287332377) (lf 1103469879568367636) (lf 53332287332377) (lf 53332287332377)) (lf 17248952545))) (node (node (node (lf 11074084997) (lf 3547567) (lf 11074084997) (lf 11074084997)) (node (lf 6641602578041397330052) (lf 1008923970718318616) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13758931077) (lf 9150666023434607001652) (lf 13758931077) (lf 13758931077)) (node (lf 123709622460577) (lf 7969714100451206758426) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695903) (lf 3441003) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 8412670146501176623132) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724082885) (lf 8265105217603160948794) (lf 114912724082885) (lf 114912724082885)) (lf 58830516477995)) (node (node (lf 118209782210711) (lf 819754097288069172) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026295952) (lf 9150566937645734903848) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 8855419057754612645974) (lf 14698569875) (lf 14698569875)) (lf 1859795)) (node (node (lf 6375596059) (lf 819747494782369816) (lf 6375596059) (lf 6375596059)) (node (lf 104466155389082) (lf 9150566939844758159404) (lf 104466155389082) (lf 104466155389082)) (node (lf 50033349713947) (lf 909811795379175450) (lf 50033349713947) (lf 50033349713947)) (lf 3178765))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 127004935774371) (lf 1053967664244621336) (lf 127004935774371) (lf 127004935774371)) (node (lf 13893165251) (lf 9150503894947532996662) (lf 13893165251) (lf 13893165251)) (node (lf 15772475619) (lf 972874283515314224) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (node (lf 11068316686594672508940) (lf 8855464061865049227292) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989319) (lf 9150611983537613340730) (lf 6375989319) (lf 6375989319)) (lf 16175177957)) (node (node (lf 48930482233353) (lf 1035927976698888203) (lf 48930482233353) (lf 48930482233353)) (node (lf 16376045716) (lf 8264952087519248678956) (lf 16376045716) (lf 16376045716)) (node (lf 1761367) (lf 8634103167064992415834) (lf 1761367) (lf 1761367)) (lf 7986667575)) (node (node (lf 53328528777241) (lf 1026915279751708696) (lf 53328528777241) (lf 53328528777241)) (node (lf 4228341791) (lf 8486322028001467220020) (lf 4228341791) (lf 4228341791)) (node (lf 990912328639266970) (lf 6494001586253917896712) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244315)))) (node (node (node (node (lf 155659) (lf 3162411) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1008906378532012056) (lf 15235080355) (lf 15235080355)) (node (lf 13624713411) (lf 8265096207105371308084) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195735) (lf 7453160222693544607756) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552868493) (lf 3473755) (lf 112711552868493) (lf 112711552868493)) (node (lf 2751766537) (lf 6715425576528734748700) (lf 2751766537) (lf 2751766537)) (node (lf 118760544960648) (lf 8486511180285328752694) (lf 118760544960648) (lf 118760544960648)) (lf 1099008066820014244)) (node (node (lf 29139004497941) (lf 98965106622488) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 8633886966795087544360) (lf 11879702699) (lf 11879702699)) (node (lf 132505178595533) (lf 8634112166567665778764) (lf 132505178595533) (lf 132505178595533)) (lf 1892527)) (node (node (lf 981871590655615122) (lf 1080983764853276679) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 8120623157) (lf 8412553061706957799468) (lf 8120623157) (lf 8120623157)) (node (lf 999917878962176150) (lf 9150639029324633423974) (lf 999917878962176150) (lf 999917878962176150)) (lf 1941725))) (node (node (node (lf 1597603) (lf 3440955) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 1035940071326973976) (lf 125905692565667) (lf 125905692565667)) (node (lf 11953868503918561476612) (lf 9150566944242804670516) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 7674566191972782178324) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (node (lf 1400875) (lf 8855256896282189807644) (lf 1400875) (lf 1400875)) (node (lf 981897982156300482) (lf 8633995063081749282874) (lf 981897982156300482) (lf 981897982156300482)) (lf 57731273498665)) (node (node (lf 954862087049461892) (lf 1053928081825431563) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 91882494582086001678942224) (lf 9150503887250951602216) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6107603027) (lf 8412724220483030745172) (lf 6107603027) (lf 6107603027)) (lf 974947)) (node (node (lf 720662262378037388) (lf 1117024658043895920) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34638710399003) (lf 8486457131592242069548) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709622509781) (lf 1103486372243030036) (lf 123709622509781) (lf 123709622509781)) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3162439) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 1080981565829988376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377247941) (lf 8264979114614571089974) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 7969786161343779700768) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064430763) (lf 8412679153700431380508) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854109071898132676) (lf 8265123232001670463546) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13355992207350703931434)) (node (node (lf 963870386419851398) (lf 1026919680147488820) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 3557187619) (lf 8855464068462118993960) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 9150593984532266614870) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 958565)) (node (node (lf 10805829787) (lf 1008898681950502936) (lf 10805829787) (lf 10805829787)) (node (lf 4094124085) (lf 9150611975841031946284) (lf 4094124085) (lf 4094124085)) (node (lf 12765696388194831515674) (lf 972865488697360416) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260687))) (node (node (node (lf 9739988966106397196292) (lf 3211601) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6715398561535624495238) (lf 1117019159478976536) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15503843527) (lf 8412670160794827784246) (lf 15503843527) (lf 15503843527)) (lf 15772442787)) (node (node (lf 14027071633) (lf 3473785) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 9150620974244193681436) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712335) (lf 8855491099955487916090) (lf 1712335) (lf 1712335)) (lf 15906676909)) (node (node (lf 1269787) (lf 981896878013235276) (lf 1269787) (lf 1269787)) (node (lf 4228309031) (lf 8855247897879028072492) (lf 4228309031) (lf 4228309031)) (node (lf 48934106488855) (lf 8855491117547673960538) (lf 48934106488855) (lf 48934106488855)) (lf 13872496543863466164312)) (node (node (lf 123705863954589) (lf 837768490630152216) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 7822257255745224917044) (lf 12819325103) (lf 12819325103)) (node (lf 14832853197) (lf 5534689831825006821388) (lf 14832853197) (lf 14832853197)) (lf 3375389)))) (node (node (node (node (lf 548883) (lf 3375405) (lf 548883) (lf 548883)) (node (lf 55528357404707) (lf 1080963973643681816) (lf 55528357404707) (lf 55528357404707)) (node (lf 14161600707) (lf 8855392017465150701620) (lf 14161600707) (lf 14161600707)) (node (lf 15101321431) (lf 7969714092754625363980) (lf 15101321431) (lf 15101321431))) (node (node (lf 112711552966797) (lf 3318163) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046832169) (lf 7896017197248293535772) (lf 7046832169) (lf 7046832169)) (node (lf 58829174317131) (lf 8486529194683838267446) (lf 58829174317131) (lf 58829174317131)) (lf 57731273252903)) (node (node (lf 46732801187861) (lf 126450682494987) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 9150404808059149271080) (lf 11745452199) (lf 11745452199)) (node (lf 16174948557) (lf 9150666036628746534988) (lf 16174948557) (lf 16174948557)) (lf 202317723664464)) (node (node (lf 1286173) (lf 1035951066443415563) (lf 1286173) (lf 1286173)) (node (lf 3691323417) (lf 9150422824656682041388) (lf 3691323417) (lf 3691323417)) (node (lf 1777753) (lf 1103463281693196296) (lf 1777753) (lf 1777753)) (lf 17248805055))) (node (node (node (lf 2483101701) (lf 3162431) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 963886874261880856) (lf 125905692598437) (lf 125905692598437)) (node (lf 13758931139) (lf 8486529193584326639668) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315920) (lf 7674584206371291693076) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1187975) (lf 3424615) (lf 1187975) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 8412553052910864777244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1679437) (lf 8043735281518988918842) (lf 1679437) (lf 1679437)) (lf 66528037642341)) (node (node (lf 47832447000599) (lf 1035920280117379083) (lf 47832447000599) (lf 47832447000599)) (node (lf 97318390276241) (lf 8634031081983163662376) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430150867) (lf 9150593983432754987092) (lf 14430150867) (lf 14430150867)) (lf 1007699)) (node (node (lf 990879889489035404) (lf 837755296490422296) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34638576050203) (lf 8043744281021662281772) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885015) (lf 936830094608564244) (lf 16711885015) (lf 16711885015)) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 3293511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540153895) (lf 1080983764853276696) (lf 56628540153895) (lf 56628540153895)) (node (lf 8412670172895966150788) (lf 7822338321638029361206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040483) (lf 7969759141945038684196) (lf 6913040483) (lf 6913040483))) (node (node (lf 5435957257) (lf 3482023) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 8855419025868775440412) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 9150566947541339553850) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15772442795)) (node (node (lf 2214797335) (lf 1053941275965161483) (lf 2214797335) (lf 2214797335)) (node (lf 92484965266054652776169490) (lf 8855491090059883266088) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311307530389) (lf 8634112172065223917654) (lf 119311307530389) (lf 119311307530389)) (lf 2007269)) (node (node (lf 10671579287) (lf 1080956277062172696) (lf 10671579287) (lf 10671579287)) (node (lf 499757) (lf 9150638997438796218412) (lf 499757) (lf 499757)) (node (lf 121510733373595) (lf 5460866824533992112136) (lf 121510733373595) (lf 121510733373595)) (lf 3162391))) (node (node (node (lf 11342520453) (lf 3391829) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 6641584557038233780252) (lf 1384489) (lf 1384489)) (node (lf 14027382981) (lf 9150539923744552026166) (lf 14027382981) (lf 14027382981)) (lf 13134604255219359170628)) (node (node (lf 1543675923) (lf 3375485) (lf 1543675923) (lf 1543675923)) (node (lf 792728653582860428) (lf 6862963506918730334248) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972615) (lf 8265096220299510841420) (lf 14966972615) (lf 14966972615)) (lf 1974507)) (node (node (lf 85231410240267290920763402) (lf 1008922873824018516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307680295) (lf 7822239236948668891180) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511432038939215151126) (lf 8634103170363527299168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16712106200)) (node (node (lf 1008894837821505680) (lf 981883680853491736) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 860289795624386718) (lf 8633913994989921583156) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101304989) (lf 6124985642184786214924) (lf 15101304989) (lf 15101304989)) (lf 3490077)))) (node (node (node (node (lf 1204357) (lf 3178801) (lf 1204357) (lf 1204357)) (node (lf 88253503491431971867082756) (lf 981886979388424216) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8338874188302428700867) (lf 8486466143189543338036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 14967070935) (lf 7969759128750899150860) (lf 14967070935) (lf 14967070935))) (node (node (lf 918828892453732493) (lf 3440993) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 92919941079177) (lf 8486313007608072929308) (lf 92919941079177) (lf 92919941079177)) (node (lf 99740291179273090748661770) (lf 8855473083357955145782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13208400238713586335782)) (node (node (lf 117110136283283) (lf 810733703893778460) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433767) (lf 8412553059507934543912) (lf 1433767) (lf 1433767)) (node (lf 132505178579089) (lf 8634040113371674230868) (lf 132505178579089) (lf 132505178579089)) (lf 16175177937)) (node (node (lf 10478020865789331144716) (lf 1035953265466703883) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 991285) (lf 8265060173910305767468) (lf 991285) (lf 991285)) (node (lf 66526963769431) (lf 720652914045222924) (lf 66526963769431) (lf 66526963769431)) (lf 2105585))) (node (node (node (lf 4630683653) (lf 3350935) (lf 4630683653) (lf 4630683653)) (node (lf 99517413499013) (lf 1035944469373550616) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311491) (lf 8855473082258443518004) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025179297) (lf 7969714098252183502870) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1302663) (lf 3309929) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 8486421093999130017820) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 8634031091878768312378) (lf 44535388872717) (lf 44535388872717)) (lf 13282160193960349040680)) (node (node (lf 84023517546408279848181766) (lf 963864887317676076) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 797232803100295312) (lf 8855401018067335692328) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 9150621005030519259220) (lf 14698602707) (lf 14698602707)) (lf 679987)) (node (node (lf 4228128799) (lf 1035913683047514136) (lf 4228128799) (lf 4228128799)) (node (lf 94905178115550791936065562) (lf 9150548925446248644652) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711950553) (lf 720658412006014998) (lf 16711950553) (lf 16711950553)) (lf 3227913))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 88859811120682653817520134) (lf 1053965465221333016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736546106338197510) (lf 8412634131997808754742) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15504023779) (lf 792724800862027814) (lf 15504023779) (lf 15504023779))) (node (node (lf 9731940489) (lf 3424627) (lf 9731940489) (lf 9731940489)) (node (lf 24741897609229) (lf 8634085118581622439964) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465223) (lf 9150593969139103825978) (lf 5436465223) (lf 5436465223)) (lf 16175177963)) (node (node (lf 5972893719) (lf 1116991671687872523) (lf 5972893719) (lf 5972893719)) (node (lf 4094074901) (lf 7527082324569524437036) (lf 4094074901) (lf 4094074901)) (node (lf 9003002018649834406036) (lf 9150639020528540401750) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8121147479)) (node (node (lf 14966579351) (lf 918828887084204056) (lf 14966579351) (lf 14966579351)) (node (lf 4094009373) (lf 7896026217641687826484) (lf 4094009373) (lf 4094009373)) (node (lf 120410684874907) (lf 7969669054559328321544) (lf 120410684874907) (lf 120410684874907)) (lf 3326231))) (node (node (node (lf 221195) (lf 3539285) (lf 221195) (lf 221195)) (node (lf 26940786663433) (lf 6715389547731715719196) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027382921) (lf 8855401025763917086774) (lf 14027382921) (lf 14027382921)) (lf 130307497681093)) (node (node (lf 10403094675) (lf 3473789) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 8043555127638289121320) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192783) (lf 8855401037858544992332) (lf 62128917192783) (lf 62128917192783)) (lf 16175128783)) (node (node (lf 120407194837147) (lf 1053958868151468043) (lf 120407194837147) (lf 120407194837147)) (node (lf 104465886920854) (lf 8412535047308448284716) (lf 104465886920854) (lf 104465886920854)) (node (lf 122610110881991) (lf 9150639026026098540640) (lf 122610110881991) (lf 122610110881991)) (lf 1007675)) (node (node (lf 2617548835) (lf 1053941275965161496) (lf 2617548835) (lf 2617548835)) (node (lf 499761) (lf 7896125296833490157620) (lf 499761) (lf 499761)) (node (lf 1826911) (lf 7231790286609372577804) (lf 1826911) (lf 1826911)) (lf 3195173))))) (node (node (node (node (node (lf 155653) (lf 3260711) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 954863182198259736) (lf 11476967587) (lf 11476967587)) (node (lf 5033730115) (lf 8855355988668131672116) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393756454942) (lf 8191020978444014092300) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81000834017446539126980612) (lf 3359067) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288670245) (lf 8412490002516081475612) (lf 3288670245) (lf 3288670245)) (node (lf 118761216065732) (lf 8855419040162426601526) (lf 118761216065732) (lf 118761216065732)) (lf 1099008066820260004)) (node (node (lf 945840594210685075) (lf 92368036757528) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3154468903) (lf 7822230227550390878248) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 8486529206778466173004) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1925327)) (node (node (lf 120409073901723) (lf 1117010364392734806) (lf 120409073901723) (lf 120409073901723)) (node (lf 450613) (lf 7527109346167288709164) (lf 450613) (lf 450613)) (node (lf 118211661586583) (lf 9150639028225121796196) (lf 118211661586583) (lf 118211661586583)) (lf 2105565))) (node (node (node (lf 1597575) (lf 3506485) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 954875276826345496) (lf 99517145063587) (lf 99517145063587)) (node (lf 46734412128261) (lf 8486484157588052852788) (lf 46734412128261) (lf 46734412128261)) (node (lf 14967038111) (lf 6125039689778361270292) (lf 14967038111) (lf 14967038111))) (node (node (lf 253963) (lf 3375461) (lf 253963) (lf 253963)) (node (lf 92919873962120) (lf 7822239228152575868956) (lf 92919873962120) (lf 92919873962120)) (node (lf 129206375243971) (lf 7822338323837052616762) (lf 129206375243971) (lf 129206375243971)) (lf 127008761233574)) (node (node (lf 810733704834072708) (lf 1026906483658555403) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3288703017) (lf 8043699242826365239336) (lf 3288703017) (lf 3288703017)) (node (lf 8855446076609906966672) (lf 8634058127770183745620) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958563)) (node (node (lf 121506572230805) (lf 1117019159478976523) (lf 121506572230805) (lf 121506572230805)) (node (lf 991257) (lf 8043735273822407524396) (lf 991257) (lf 991257)) (node (lf 66526426865689) (lf 720657312494387220) (lf 66526426865689) (lf 66526426865689)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3178821) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855906) (lf 1026938369496236056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15369674949) (lf 7527109351664846848054) (lf 15369674949) (lf 15369674949)) (node (lf 9445746397716005191888) (lf 7969732118148251156512) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1695919) (lf 3457387) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 8486457122796149047324) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912724082829) (lf 8634040099078023069754) (lf 114912724082829) (lf 114912724082829)) (lf 1630370142498865226)) (node (node (lf 819742003734659206) (lf 954862086109429812) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1080961228892078224) (lf 8412724196293774934056) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8043744303020015894674) (lf 9150566962934502342742) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16376414418)) (node (node (lf 4228112407) (lf 837761893560287256) (lf 4228112407) (lf 4228112407)) (node (lf 12550750362) (lf 8634085127377715462188) (lf 12550750362) (lf 12550750362)) (node (lf 12765696389844703002698) (lf 747685507328426016) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3162383))) (node (node (node (lf 1630343) (lf 3490125) (lf 1630343) (lf 1630343)) (node (lf 100617059377319) (lf 1080989262411497496) (lf 100617059377319) (lf 100617059377319)) (node (lf 14430036163) (lf 7896161326730020814902) (lf 14430036163) (lf 14430036163)) (lf 15504007363)) (node (node (lf 11879456905) (lf 3408249) (lf 11879456905) (lf 11879456905)) (node (lf 11068316684945203691532) (lf 9150611967044938924060) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027448523) (lf 8634112156672061128762) (lf 14027448523) (lf 14027448523)) (lf 16175177933)) (node (node (lf 5972959257) (lf 1053942377423388726) (lf 5972959257) (lf 5972959257)) (node (lf 134152566636692) (lf 8412526040109193527340) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232775721043) (lf 9150612001129799385178) (lf 52232775721043) (lf 52232775721043)) (lf 2039929)) (node (node (lf 6509830173) (lf 1080958476085461016) (lf 6509830173) (lf 6509830173)) (node (lf 11732412989545260630046) (lf 8633895980591412068404) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999919527894007962) (lf 747672311913824264) (lf 999919527894007962) (lf 999919527894007962)) (lf 3277083)))) (node (node (node (node (lf 286731) (lf 3195179) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1026920777309929496) (lf 15235113123) (lf 15235113123)) (node (lf 14161584323) (lf 8412670159695316156468) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195727) (lf 7305604284502109274124) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95118293049477) (lf 3490139) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046766629) (lf 6862999529118679597084) (lf 7046766629) (lf 7046766629)) (node (lf 118761216065672) (lf 8634085132875273601078) (lf 118761216065672) (lf 118761216065672)) (lf 1892455)) (node (node (lf 46731190542357) (lf 100064618266648) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 8855247895680004816936) (lf 11879702695) (lf 11879702695)) (node (lf 15101206735) (lf 8855473095452583051340) (lf 15101206735) (lf 15101206735)) (lf 1080992568866095278)) (node (node (lf 981886983952629915) (lf 1080983766396960858) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 450601) (lf 8486340038001930223660) (lf 450601) (lf 450601)) (node (lf 972895731106496662) (lf 9150666050922397696102) (lf 972895731106496662) (lf 972895731106496662)) (lf 140753864851676))) (node (node (node (lf 873787397950718084) (lf 3473723) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 1053954470104891416) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512599404548) (lf 8412724202890844700724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690018337) (lf 8191075026037589147668) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 647199) (lf 3506533) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 9150404801462079504412) (lf 58827831877675) (lf 58827831877675)) (node (lf 1053955576194228418) (lf 8855355991966666555450) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 66528037642343)) (node (node (lf 7822230220957683957892) (lf 1080949681536499740) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 7896161319033439420456) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 8486511196778003169364) (lf 6107619411) (lf 6107619411)) (lf 974931)) (node (node (lf 990879889489084564) (lf 756690501989793816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064422427) (lf 8634031084182186917932) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384981) (lf 1103489670777962516) (lf 14564384981) (lf 14564384981)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3211591) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113757855876) (lf 1117010363385823256) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 117111747289221) (lf 8412553067204515938358) (lf 117111747289221) (lf 117111747289221)) (node (lf 9445746397715736690848) (lf 7969903254934091546656) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 5435957261) (lf 3408241) (lf 5435957261) (lf 5435957261)) (node (lf 1053944578930204834) (lf 8855401011470265925660) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8117504253868195217548) (lf 8412697184591615311930) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906726091)) (node (node (lf 7896026205551422750854) (lf 1026919677798285323) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3557187603) (lf 9150611973642008690728) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 8486529212276024311894) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 958549)) (node (node (lf 10805829783) (lf 1026913080728420376) (lf 10805829783) (lf 10805829783)) (node (lf 4094124077) (lf 8855473077860397006892) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825607806998102042) (lf 87969185464352) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293455))) (node (node (node (lf 9740061023700435124228) (lf 3244369) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8486285992611741450374) (lf 1080992560946429976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15503909063) (lf 8486457137089800208438) (lf 15503909063) (lf 15503909063)) (lf 8634112179769926238370)) (node (node (lf 14027202705) (lf 3506553) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 8855491083462813499420) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893198023) (lf 9150639005135377612858) (lf 13893198023) (lf 13893198023)) (lf 15906480301)) (node (node (lf 32437673631771) (lf 1035940071326973963) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309015) (lf 9150395803058917769260) (lf 4228309015) (lf 4228309015)) (node (lf 52232641470535) (lf 9150639022727563657306) (lf 52232641470535) (lf 52232641470535)) (lf 140754200461528)) (node (node (lf 123705863938193) (lf 918833285130780696) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325087) (lf 8264979113515059462196) (lf 12819325087) (lf 12819325087)) (node (lf 14832853149) (lf 5682263784414951669772) (lf 14832853149) (lf 14832853149)) (lf 3391773)))) (node (node (node (node (lf 548899) (lf 3391789) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 1116992771199516696) (lf 55528894275619) (lf 55528894275619)) (node (lf 15235342531) (lf 9150539922645040398388) (lf 15235342531) (lf 15235342531)) (node (lf 15101321423) (lf 7969732107153134878732) (lf 15101321423) (lf 15101321423))) (node (node (lf 774704907479523460) (lf 3342687) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128457) (lf 8043591149838238384156) (lf 57727649128457) (lf 57727649128457)) (node (lf 58829040083011) (lf 8634103147273783115830) (lf 58829040083011) (lf 58829040083011)) (lf 56631493189671)) (node (node (lf 83417800140907063963435012) (lf 131950455947288) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 7527109343968265453608) (lf 12819226795) (lf 12819226795)) (node (lf 14027432081) (lf 8265105231896812109908) (lf 14027432081) (lf 14027432081)) (lf 202317723664432)) (node (node (lf 33537319477269) (lf 1053965467167572064) (lf 33537319477269) (lf 33537319477269)) (node (lf 8120623129) (lf 7822338316140471222316) (lf 8120623129) (lf 8120623129)) (node (lf 53332287348821) (lf 666609718516678668) (lf 53332287348821) (lf 53332287348821)) (lf 1827007))) (node (node (node (lf 4630585349) (lf 3244351) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 981901273039798296) (lf 99517145063557) (lf 99517145063557)) (node (lf 14295802051) (lf 8634103146174271488052) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315872) (lf 8191093040436098662420) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 8633913981795782049820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8265096210403906191418) (lf 44535388921925) (lf 44535388921925)) (lf 62129454227497)) (node (node (lf 84022336846697872777953286) (lf 810742494416699399) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833321) (lf 8855392010868080934952) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698586323) (lf 8486529211176512684116) (lf 14698586323) (lf 14698586323)) (lf 1007667)) (node (node (lf 1302559) (lf 954848888546885656) (lf 1302559) (lf 1302559)) (node (lf 32439015923739) (lf 8265105209906579554348) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101272277) (lf 1103503964429336596) (lf 15101272277) (lf 15101272277)) (lf 3514795))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 1117012562409111576) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 7896125297933001785398) (lf 1630279) (lf 1630279)) (node (lf 7181475939) (lf 765702103586127908) (lf 7181475939) (lf 7181475939))) (node (node (lf 3288604689) (lf 3506545) (lf 3288604689) (lf 3288604689)) (node (lf 33538393350187) (lf 9150566931048665137180) (lf 33538393350187) (lf 33538393350187)) (node (lf 8707854109071898083468) (lf 8412724206189379584058) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15772246187)) (node (node (lf 48930482233367) (lf 1080962875676033076) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 9150666016837537234984) (lf 1482805) (lf 1482805)) (node (lf 117112149942421) (lf 8855473100950141190230) (lf 117112149942421) (lf 117112149942421)) (lf 2007253)) (node (node (lf 12819095707) (lf 1116985074618007576) (lf 12819095707) (lf 12819095707)) (node (lf 499741) (lf 9150666019036560490540) (lf 499741) (lf 499741)) (node (lf 122610245066955) (lf 5534689829625983565832) (lf 122610245066955) (lf 122610245066955)) (lf 3227927))) (node (node (node (lf 11342585993) (lf 3424597) (lf 11342585993) (lf 11342585993)) (node (lf 2751782949) (lf 8264898035527627112476) (lf 2751782949) (lf 2751782949)) (node (lf 14564253893) (lf 8265105215404137693238) (lf 14564253893) (lf 14564253893)) (lf 13134604255219359170596)) (node (node (lf 3422724115) (lf 3391869) (lf 3422724115) (lf 3422724115)) (node (lf 1062946280693907620) (lf 7527046293573482151976) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1695943) (lf 8634031101774372962380) (lf 1695943) (lf 1695943)) (lf 16175161551)) (node (node (lf 85232590957989897410068490) (lf 1026937272333533268) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638307581975) (lf 7896026213243641315372) (lf 34638307581975) (lf 34638307581975)) (node (lf 103367511405016791359471638) (lf 9150612004428334268512) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 140754200461528)) (node (node (lf 123156108132496) (lf 1008905279020367896) (lf 123156108132496) (lf 123156108132496)) (node (lf 516145) (lf 8855274923874838855732) (lf 516145) (lf 516145)) (node (lf 14832804045) (lf 6272559594774731063308) (lf 14832804045) (lf 14832804045)) (lf 3522845)))) (node (node (node (node (lf 1335429) (lf 3309873) (lf 1335429) (lf 1335429)) (node (lf 88255274414894044227608610) (lf 1008908577555300376) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 8634040095779488186420) (lf 1613893) (lf 1613893)) (node (lf 122610245099679) (lf 765688909446594572) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 918828892453707908) (lf 3473761) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 8633886960198017777692) (lf 97318121824393) (lf 97318121824393)) (node (lf 99740291233317385855918090) (lf 9150620988537844842550) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15504007367)) (node (node (lf 99516339626117) (lf 954848891969896476) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564847) (lf 8855274917277769089064) (lf 1564847) (lf 1564847)) (node (lf 16175079633) (lf 8855401042256591503444) (lf 16175079633) (lf 16175079633)) (lf 17248952497)) (node (node (lf 10478020867438799912972) (lf 1117018060974129252) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 3557105689) (lf 8486421102795223040044) (lf 3557105689) (lf 3557105689)) (node (lf 53332287348761) (lf 720652914447876108) (lf 53332287348761) (lf 53332287348761)) (lf 2105569))) (node (node (node (lf 4630814725) (lf 3408193) (lf 4630814725) (lf 4630814725)) (node (lf 125906229502117) (lf 1053958868151468056) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182403) (lf 9150620987438333214772) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 720658410730946582) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433735) (lf 3342697) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 8855355975473992138780) (lf 129204227498147) (lf 129204227498147)) (node (lf 1495239061920104516) (lf 8855392020763685584954) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 13282196222757368004648)) (node (node (lf 84023517546408279781031942) (lf 1035922479140667403) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1080961229026328744) (lf 8265123222106065813544) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 8855491114249139077204) (lf 14430134467) (lf 14430134467)) (lf 111830139851395718072385586)) (node (node (lf 6375612447) (lf 1053928081825431576) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 8265123224305089069100) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454570708) (lf 909809595953266710) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260681))) (node (node (node (lf 581639) (lf 3375437) (lf 581639) (lf 581639)) (node (lf 88859811120685952419553286) (lf 1080987063388209176) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12027736550504384708614) (lf 8486421108292781178934) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772459235) (lf 972868785957175334) (lf 15772459235) (lf 15772459235))) (node (node (lf 10805715085) (lf 3473779) (lf 10805715085) (lf 10805715085)) (node (lf 33538393350181) (lf 9150593952646429409308) (lf 33538393350181) (lf 33538393350181)) (node (lf 6376005711) (lf 8486529196882861523002) (lf 6376005711) (lf 6376005711)) (lf 15906726117)) (node (node (lf 2214797333) (lf 954863185621057590) (lf 2214797333) (lf 2214797333)) (node (lf 3557072917) (lf 7822230229749414133804) (lf 3557072917) (lf 3557072917)) (node (lf 9002984002601856041108) (lf 9150666042126304673878) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8121147447)) (node (node (lf 14966841503) (lf 954857684640038936) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 8043600170231632674868) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 675614717875765256) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424537))) (node (node (node (lf 352267) (lf 3359063) (lf 352267) (lf 352267)) (node (lf 57727649128487) (lf 6862963500321660567580) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253833) (lf 9150548930943806783542) (lf 14564253833) (lf 14564253833)) (lf 130307497681061)) (node (node (lf 14161191059) (lf 3506557) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 8264916056523206393896) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 9150548943038434689100) (lf 62128917192781) (lf 62128917192781)) (lf 1974479)) (node (node (lf 102814874558611) (lf 1080980467862077524) (lf 102814874558611) (lf 102814874558611)) (node (lf 12752183462) (lf 8486322023603420708908) (lf 12752183462) (lf 12752183462)) (node (lf 122610110881943) (lf 9150666047623862812768) (lf 122610110881943) (lf 122610110881943)) (lf 1007677)) (node (node (lf 2885984291) (lf 1080962874132037656) (lf 2885984291) (lf 2885984291)) (node (lf 401441) (lf 8265060178308352278580) (lf 401441) (lf 401441)) (node (lf 53332690034775) (lf 7305577262904345001996) (lf 53332690034775) (lf 53332690034775)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3309863) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 963870381587218456) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 9150503893848021368884) (lf 5033746499) (lf 5033746499)) (node (lf 12913153249393488019486) (lf 666609717644263436) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 95118293082253) (lf 3391835) (lf 95118293082253) (lf 95118293082253)) (node (lf 26940786647049) (lf 8633850931400998748188) (lf 26940786647049) (lf 26940786647049)) (node (lf 972891882010476680) (lf 9150566945342316298294) (lf 972891882010476680) (lf 972891882010476680)) (lf 1099004218327990436)) (node (node (lf 1220629) (lf 92361661284363) (lf 1220629) (lf 1220629)) (node (lf 4228243499) (lf 8412526037910170271784) (lf 4228243499) (lf 4228243499)) (node (lf 14027448525) (lf 8855464088253328293964) (lf 14027448525) (lf 14027448525)) (lf 1925295)) (node (node (lf 120409073868947) (lf 1035947767908483083) (lf 120409073868947) (lf 120409073868947)) (node (lf 3691421737) (lf 7822257251347178405932) (lf 3691421737) (lf 3691421737)) (node (lf 122609976533143) (lf 9150666049822886068324) (lf 122609976533143) (lf 122609976533143)) (lf 2007277))) (node (node (node (lf 1335443) (lf 3522869) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 981896874993221656) (lf 125905424130211) (lf 125905424130211)) (node (lf 55530505150469) (lf 8634058110177997701172) (lf 55530505150469) (lf 55530505150469)) (node (lf 8265145767599913156766) (lf 7010483405318030360596) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 385035) (lf 3391845) (lf 385035) (lf 385035)) (node (lf 96768366002312) (lf 8412535038512355262492) (lf 96768366002312) (lf 96768366002312)) (node (lf 129207314784459) (lf 8043699252721969889338) (lf 129207314784459) (lf 129207314784459)) (lf 62129454243941)) (node (node (lf 954848892909928580) (lf 1035913683047514123) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7583703085) (lf 8265060171711282511912) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 8855419056655101018196) (lf 1728595) (lf 1728595)) (lf 958547)) (node (node (lf 88521223348365) (lf 1080992562489983082) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120508441) (lf 8265096202707324796972) (lf 8120508441) (lf 8120508441)) (node (lf 66526963769369) (lf 1103473178103300116) (lf 66526963769369) (lf 66526963769369)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 3195205) (lf 10000375941) (lf 10000375941)) (node (lf 8412490009117514285188) (lf 1035945568885194776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14295801989) (lf 7822257256844736544822) (lf 14295801989) (lf 14295801989)) (node (lf 8302034753247350751392) (lf 7969759139746015428640) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 927837191354318982) (lf 3506539) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 8634031075386093895708) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 112713566560397) (lf 8855401027962940342330) (lf 112713566560397) (lf 112713566560397)) (lf 1630370142498865194)) (node (node (lf 963857191810515078) (lf 1008905281637974068) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3691421747) (lf 9150593959243499175976) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 8412724221582542372950) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 6375596055) (lf 954855485616750616) (lf 6375596055) (lf 6375596055)) (node (lf 104466155389082) (lf 9150593961442522431532) (lf 104466155389082) (lf 104466155389082)) (node (lf 12765696389844703002650) (lf 972865488294707232) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3211535))) (node (node (node (lf 1122313) (lf 3539277) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 1117018059967332376) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503777987) (lf 8043735279319965663286) (lf 15503777987) (lf 15503777987)) (lf 15504007331)) (node (node (lf 14026940553) (lf 3424633) (lf 14026940553) (lf 14026940553)) (node (lf 11068316686594672459788) (lf 8634112140179386712092) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027448519) (lf 8855473085556978401338) (lf 14027448519) (lf 14027448519)) (lf 16175177901)) (node (node (lf 5972893705) (lf 1116992772206690358) (lf 5972893705) (lf 5972893705)) (node (lf 1499191) (lf 8486313016404165951532) (lf 1499191) (lf 1499191)) (node (lf 52232775721031) (lf 8855473103149164445786) (lf 52232775721031) (lf 52232775721031)) (lf 8121147481)) (node (node (lf 6509830169) (lf 1116987273641295896) (lf 6509830169) (lf 6509830169)) (node (lf 105015911309471) (lf 8855256909476329340980) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101305051) (lf 792708308187611144) (lf 15101305051) (lf 15101305051)) (lf 3293467)))) (node (node (node (node (lf 548875) (lf 3244331) (lf 548875) (lf 548875)) (node (lf 1017906985415508131) (lf 1035927976698888216) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 15235326147) (lf 8486457135990288580660) (lf 15235326147) (lf 15235326147)) (node (lf 15101321435) (lf 8191048000041778364428) (lf 15101321435) (lf 15101321435))) (node (node (lf 112710479093893) (lf 3162463) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112224777) (lf 7527082315773431414812) (lf 57727112224777) (lf 57727112224777)) (node (lf 118761216049288) (lf 8855446061760190873654) (lf 118761216049288) (lf 118761216049288)) (lf 57731273482311)) (node (node (lf 46732801155093) (lf 117656804573208) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 9150395800859894513704) (lf 12819243183) (lf 12819243183)) (node (lf 16174948559) (lf 9150621000632472748108) (lf 16174948559) (lf 16174948559)) (lf 1974385)) (node (node (lf 981886983818403986) (lf 1080983764853276683) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 450585) (lf 8633913990591875072044) (lf 450585) (lf 450585)) (node (lf 999917878962077846) (lf 9150666053121420951658) (lf 999917878962077846) (lf 999917878962077846)) (lf 2105567))) (node (node (node (lf 1089541) (lf 3506491) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 1080976068271767576) (lf 99517413531813) (lf 99517413531813)) (node (lf 11953940565910645915652) (lf 8634085131775761973300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332689952801) (lf 7231862348601457147924) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 647215) (lf 3539301) (lf 647215) (lf 647215)) (node (lf 58827831894059) (lf 7822257242551085383708) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173398221003) (lf 9150503897146556252218) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 62129454243881)) (node (node (lf 954862087519248516) (lf 810740300963545128) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 132503030849709) (lf 8043735271623384268840) (lf 132503030849709) (lf 132503030849709)) (node (lf 5839151171) (lf 8634085149367948017748) (lf 5839151171) (lf 5839151171)) (lf 974899)) (node (node (lf 990879889489084556) (lf 810733698323546136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34638576115755) (lf 8855392013067104190508) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272279) (lf 1103490770289606676) (lf 15101272279) (lf 15101272279)) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3227975) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 1008926169741606936) (lf 1368103) (lf 1368103)) (node (lf 125907840311429) (lf 8855274924974350483510) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746396616225063072) (lf 972865487422292000) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (node (lf 1053944579064422562) (lf 9150548916650155622428) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8707800064226900869260) (lf 8634058113476532584506) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 15906726059)) (node (node (lf 1677910037) (lf 1035926877187244043) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 8855473075661373751336) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 8634103164865969160278) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 958517)) (node (node (lf 12819112095) (lf 1035920280117379096) (lf 12819112095) (lf 12819112095)) (node (lf 4094124061) (lf 9150620983040286703660) (lf 4094124061) (lf 4094124061)) (node (lf 122610379350171) (lf 909823889604427824) (lf 122610379350171) (lf 122610379350171)) (lf 3326223))) (node (node (node (lf 9740061028098481635332) (lf 3342673) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8486322024707362447494) (lf 1117021358502264856) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 127008023044291) (lf 8634031089679745056822) (lf 127008023044291) (lf 127008023044291)) (lf 1876069)) (node (node (lf 7674638256168252833928) (lf 3187075) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 9150638988642703196188) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 9150666026733141884986) (lf 14966972619) (lf 14966972619)) (lf 8855504637150434525356)) (node (node (lf 32437539397651) (lf 1080976069815566412) (lf 32437539397651) (lf 32437539397651)) (node (lf 7986470967) (lf 6863008545114027376684) (lf 7986470967) (lf 7986470967)) (node (lf 65427317907527) (lf 9150666044325327929434) (lf 65427317907527) (lf 65427317907527)) (lf 17181909236)) (node (node (lf 88521290514576) (lf 954862082686615576) (lf 88521290514576) (lf 88521290514576)) (node (lf 12819292335) (lf 8412553066105004310580) (lf 12819292335) (lf 12819292335)) (node (lf 15101305045) (lf 5903624713299868942348) (lf 15101305045) (lf 15101305045)) (lf 3440925)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457325) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 954865381221548056) (lf 55528357437477) (lf 55528357437477)) (node (lf 14161633475) (lf 8265105214304626065460) (lf 14161633475) (lf 14161633475)) (node (lf 15101321375) (lf 738667311682322444) (lf 15101321375) (lf 15101321375))) (node (node (lf 918820095555379332) (lf 3375457) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046766601) (lf 8264952078723155656732) (lf 7046766601) (lf 7046766601)) (node (lf 58829979623499) (lf 8855464076158700388406) (lf 58829979623499) (lf 58829979623499)) (lf 65427854647335)) (node (node (lf 99516339626131) (lf 136347495104519) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433771) (lf 7822257249148155150376) (lf 1433771) (lf 1433771)) (node (lf 132506252353741) (lf 8412679184486756958292) (lf 132506252353741) (lf 132506252353741)) (lf 202317723467824)) (node (node (lf 10478020867438799962132) (lf 1117015861950873696) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 434217) (lf 7896125292435443646508) (lf 434217) (lf 434217)) (node (lf 66526426882133) (lf 1103463281961631756) (lf 66526426882133) (lf 66526426882133)) (lf 17181687998))) (node (node (node (lf 2483134469) (lf 3277119) (lf 2483134469) (lf 2483134469)) (node (lf 125906229469349) (lf 1008922871206674456) (lf 125906229469349) (lf 125906229469349)) (node (lf 15369543875) (lf 9150611980239078457396) (lf 15369543875) (lf 15369543875)) (node (lf 1585320401457250336) (lf 7674755343157132083220) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433745) (lf 3178857) (lf 1433745) (lf 1433745)) (node (lf 90068884532267569981440010) (lf 8855274910680699322396) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 8412670162993851039802) (lf 44535388921869) (lf 44535388921869)) (lf 66527500738601)) (node (node (lf 84023517438318590189256710) (lf 810742494416699403) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030833297) (lf 9150539916047970631720) (lf 132503030833297) (lf 132503030833297)) (node (lf 14295916739) (lf 9150611997831264501844) (lf 14295916739) (lf 14295916739)) (lf 811091)) (node (node (lf 2214846491) (lf 1008892084880637976) (lf 2214846491) (lf 2214846491)) (node (lf 94905178124558541550665770) (lf 8486466138791496826924) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 136904298930389) (lf 999880489391865876) (lf 136904298930389) (lf 136904298930389)) (lf 3178761))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 1026943867054456856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 56630687883331) (lf 8043699250522946633782) (lf 56630687883331) (lf 56630687883331)) (node (lf 7181492323) (lf 792723701350400036) (lf 7181492323) (lf 7181492323))) (node (node (lf 5436088337) (lf 3359091) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131661) (lf 8412724189696705167388) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 8634085135074296856634) (lf 1695823) (lf 1695823)) (lf 129207851638955)) (node (node (lf 1677910025) (lf 1116991671687872519) (lf 1677910025) (lf 1677910025)) (node (lf 3557187621) (lf 6715425585324827770924) (lf 3557187621) (lf 3557187621)) (node (lf 119311307415701) (lf 9150621006130030886998) (lf 119311307415701) (lf 119311307415701)) (lf 2007221)) (node (node (lf 14966579355) (lf 810742494416699416) (lf 14966579355) (lf 14966579355)) (node (lf 4094074925) (lf 7527091336166825705524) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 5903624711100845686792) (lf 122610245066907) (lf 122610245066907)) (lf 3277079))) (node (node (node (lf 756683911430455428) (lf 3473749) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 22542605918217) (lf 9150341751067296202780) (lf 22542605918217) (lf 22542605918217)) (node (lf 13356277897) (lf 8486466144289054965814) (lf 13356277897) (lf 13356277897)) (lf 13134604253569890156580)) (node (node (lf 1812127763) (lf 3416479) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693907596) (lf 7822194198753371848744) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1827023) (lf 8855392030659290234956) (lf 1827023) (lf 1827023)) (lf 16175161519)) (node (node (lf 87421711769747) (lf 1035944469373550603) (lf 87421711769747) (lf 87421711769747)) (node (lf 65425170161703) (lf 8043600165833586163756) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441748167) (lf 9150621011627589025888) (lf 119311441748167) (lf 119311441748167)) (lf 1007723)) (node (node (lf 123156108116112) (lf 1026919677798285336) (lf 123156108116112) (lf 123156108116112)) (node (lf 516129) (lf 9150422829054728552500) (lf 516129) (lf 516129)) (node (lf 14832803997) (lf 6493920523659648335884) (lf 14832803997) (lf 14832803997)) (lf 3244321)))) (node (node (node (node (lf 1597573) (lf 3326257) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 1026922976333217816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128323) (lf 8855401024664405458996) (lf 46734412128323) (lf 46734412128323)) (node (lf 14967070927) (lf 792710507210866700) (lf 14967070927) (lf 14967070927))) (node (node (lf 253969) (lf 3490145) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 8855247889082935050268) (lf 97318121808009) (lf 97318121808009)) (node (lf 99740291233317385788735498) (lf 8855491097756464660534) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15504007335)) (node (node (lf 117108525670533) (lf 1008892087498440732) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450033) (lf 9150422822457658785832) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 9150548947436481200212) (lf 15101206673) (lf 15101206673)) (lf 16174948529)) (node (node (lf 88521223397525) (lf 1053968763756265483) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606745) (lf 8855355984270085161004) (lf 8120606745) (lf 8120606745)) (node (lf 66526426882073) (lf 882782501033508876) (lf 66526426882073) (lf 66526426882073)) (lf 17249018097))) (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 1080980466318344216) (lf 125905692565637) (lf 125905692565637)) (node (lf 14295867589) (lf 8855491096656953032756) (lf 14295867589) (lf 14295867589)) (node (lf 123709890961617) (lf 7969759134248457289750) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695879) (lf 3359083) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 9150503880653881835548) (lf 129205167038635) (lf 129205167038635)) (node (lf 1495239061920104460) (lf 9150539925943575281722) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 13282196226605860028456)) (node (node (lf 100615985488019) (lf 1080958477629521964) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855234388183685070992) (lf 8634058103580927934504) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 9150639019429028773972) (lf 14430134419) (lf 14430134419)) (lf 2007267)) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 12752216234) (lf 8412697176895033917484) (lf 12752216234) (lf 12752216234)) (node (lf 1794139) (lf 972859990736568342) (lf 1794139) (lf 1794139)) (lf 3293449))) (node (node (node (lf 1122439) (lf 3391821) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1117015860944044056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 8633995060882726027318) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15369789635) (lf 792726999885283370) (lf 15369789635) (lf 15369789635))) (node (node (lf 11879456909) (lf 3506547) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 8486529180390187106332) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 8634103149472806371386) (lf 5302214727) (lf 5302214727)) (lf 15906726093)) (node (node (lf 1677893641) (lf 981884783385329718) (lf 1677893641) (lf 1677893641)) (node (lf 93091568025196665124454420) (lf 7896017206044386557996) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 8634085152666482901082) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986798679)) (node (node (lf 1318945) (lf 963864884028997656) (lf 1318945) (lf 1318945)) (node (lf 4228341815) (lf 8264961099116549947444) (lf 4228341815) (lf 4228341815)) (node (lf 999920078253867162) (lf 7969714090555602108424) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162395))) (node (node (node (lf 614411) (lf 3424599) (lf 614411) (lf 614411)) (node (lf 2751782921) (lf 7527046286976412385308) (lf 2751782921) (lf 2751782921)) (node (lf 14027366537) (lf 8265123229802647207990) (lf 14027366537) (lf 14027366537)) (lf 125909316706469)) (node (node (lf 10403111059) (lf 3539325) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 8412490009113151242280) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 8855419052257054507084) (lf 62128917192721) (lf 62128917192721)) (lf 1974447)) (node (node (lf 120407060603027) (lf 1117009264881107028) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752183446) (lf 8633895976193365557292) (lf 12752183446) (lf 12752183446)) (node (lf 119311441649815) (lf 8634112179761805312100) (lf 119311441649815) (lf 119311441649815)) (lf 208915397509180)) (node (node (lf 3422855203) (lf 1116991671687872536) (lf 3422855203) (lf 3422855203)) (node (lf 1441185969645944864) (lf 8412634130898297126964) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 53332690034767) (lf 7453151215494289850380) (lf 53332690034767) (lf 53332690034767)) (lf 3162407))))) (node (node (node (node (node (lf 548869) (lf 3326247) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 981884780365135896) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 7896161325630509187124) (lf 13356277955) (lf 13356277955)) (node (lf 12913148743045081579550) (lf 5682272791614206427148) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 112710479126669) (lf 3440987) (lf 112710479126669) (lf 112710479126669)) (node (lf 57727649128485) (lf 9150359765465805717532) (lf 57727649128485) (lf 57727649128485)) (node (lf 114362498449544) (lf 8412724203990356328502) (lf 114362498449544) (lf 114362498449544)) (lf 9003074083391570215076)) (node (node (lf 46730922074131) (lf 94567060045848) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228243495) (lf 8486313014205142695976) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 9150611993433217990732) (lf 123709085573325) (lf 123709085573325)) (lf 1892559)) (node (node (lf 837756402579759250) (lf 1053962166686400523) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3691421721) (lf 8264979109117012951084) (lf 3691421721) (lf 3691421721)) (node (lf 999917878962176198) (lf 8855491124144743727206) (lf 999917878962176198) (lf 999917878962176198)) (lf 2007261))) (node (node (node (lf 1597587) (lf 3359035) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 1008918473160097816) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021381) (lf 8855419039062914973748) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 7305631310497920057364) (lf 1843297) (lf 1843297))) (node (node (lf 385031) (lf 3424613) (lf 385031) (lf 385031)) (node (lf 96768365985928) (lf 8633895967397272535068) (lf 96768365985928) (lf 96768365985928)) (node (lf 129207314768067) (lf 8412634134196832010298) (lf 129207314768067) (lf 129207314768067)) (lf 66527500755045)) (node (node (lf 954862087519248530) (lf 1053928083772227612) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 7583703081) (lf 8633995053186144632872) (lf 7583703081) (lf 7583703081)) (node (lf 5839167571) (lf 9150566961834990714964) (lf 5839167571) (lf 5839167571)) (lf 1007735)) (node (node (lf 121506572181645) (lf 1117021359509012586) (lf 121506572181645) (lf 121506572181645)) (node (lf 1531963) (lf 8412670155297269645356) (lf 1531963) (lf 1531963)) (node (lf 12691900407449987498008) (lf 1103478675661520916) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3195139))) (node (node (node (lf 11074117765) (lf 3227973) (lf 11074117765) (lf 11074117765)) (node (lf 8412526037914533249156) (lf 1053959967663112216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15369543813) (lf 8043618185729653817398) (lf 15369543813) (lf 15369543813)) (node (lf 9445746397716005191840) (lf 7453277327278972731424) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1187857) (lf 3539307) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 9150539909450900865052) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 114912724033677) (lf 9150548933142830039098) (lf 114912724033677) (lf 114912724033677)) (lf 1630370142498668586)) (node (node (lf 963870385950048390) (lf 1026919677798285319) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3959857203) (lf 8486529186987256873000) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 8855446079352376918102) (lf 48933972254741) (lf 48933972254741)) (lf 991349)) (node (node (lf 6375858207) (lf 981877083783626776) (lf 6375858207) (lf 6375858207)) (node (lf 499771) (lf 8486529189186280128556) (lf 499771) (lf 499771)) (node (lf 12765696389844702937114) (lf 1103500666699710496) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244303))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 1080990361923141656) (lf 127005875298467) (lf 127005875298467)) (node (lf 14430101703) (lf 8265096208204882935862) (lf 14430101703) (lf 14430101703)) (lf 15772442819)) (node (node (lf 11879587985) (lf 3449251) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 8855473069064303984668) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 9150620990736868098106) (lf 14966989007) (lf 14966989007)) (lf 15906676941)) (node (node (lf 84628054144109948558278664) (lf 1035930175722176523) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4228309043) (lf 8633886968994110799916) (lf 4228309043) (lf 4228309043)) (node (lf 52232775720983) (lf 9150621008329054142554) (lf 52232775720983) (lf 52232775720983)) (lf 8121032793)) (node (node (lf 87046200935750735069642768) (lf 819754091852234776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12819325111) (lf 9150404814656219037748) (lf 12819325111) (lf 12819325111)) (node (lf 14832853205) (lf 972852293282758664) (lf 14832853205) (lf 14832853205)) (lf 3326235)))) (node (node (node (node (lf 286739) (lf 3309867) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 1053942375476805656) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 8634031088580233429044) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 6272613637970259607564) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112711552835717) (lf 3277151) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670217) (lf 7822230220953321111580) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (lf 65427989127239)) (node (node (lf 46731190509573) (lf 119855827861528) (lf 46731190509573) (lf 46731190509573)) (node (lf 1450159) (lf 8264961092519480180776) (lf 1450159) (lf 1450159)) (node (lf 15101206733) (lf 9150639015030982262860) (lf 15101206733) (lf 15101206733)) (lf 62129454063665)) (node (node (lf 981886983952621714) (lf 1117012563415990362) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 991287) (lf 8855274919476792344620) (lf 991287) (lf 991287)) (node (lf 999917328870719638) (lf 134701583917098) (lf 999917328870719638) (lf 999917328870719638)) (lf 2105535))) (node (node (node (lf 872488965) (lf 3522875) (lf 872488965) (lf 872488965)) (node (lf 95119098552453) (lf 1117004865827602456) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940565911115702276) (lf 9150593965840568942644) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332287299617) (lf 7305649324896429572116) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81605370723245044590002182) (lf 3359079) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831861283) (lf 8264979100320919928860) (lf 58827831861283) (lf 58827831861283)) (node (lf 1053962173398212802) (lf 7896161328929044070458) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 66527500754985)) (node (node (lf 1237015) (lf 819747500218302504) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 8265096200508301541416) (lf 132503030849705) (lf 132503030849705)) (node (lf 5839151123) (lf 8855446078252865290324) (lf 5839151123) (lf 5839151123)) (lf 1007715)) (node (node (lf 990878240020267148) (lf 819740897712504856) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34638576115739) (lf 9150539918246993887276) (lf 34638576115739) (lf 34638576115739)) (node (lf 136904298930391) (lf 1103496267847827476) (lf 136904298930391) (lf 136904298930391)) (lf 3318163))) (node (node (node (lf 13221798021) (lf 3260743) (lf 13221798021) (lf 13221798021)) (node (lf 56628003282983) (lf 1026940568519524376) (lf 56628003282983) (lf 56628003282983)) (node (lf 125908377182341) (lf 9150422830154240180278) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 747687705076613156) (lf 1859683) (lf 1859683))) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 8486484144393913319452) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132620) (lf 8855419042361449857082) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 15772442827)) (node (node (lf 18143619768329) (lf 1053941277911760948) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959840803) (lf 9150620980841263448104) (lf 3959840803) (lf 3959840803)) (node (lf 12544308436063486509076) (lf 9150611998930776129622) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2040053)) (node (node (lf 14966595743) (lf 1053934678895296536) (lf 14966595743) (lf 14966595743)) (node (lf 499765) (lf 8855491092258906521644) (lf 499765) (lf 499765)) (node (lf 121510733439179) (lf 118755511042136) (lf 121510733439179) (lf 121510733439179)) (lf 3277077))) (node (node (node (lf 9740061028098951421958) (lf 3375445) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8486322024707295297670) (lf 1117024657037197336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 8855392018564662329398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731139018789)) (node (node (lf 1204243) (lf 3219847) (lf 1204243) (lf 1204243)) (node (lf 130303739076749) (lf 9150666010240467468316) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695947) (lf 8043735291414593568844) (lf 1695947) (lf 1695947)) (lf 16175161575)) (node (node (lf 50031738724379) (lf 1117004866834595916) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691307031) (lf 7527091331768779194412) (lf 3691307031) (lf 3691307031)) (node (lf 52232641372183) (lf 8486529217773582450784) (lf 52232641372183) (lf 52232641372183)) (lf 140754200461528)) (node (node (lf 123156108132508) (lf 963869282075574296) (lf 123156108132508) (lf 123156108132508)) (node (lf 12819292319) (lf 8486340042399976734772) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 6051198665889813790732) (lf 15101305037) (lf 15101305037)) (lf 3473693)))) (node (node (node (node (lf 1106053) (lf 3522861) (lf 1106053) (lf 1106053)) (node (lf 55528894341157) (lf 963872580610506776) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 8412679166894570913844) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099727) (lf 7453250294686092181516) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 918828891648401540) (lf 3408225) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121824421) (lf 8412526031313100505116) (lf 97318121824421) (lf 97318121824421)) (node (lf 99739700883462732043010058) (lf 9150611981338590085174) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13208400238713586335814)) (node (node (lf 117108525670547) (lf 136348502523928) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 8264979106917989695528) (lf 12819226791) (lf 12819226791)) (node (lf 123709085556881) (lf 8486466160781729382484) (lf 123709085556881) (lf 123709085556881)) (lf 1657386792259289136)) (node (node (lf 10478020867438799962124) (lf 1035953265466703879) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 434201) (lf 8043699245025388494892) (lf 434201) (lf 434201)) (node (lf 48934106603545) (lf 666609718919331852) (lf 48934106603545) (lf 48934106603545)) (lf 2105593))) (node (node (node (lf 4630618117) (lf 3309887) (lf 4630618117) (lf 4630618117)) (node (lf 125905424130181) (lf 1026937269984591896) (lf 125905424130181) (lf 125905424130181)) (node (lf 117111747289283) (lf 8634112153373526245428) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401054597152) (lf 972858890352525332) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1695889) (lf 3228009) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 9150422815860589019164) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 8486457139288823463994) (lf 42336231399437) (lf 42336231399437)) (lf 66528037642281)) (node (node (lf 84023517546404981246148614) (lf 819749699241558060) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030800529) (lf 8265105207707556298792) (lf 132503030800529) (lf 132503030800529)) (node (lf 14295916691) (lf 8634112170965712289876) (lf 14295916691) (lf 14295916691)) (lf 811059)) (node (node (lf 2214846487) (lf 1026906483658555416) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665754) (lf 8855401020266358947884) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885013) (lf 720658411603361814) (lf 16711885013) (lf 16711885013)) (lf 3211529))) (node (node (node (lf 188423) (lf 3244363) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 1035951066443415576) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027664488512300269574) (lf 8265060179407863906358) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181459491) (lf 972867686445547556) (lf 7181459491) (lf 7181459491))) (node (node (lf 5436219409) (lf 3391859) (lf 5436219409) (lf 5436219409)) (node (lf 33538124898341) (lf 8486511165991677591580) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465227) (lf 8855446063959214129210) (lf 5436465227) (lf 5436465227)) (lf 1062978719843958954)) (node (node (lf 48929945346057) (lf 1116991672695062580) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187605) (lf 6862999537914772619308) (lf 3557187605) (lf 3557187605)) (node (lf 9003002018649834406084) (lf 8855491115348650704982) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8121147495)) (node (node (lf 12819095703) (lf 819749693805658136) (lf 12819095703) (lf 12819095703)) (node (lf 4094074909) (lf 7822239241346715402292) (lf 4094074909) (lf 4094074909)) (node (lf 122610245001371) (lf 5903633718300100444168) (lf 122610245001371) (lf 122610245001371)) (lf 3293463))) (node (node (node (lf 106507) (lf 3490133) (lf 106507) (lf 106507)) (node (lf 3288670247) (lf 6641602571436743295004) (lf 3288670247) (lf 3288670247)) (node (lf 14564335815) (lf 8634040096878999814198) (lf 14564335815) (lf 14564335815)) (lf 13134604255219358924836)) (node (node (lf 10134659219) (lf 3441021) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 7895981175048344272936) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 9150539935839179931724) (lf 1712209) (lf 1712209)) (lf 1974503)) (node (node (lf 102815008792731) (lf 1053958870097805396) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015642742935) (lf 8264961094718503436332) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 8855491120846208843872) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 1335331) (lf 1035926877187244056) (lf 1335331) (lf 1335331)) (node (lf 4228259873) (lf 7822338320538517733428) (lf 4228259873) (lf 4228259873)) (node (lf 14832738461) (lf 7010429357724455305228) (lf 14832738461) (lf 14832738461)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 1053944574500093976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042021443) (lf 9150548929844295155764) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070879) (lf 5903633724897170210836) (lf 14967070879) (lf 14967070879))) (node (node (lf 385041) (lf 3514795) (lf 385041) (lf 385041)) (node (lf 96768366002340) (lf 9150395794262824747036) (lf 96768366002340) (lf 96768366002340)) (node (lf 120410416455883) (lf 9150639002936354357302) (lf 120410416455883) (lf 120410416455883)) (lf 127008828350631)) (node (node (lf 117110136348821) (lf 1026906483658555399) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719405) (lf 7822338313941447966760) (lf 3288719405) (lf 3288719405)) (node (lf 16174948497) (lf 8265123246295321624660) (lf 16174948497) (lf 16174948497)) (lf 1153054011597390000)) (node (node (lf 88521223397517) (lf 1080990363466727526) (lf 88521223397517) (lf 88521223397517)) (node (lf 335897) (lf 9150503889449974857772) (lf 335897) (lf 335897)) (node (lf 66526963769429) (lf 76974069186572) (lf 66526963769429) (lf 66526963769429)) (lf 17249018081))) (node (node (node (lf 10000343173) (lf 3522881) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 1117009263874179096) (lf 125906229436549) (lf 125906229436549)) (node (lf 15369609413) (lf 9150639001836842729524) (lf 15369609413) (lf 15369609413)) (node (lf 141302345441489) (lf 6272613645666841002010) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1433759) (lf 3391851) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 8265096193911231774748) (lf 102816082649251) (lf 102816082649251)) (node (lf 1495237412451287052) (lf 8043744288718243676218) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1925227)) (node (node (lf 118209782145171) (lf 1116987274648551468) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 8855419032465845207080) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 9150666041026793046100) (lf 14698569923) (lf 14698569923)) (lf 2007251)) (node (node (lf 4228112411) (lf 810740295393411096) (lf 4228112411) (lf 4228112411)) (node (lf 12752216218) (lf 8486484153190006341676) (lf 12752216218) (lf 12752216218)) (node (lf 52232909840411) (lf 972859991139221526) (lf 52232909840411) (lf 52232909840411)) (lf 3326217))) (node (node (node (lf 1237127) (lf 3440973) (lf 1237127) (lf 1237127)) (node (lf 100616656707747) (lf 1035953265466703896) (lf 100616656707747) (lf 100616656707747)) (node (lf 98531217821735768159698950) (lf 8855355989767643299894) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789603) (lf 7674755358550294872112) (lf 15369789603) (lf 15369789603))) (node (node (lf 14026940557) (lf 3539315) (lf 14026940557) (lf 14026940557)) (node (lf 11068316686594672508964) (lf 8634103132980131954716) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6375989323) (lf 8855464078357723643962) (lf 6375989323) (lf 6375989323)) (lf 15906726061)) (node (node (lf 2214797321) (lf 1008906381149601846) (lf 2214797321) (lf 2214797321)) (node (lf 16376045732) (lf 8043591158634331406380) (lf 16376045732) (lf 16376045732)) (node (lf 9003002018649834291348) (lf 9150593986731289870426) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 7986798647)) (node (node (lf 2214830105) (lf 1008900880973791256) (lf 2214830105) (lf 2214830105)) (node (lf 4228341807) (lf 8412535051706494795828) (lf 4228341807) (lf 4228341807)) (node (lf 999920078253801626) (lf 720650714149552136) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195163))) (node (node (node (lf 1155085) (lf 3490135) (lf 1155085) (lf 1155085)) (node (lf 7046766631) (lf 7822194192156302082076) (lf 7046766631) (lf 7046766631)) (node (lf 14564237449) (lf 8412697182392592056374) (lf 14564237449) (lf 14564237449)) (lf 130307497435301)) (node (node (lf 14161207443) (lf 3383707) (lf 14161207443) (lf 14161207443)) (node (lf 3288719399) (lf 8633850937998068514856) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 9150566957436944203852) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1925351)) (node (node (lf 120409073885339) (lf 1035945568885194763) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282282134) (lf 8855256905078282829868) (lf 12282282134) (lf 12282282134)) (node (lf 122609976631495) (lf 8855473108646722584676) (lf 122609976631495) (lf 122609976631495)) (lf 2105589)) (node (node (lf 2886000675) (lf 837769590141796376) (lf 2886000675) (lf 2886000675)) (node (lf 1597507) (lf 8486421107193269551156) (lf 1597507) (lf 1597507)) (node (lf 53332690034719) (lf 7674512144379207122956) (lf 53332690034719) (lf 53332690034719)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p33769 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1daa7b6c6eb09913d7e0df805906e63d7a7b0c63903dd11be031846e9e0309e47804837912220da780c0cf1ed920167b0880490670dbc7844801860e06fc1d88f0107c62004470883290b320e442c4ebb80823aea7d8c51109911f7647687dc9f5f009c2284fad804a063a7d5c62b191d3ea60e580c49f4f00a42284fa584020912405c46b0b151f2640582b48b83170446a40af8f9202ba7d1c0eb09ca03127d0c0eb0f83139c06240838f82020a7cfc4f301893e7628d864c9f37038c06247cf91921f3a7ccc51b0e3d3e5e42487b49f2b1f7c4254f9381be02627c8c0df01253e3e1818f009f1b03ac791485591de2152791c30901891f0e02a80af0f8623b43da806b000a0b2219ac3350189213602480948f8f02bc791813480d302bc3e187c711da23843da884d00d2001c22b4f8b80c20c2c0624f85837e01e47c24f89808e026a7c3c3731e113e1607a83731e7d3e0e28980c49eff3dfc25747ab819e13743d54f3589ae015479a4f8180aa11627bfc02301893df628c80c49ef70c541664f7980aa001c03447cd8f9a02ba7bbc055029e04d27bac62d1d351eae14980550f553dce3e180ae80df01540374f71815e1f0c47687b500d53dbe2b588d485930b2412b4f6d82aa3c2246bc8f511ae1cea7b5c05504ea00c40334efd9dfa01ba7b4c14f019a09e417f8f089ecf01540344f6580aa00cc0344f2d8c5a140a784c0551e5a22444028255001e00147844f2d80aa1ef43eb8f2c906b232441a4f0d802a02bc78687a6901f22444074f6380be07642bd8144908f238442348539072214a7b0c8910fc91f063e080ae8f8b1f140574f0f876202bc78781709d3702bc2818e9b0f853d7e07a813285630ec41584f5d8a5617ec2e24ef980c23be27adc07b05613d6618583389eaf081c18882cc9eab3d544fc8c0f02162a6a7aacf55021204345624f55947604444dd4f53861609a27a8c77d11c623d44794f2b816602e47954f4f8b5a191a7a6c46b0b1d1ece3d988769df30c2c77c488591ea22127a5cf251019239647388e48f971f2c057487191ea21c27a4c26306f53d1e07c818e9e3b036c78e407581c201d27a2c4e901891ebe06c87ae9df702cc77d480b815e3c34405480991da20227a1c8e110013d063fa87b991c21ee279fc057015e3c8c09d482791fe209a744c0e90c8207ca40cc8190651235639d877d1d12235279bc221053d3c7e477880a8ffb016479b47c18f8623b43e047af807a024a3d2c7fd100a1e943d787b510a23c7a79ec7c7015d1eae05787c30f8e1e943d587b5109a3c7e78f806a9e7723844264f39900a22444284f3783fe095a79ac40508b13cce202856f08bd3cc618982cc9e5f055478c47d380ae033c1478155015e1f0c3e387a50f561ed43e98f2d80ce000c0994f2b807e01d2794c4e301893c9e79180ae9e433c840574f2591c21f4a791c7d311c21f1a790c7c91d6e04ca40dc7af10353c7e00384589e3b069477d47d191da1f4278dc057006203340a78f1980ce3bf60578efd0f691f8e46487e29e0b3c143fe4f17837a04ca78ac8ed0ff93c4e02e80748fbf23bc3ef484991da2122788c0af1e1f1f7c786c8ef0f893c2e07b81428fab1f5446488029e1304cc0338f078fa23c1647687b49e071ebc40248bf91ea22fa164c805015e1ebc3e5424b86260b22121c2430036092a780c1ff04a93bfe07e818e903302bc40c8efd91da1f0a77dc04501253be610082689def018418b820104d5233e38987b18f62233a77ac01d00520902779c3a115e93bc627b84c89ddf1d4c21e85f30aad3bb610487429dd71d3c2db876a8f671ecc4754ee9810e134a773c16f03290d863aa83609dcb0e8c4f047718e9e16c43b84ee38e9e1e743b54ee18e9e1dc276fceaf0055236646c873a9dbb1fb4439c8e710e5220e44188ff0fd11db63a7876c9db721bc76cc8ff11053b5e07383389dab17c40d6487b91fe21ea769ced10e85208647388209da30094013866a9d9f17dc04381eb03593b361058ecb862a0b1a764c7610b3604c42b84ec786260b12762c311058d210e2f986e7089213223d1c429002a210c47687a29d871b742f484a509913b063a886810f12155a75fc7970ed93af61df83c304060c4c1634ebb80ba038c14e80749d33103c74c4d0589d6103c2574d039a06341435286b11a19341668886a71a15340e6838d050d56340a418c8ed10613ae64278eb791921f5275ac0bd00553ace3a486771d631df445388e711ed3abe10287429d5b13b42574eab8e3e0c3c754c4f501893a9e07d85429d4b17bc2674ea38e821622750c1cf0c492236476888c9d3f03dc09241f58bde134a0f7c1f5016607ba3b9c5b90ee51dbe3a7876e9d3b212474dc8ed10cd3a6627584a89d2f1d5411a86889d2b14ec29e873f06be3a4e11f822b00553a46375873f1d1f17dc3c54e8d8eee12542e18e8b8efa220c744c8ff11e13a1e18a82c89d0b081c1624e838eee12543634e8191c6229647a88a49cff1df440a88d111f139f639f86eb1cf717bc3c54e798eee12542e44e778d42399a73ac50b0a3a0312739c101031139c67388d2f0b2a351a738c5990b3e346a55ac3c707a62ad2737c3d1175939b629a8537005539ae19287169cd31de41a683dd078e0ed2733c207062209ba732c7770bf614ac2e14e63864a0b7a3b4c7470ed1) (ReplayFast.packedGroup 6 0x41ae1a383b8a0cf419c4d090570dc21b6437288b9133226743a4877520de237a833d06b20ce417c4b586dd0dce26748368998a0bf01f403b905ea0cf01f403d886120e6266437486db127626743ba86c90e46419a839c865102e01dc03d906d133a1b7c49d907105c6083c10b835f129941c636f906f87a224ea836c07d00f64152835c07d00ee231445d886320c241a637586dd0dce24ec4ce89990eea1d24833c3d111b9419608f8362a0c72394460506192d6417e27d84bca0bb01e403b83d320b7078c0cb505990e6152420d84210d022662829c07d00f61bc4829505780fa01ec37086d91332267482ac6530d91414e363899ca0a3047c2ac504f89de1c2a826c5290b91412e02c88511e763c0c79e800b04ad412606d80c4a08f17a42f047ad8d3222cc3d6504587620f8a821c4ad095e10240fa5041852640fe202903d88b240ee7cb806aa073073c07487c0a06f00cc067829300d540d62f881b0a06700cc22c90319f2e3d9a817c03d012940b6187871d09d21c2a815c0fd0ed5185e30b90298a72176a813c1d101fa061a812c6eb09a117562ea8e728c970dac09946458c961e0c32250238e863abc015865d049140860e183730265407e29c85e50c12176a80ec0f9039206740c34fb58db63ed280dc187031604042ed50118f364042406c30303fe0ec41b9880ca033159c09d4fb78cd23eda80bc69b0e8540563358742a02717d43c550118b5a403e3088642a01b104c2088742a017214c22b4f0f80f60c1478747c980f60c141d887c8a0133c1412b4f5f86e63d7c3ea825491f323e412b5007911e1812802c27d1f1d400e018806c901b203415a500183f23dac78282549fff017c0eb80c49ffb1e6c30887949ff707640a14ff98dba1b5a7fbc65b0d013fd61b48f8e9f53017c7d44ff38b7a05ca7f8c5f30f153fbe1d881bf02e13fb61b082469fd70c340ed8fa09d53076c7544fe986be04b27f3c5ab0a623bba7f2c40108ad1bce37980c49fc715840a24fe18f321e2a7efc04100e93ee60eb805f1f713f7612b8f4180261162754c31b1d51079e7a081e69fb70dbc78b4fd98c5e079a177c2ef0f153f5e41388de9fab3abc12248398e9e1e2a216c2570ffe201c4228853107210b422d85950d753f4e2b7813a9fa30454111802a9f9f0d941f847cf8f9e00527e6c40708dd398e7578248901b398c4064fcb86360fc27e4c691080211627e3c4e508dd3c2e0eb8f0a9f8b20fc3be4fc386363e7a7e0c5110e3d3e8e36e878a9f0b00941b082489f031f4478b4f77874e0fc2421c045025a048c049809b004a037c42182489ee71b7c17a4f69881a102c3a14f3983822102799c0671e0e3c5a796c0e1007e3c4a78dc86311e518ee31d81f29cc73d0c7c748ff829e3c5a47ec2551e061ef403548fb84b623e679c845891ef1ee4035408380ee020a164c05905911eae03e87aa8f4b016c3d248f5836e3c6a400c05910010ac603d82b091e3136c79648ef860e3e12476c4df1e65239e0318fa291c306dc7bb48d9836e3da2468c4d91f011dce3a7877280d70154035406780aa019a036c05500d91b1e3ba86c68d931dd436446c58eea1b12361c7750d85172e3bb85ca8b8f1ddc2e345c38eee170a33ac7490ce905c603c817084ab016412a42b380f60aca0b9c07902e5116e02d845a88b3016c22c449980fa126222bc05b08ad117e02d845e88bb016c22e425980b2096212ec05904b9095e02c825684b7016412d413b80ae04ea09ac057026904de02b81368273015c09c413380ae04ca24bc07d092d126e03e849a919313ec25d435d8e9a0d722a7c74b0a9d15363a5854c8a971d2c2a542b580f60ad224ec07d09390ed63bc83b48b931ddc2e445c58eee17121dcc77907710ede3bc83b68a931d2c2a448c387a2398a33bc7490ced19c63a486708ce71d2433945b18e9e16c245ec8e711b122c647388b090fb239c43e47db91ce1f6a453c8e7114d22de47a88f090bb23d442e481391ea204a3f5c8f50fd51ea647087a8913f238445b484191da3dca41fc841107d20be420882e904b210441248179082205a3f9c8410fe5227644f889c9117227c445487f913e21fa43bc89f10ed218e44f88628fe3227c3f848bb91a2230a459c8d11165218646888609153234445448b991fe22f2457c8ff115d20e641c88ba912720e4449488190722202436c83910d9224644888b88ff722443fd435191920d42447c8c9111d1e9e47787a6908b23bc42247f991de1fe23bec8fd0ef923ce47d877c91e323cc3be48df91e21df246ec8f90ef9236e47b877c8e77237c39d481f91ba1cea3d6c8db0e750d4640f8350802b1eb400a47a98f5200523d3c7a700293e3e02c8f8e9e2f03d402b8f169f7f036401e8f129ea701847a94f5d8eee3d7203ac05d00e93afe3a78ebe8d071d443414e7780c239da134c06104d109be030826e84d70184135426d80c209b22acc7530ab1050e02f81428293017c0a4414b80be052a0a3c05f028d051602f81448d031d4434046898ea21a22342c7510d091a1e3a886868abf1d4c2af455b8ea6156a2abc7530aad15763a9855c86c71d541b1435f8eaa0d7a733c0611ccd3ece0d28fb29f7b17bc7ddc79b0f153ee618d8f449e17017c7854fb78cce00aa40ac8d110293ed632d86d69f67036c0f6476b80be072c0a145b18b62)) (q (ReplayFast.packedGroup 6 0x268482f8861113613ec1e7894d07a624943cb89a3023e25d4488859f03ca18da365c5cb0f3226843cd899100fa01dc365882b10c241842e5879b13221b2c41687f120ba2494413879713461d1c46f807900fa1ddc3bc8775130a259c4ce84a502fe3702365c6cb10262662365c5cb0f36264443288e311d6227445f885d114a23943cb89a30d9a1b2c4c2861912fe16642fc87470f32268483686b1133a18c446d905f09ee1cbc4b58ec3083619c24b0c11d0ab9240632f865d0055204e2e5879b1322219447187eb20ba2494475889d10261e5c4d186cd0d96261430c897f0b3217e43cc89a10f061e0403b807b0c6213dc27d896b087e134c048906890cb172c3cb89a30d9a1b2c4c2861912fe1d643cd89910b321e644d087690d6e1ac41cc8931133242244a646cd8d9a2614365c9010b961ddc3cb89a30e8e1dfc1c789610e8621944b383e7077a1b44365899c9c0f22e446f48658eee1d1c03c807d00f60ee439c88649203172c3bb879713461d1c03c807d0a4a219674585c88d9b172c3cd89910f061e0448086cd133a219429287410a7214cc4bf89750b26381c4b584a50bbe1b5c18a87031c161fb482e892502f203140438513099d382e2e58797134621cc2a58399210d381e2e5879913421e6c4c8878100fa01dc27d905910be12f2432c5cb0f2e268c3a3879913421e6c4c8878300fa01dc2ed85dd094a25ac27d84bd10ca21843f988dd20ba1de484247ef8a66176a366c5cb0eea1e5c4d187470d97237c45c87ee8b97419c4c885cb11161b344c285e51c0e3834365899d0eea382a365c6f11c1a419c4c886cd130a17943c5906713221b344c285e50c1a1cfc36585da9c1b381c2e588891176205403b807b20ae2684706899d0dbe41a2706c5cb111222ec3f74e078b96222445d8e0720e21fbc4ce4e07a0ce264436689850bca41da366ce170d9a41dc36685cb111222ec703899920da41c44ce4e07a0de1b3670b86cd1342172c44488bb1c1a267483689990ea21e2c3748e071275385e3bb85cb1116419c4c885f10bda24944ba874b07a623ca706c5cb0d9a26843bb888b1c16381c36f893a9c171e2c3a288f29c0f172c444881500ee01ec70447ef80fa01ec3634335865a0cd2366c5cb111222ec82945cb80f201f43f785250b9617244c245cb8d9a419c4c885cb0fde1bc437d86fd0f2a41ec480807900fa01dc03d853f0a721504237897f1c2e177c25585150c9207348248e0d1c1615bc0a28e069c2f150437d86fd0f2a17640e9908d018a061c29083bb0c92412470b47ef80f201f48408975209a26143f789250d9a419c4c885cb20f624042ee8179211b1bf437d80c5211e148432447ef8d9a419c4c8851b0fdd420e37e80c48fdf419c4c8907b0b961b3432481dd0fde423484190908fdf1b3403c80770eaa1d444a6899907ae1bc40cb899d0fde22ec8365091a0ce264483d878aa103419c4c885cb20f6420432185b512220e8c4d150818d9a419c4c885cb0df61bf43ca907b1202148406281d30bba42044c2508f83d607a4062508d8d9a419c4c885cb20f61e2c84086e5130a24ec2ee83cb07b242164b3817f1249420e03c807d00ee1b8c82b896b118e23143f98863097a065c27b81dd0c9141a649d8e09864a0b822e5c07900fa17e43068611130a25fc29585ca9b1f0c6c38546cda0ce264483d807d00ee01ec84089850c1a420c4ba86cb0bbe176c80f85250e7e15043ca831b03a61b344ce870b0d8e13a446086490c8621cc2c8854b12220514085814d124a067c70446cd83a60c6c8338991120201f403b807b0e0603143c586cd1c2e037c82486488d972684834896b210625d43a590671322183484286cf0d961b4c83b8d8f1072268a845c1110331363e6c788cb11c6422c38884f70c8616442d687690eb225fa845c07d00ee01ec35b86b11262266434086830836083c11884bf1276219440b82e29b1f01ec45b8d8f0f1542162779084a0df1ba48375089846a0d7a843c10506c22532834d0671322183483485db094a127c842c70b06361e52834d067132218343ca831b20d2129424f870aa0d3419c4c8860d0f2a0c6c292908312ea01f403d9085133a1c2c36384e9118222ec32188730b22152420d90690991421639f8fa2a107419c4c8860d0a66176c3a98795063613bc38586cb0f154206833899120f601e403e904d0b8e17244ba85f90a4a14ac4bf85a90b0e190c83fc4710aad41ee03c807d0bca17b44c2904d12e941ce1dc87e9904e1fa2833d06720f641dc83d807900fa41cc462888b2102261482689750bea41fa840c5eb20ff0f4c4925073a0f641cc4ce906700fa01ec364906d0c9e26641e883cf1276253411d8682a0f741cc4ce877500f201f403d907f21021df447988df0fe6222c45c86c90e6a17244c285eb20f5420603c807d00f61d2c391872512ea1b242f388c5130a222c2e4507fa0ce41fc3a2878aa0ff41cc4ce877520ce237c45c906d133241f63a8878aa0e7419c839878b0eaa1d3c4a68399134541ee82e8924a0f3237c1a3882707713d467a88768a0ef1e2c3aa83cf129941d615e83bca0e741dc492907320e941de03c807d07a641743f787e90fe6218476c9077130a1ddc2e487250ef941de2f4896b20be41d637889a0a0e701e403e85f50bd617dc4ba898512d6413482f88611111) (ReplayFast.packedGroup 6 0xabc0b68ae6855f2b2c7fe8757055a33146b283db0e5a1c9c3a3898a855b2b2c7fe810f198a0f6c39687270e8e1bfc6b482ad13162baa156cffd06361c1c37f89a50c221e6c0b6c5f1211e3d3a087c75b021e05ae1d18a10821f33145658ffd06360f6c3ab872d0e561c9c394874707de19042f685ef0be22aec4b6891312561c1c5688989131a33f406280c70efa237c479882f117221dc1da83b70d860abc156816b02da124c2488f3d0f52108c087854c95a317bc2f889130e5a1c9c4c5c16f1fae0eda495cd652262342a320cacb1ffa0fbc39687470e4e0f6c8668cc50c221e6c3ab8641016e13a438384ef0c922f2c6b2913103da342c04886eb1d4919063cd8acb1ffa184418d8cc50d7e0fbc3858d5718f21cb43a3872707b64334320892a92db25b4898898a957734948988cf4927b06b47a3903492571d1c1d18a51226228b2489cad122622aea320c3a720fe145c0628fff002e007c031897b127a262c853818f0b1e3a4432081251256244c0b781df1c4141fe39587270c92190c2c8907f1d4a132c375841b11e644145d6507fa092036c02f8063127a07b4748858e9aaf12bc25680230cc614ec06285170e8619243c29049208533161d385e51989354e64c86ff1939331656585390c2241b480f84ef0b5a33126a0c4ef0d9e105c2554cc59ffa0c6c308879b21b61624853908f204d31e6308879b0b52190c298907f0b0d2b2e3cd87570eb21d6c63c8d5315963504306879507b60f9c37f8cc51aae0f1c2f287470e5a1c9c394877d11be20bc45c83b70d8605a424785de95971d5c3ac8d530eb631e43a38acb07b60fb41f783e7198a0f1c4c087070dfe44b406251358a2e44ce847911ca25b355c39687270e5243345db913119f21bac89651318e4e1ca424a90e591ba22ec3614acb8eb21ca4395872d0eb61d5c6a9898118f21e6c3a387950bf2185430987090dfe03145658cc51aae16f44c083bd077e0aa40b490e519f239e4741912f91762222872c0c50a2e439416380890dd644aa872c26706f52b2e6ab83c71d1a33e489686eb176e2b2c872512d8a2e355c2de8acb21ca2edc044912ba0863a92565c16902de3b3c565512980be0312893ca0d0d4e282a892c883032d444604083d92221448e3ab8768a24314c43a14fc789123f1c24645b78b6e3bba88fc6530ce144762f88648a237073484e5119894a134282cc6590d013c6e82c86c291933c6c46451178caa1b0a88ac6eb01220bd2889c435088e00aa888c19b1dba15327d7c0191f5d0126024809aa21f04141b1510d914e2332017c02f0105442e45b87310a954026804806aa21319443a488d4a20f42843194e21821638822d7c5af0edd207e40f910590ee1522881c4951cc944062fb84cea1ff106c34250fd8bda16a44a650fb8efa1fcc0cc50f98ca619ca87bc4950b8543d62d090f38a52152a878c5270b2e152a877c7791c1943b632982ab092a1b22875c5f90b8943a646e90e78f621c42872c2ab07721b14415c8bb1055233e46788dca1c723744548670a1c322ec362503f89ba40fa86fc2ab1c0f381c36250dd8ef2433286dc6110c8d1ece3d9854a9027204c46d50d99c1a152286bc7470ed2238c86ac8a5116e1cbc33950d38622081c13550d19e0e04ca867c30b04020a5c13550cd8556432e46f8827076943263bf90c784161d0a862c74304160f0a861c885112e18ca860c07b05fa1f2a85fc0eb0a4542f625584af0bd241b285dc307038e3cf285cc6290c0942de0e983bb030d42d607390b3839a0312858c0e7039e031272cc30905ce080c1624de5804e426473681249bc7378c6f2827d1cb1378e1488277051e378a857c4630055429e02f90a6a15b14e441650518be216a42989050a157194c33a44b5896a12cc6fc50a990e62302818d03108ad055e70081571bd1429e031858ca14b03a406d8dfea077136481d845ca1471a8413750a1913a23ca84fc0d109ae1f1a84ec313018903c607880f51bd51f1e02b87c6a137013c01550998cc61d0a84bc08905e90ace17e81fb05a20aca84ac1d101fa052a793c1b71e4e04e2849c1d30776424618983f0a10f0eec763434381ba025a19dc343016a0cea842c5f7012206c2840c3d3155941ee3288672a0ef149c2c9854aa0e317b42ab506f8f3a1db2836c5390bb904b607c8186824f04b400c8126a0d31fac44b48398f3e20e2833c68108361522830c7410d01417e2998eeea0bb14cc2ab46d98db21e2a82cc67120af229c46050538f3a1e2a7cec6e10e3d385e46e87b10e2d383643b88f29c17179c29985589b83083c1b149a38be6268621e855c933b21c445286710e6a15224ccc5330ab9264611d8362930b17a4048817f035d1b1e46f88b90d8d25fe298855a92eb08d41b1496b8f423e724b3c8dd11761b224a6c5310ab124ee45c8810926316cc2ab4925857a0f0a488c5f90bb920a6439882891a717a425285da90cb1974340485d912e18c2416c17f0bb9204e439854a8d9b1fcc3be46cb908a21a22e5c6cb079e25341af85cb0d960f4449d83d3124a1b344b58091079e25343cc89a10f2e268c03b807b047608b44cc89310d620c9c70d82e71c391b362e586cb079e25341e8893b0f3226843cb89a30f36264427d905f10c6234c3668363047608b44cc89310d620c9c38b46cd8b961e6c4c886cb0f32))) (q (q (ReplayFast.packedGroup 6 0x36a46d58da51b5a36440e38037060e13840648082805f36cc6d78da91b4a364426d80cb038e0c1c01741f18bb205a42f4849f094201fc17484c50986023c04482eb03e21dfc4c982b7062a44ea562cbeb18562a548d091b5185907c60b482a9091e1e2c3a2875113260adc56281f1237236d465941f182d2264c3a282a9079e07c40888db5155d07c68db8da7017e04b40f88da09b4f46dc16680c5004a07240958da19b4236a41fb8da6958b2fac6158a95234246cc61642b7856e060c06249939326251448e89710eea43ea175c2eb00fe36c48d7868902d20aa42478be90e9a46e4562877520f246e45609073196946e61e483d715592b161e78cb9158a41ce1a3907320b546de18990b703a6007c06251b18e9a46c465c4be998162a3c5f48c0f234246d63a491b38ca60f344b351af8552123c0c282b9005625dc48d894307ae1d348d6868912e536c617586891b61465e4fe838f13cd36c63a5807f02d20aa42479197235e061407c818103e236c28d8c3c91b6946be3a581690552123c09591ab030e07246d8c3cf1b6236d45598ab1235b1dd483cc65312cd36d63bc90789b63044487d8db51b6218b46d151ab8e9605a4154848f056e060c06281f123561dd487d89210ca60f3c4b351ab924e04440f18da321f546a61cc8aec93370e644cd50fb8e960f5c08890faa32f17648cb8025030a3dea8d3c6c90e6e194c1dc8beca34b11bc24151a397da0f3454b51a18ef21dd45f8519f8b3e164c60f519d92ae466e1c7894095170f4c1e38a8aa33307240f85197a16e1d2c3ca82a9091e43240158919129e0f4c363c7750d8d46565f883cd1535464e54f83cd17e946462cf85a113f9215e0688856927b17c449e504189ba41027e8c2331fa13c3e0df8f0e8f9306fc3e44f8581ee3e1289ec4ef2279269606889a4906709f44194429880610a285dc059217542e626d90b8a077034481d5045860a41127afc3071ebd3c0617f8f009dcf0f3477350c18dbe43024c4c1c113110ab61d182aca23317a488c50b58ea6448280cc1c520310c3618690b4a1b71e6c86d464b8386192a7ccc7a11f313f063718fc085630c1415848f181aa23c2476c05b11d924c62f68930a30b17ac8c2517d8bce45f2626c5f7189946260e58144a15b1a9483d50a38632428a3cfc5eb21591dce3cf8772a0d70f2483545af8f3e16ba2eac1d50ba93b363688ecc9d0b0c447425181a302462404b518f895a12ac299918d881215728c5c073090d20b625684ab0052105441682caa313006c00e82c7018612aa8c3c7350b9146160bf85dea30705fc1e1506b80f201ec8355181816a02dc1638029095545fe1638313077d45f60bf9144a2f7043487851798f021dba8bbc5ab0aad45d6354821520f545ce185826c80d301a4000800d20612f2e5e58258a2e3196c36d8682a2df0c74152516d829e33f28b5cf071ecd3be614b8ef8a2d3100422d516789de0c54369870a8f4b2f2c3d2427383f209cc12a51658a7218642c351638c3241b28b0c79b0f2942061e39080a2bf1ac43558cdaa2bb0e8c1cc89e8a2b71ac43558d7ca2b3108485551578bda15628aac0eb01ce19128a9c0dd05da0cfa8a8c3c305ce3af28a7cd39084234328a6c62f0a051f5605680ab04aa1f5409c514b83f20c1c12a502f81b240ba8a4c03f1d3d29f653e8a83084229fa8a3c2030489451629985dca287075409651418cca00aa89fc59f21ad44f636990bc9d8b081c762513ba18e1d0c36a82cc885700ec337842aa2730ce43728340a26f039c0f681f306720d04898c5f1225b1e844c050cd840209ba860c2bd05e53a6e18080d70e1e3a6a850c5970b3616746985093879e0d1446a507f8bee06c281ec5290a9118fe85086368c7b18f431f878aa0673d6c40790c0a0030d948494fd78a861d0a7bcc56f0269260e85389829e9f17d44a64f4786e62362710c2ab1cd1375e031805f0e82163a6e9c1ff05911ff618187fc9b0f09d48004d65864a26a24c0c6e50f1524e64c083251271355e0bf83be83cf079c7b54d538cb21a0a692c7410b15342e3aa8e8e99fb0c1c7c34ce98be62532667c1b71bd133163e88132989b1bac04884d29797004c002903c95d71b84340492f80be01744974ad18a4e1522565c40120652aee0ac8dd6925f2424497815b156b05446e9492f80be242402e892d9bae05346ea490982be05740aa8e1e920709743ea813a873717ac3c5439180c2017c1f38380870f08ec1af438587360e1c481838512110e1e1c3839112590e6e485892f07362502554c6590d45225643d8894942307e442588510ff23c0c448821f04b20e2435d49a58f76213c7bc8456933f0bfc164483382aa20ca3d2c7a504ad26363a0820c91ef0efc166485789fe125e47b886a8853135c25984970852211c42b498b937a0e644d649898b7e05ca4b6c1bd01ea04ea495c0db033e024a489c53b0e5b105c3a146418bae3a62249c0ff0b06052a248c1c302750abe2f4849f0c2d0ab61cf83971619043e3ab875b0e8e1e6c5658ffd0c220c6c08782ad055e31341f7816c884735043a142af95961d6c7fe83e702d50ab62f785f10bca0ab41f38d531552317c64183d322610ab66728cab199e2ad437f913119d1043e1e3810e82db16b432190a71ce9043e5658ffd063618443cd8757021e0ab44cf8d870e06) (ReplayFast.packedGroup 6 0x2f825eec38f17b92f961c78be4a10317ec883507d882a1d0a839c3e712cd00de00b8036a0d31ac4389478787a62a7a01bc0370efe36aa01bc79507d613bc2579069082a105c20480890e861e1c01b5069895e008c84e50538d9a066a7e2c6510d4a438a793c2310d113c8e706854c9d2319544904e7d81d60d02715c2a505ce0a8a714c3071065389e3a789129c4b1d3c6d5c4ef1b55388e75387429c3f14f43a14dd58a52413476d854880a7194c02986709b6b03dc1bf4dad8a7a04fc2c74dab895e1cb620a872c9b530e0c6364da787d61b1a6d1c38318f5330e1cc8a5c996b1d3c8294985a0f241ca48dc7a10c91220e441908a8d8f1e643ca40178942127c2f4801701221b1c661817d130a246a5f4c313226a42724c2c98501222fa41018f7a923712842f480910d8e330c0bc817d196a0be410182cd123602d402581f3210932d6250849f0bd202443638cc302f205f465a4be985f20c24166908f17d1330e0d785dd0a82330c17c82030096246a661c309059a006c0944cb5930a0c2479182cd01ce2fa600d81292109261601080bb05991b1e04885e9093e12840bf82b9130a1e7c0d685dd01f6462474883bf0d8e01841bf8797233a0e6455fc38312c91db67e283fc8d8f00ac186804b05f1014e82b86c8802f005c3b685e90bba1d042a08abf00a62fa43a690810552123c3634be9a10232e45f4879709852fa63bc874d05521e541ed8cb480a71284154848f00a62fa23b6c01719861db266ac2030d0d330e661848f05520f3c54e4cc3957e2a2c24782a915392fc62ee873f0f152a763a586c68edb005c55f85e90bba41b43b64053856e014c48dc2cd017600aa3b6cbf10bd21db41e7916107b61d2c15483991236368c675491b8f36143c2dc86428edb1db43cb83cf153a246c66181112351330e3a583991b5241da3b6c2a90f2a0f6c1e7874b1986369c0888cd5073241dc3b68da9a1de33aa66acda319a9369e6d18ab299871d2c6618da38ef232d61a390ca97e7080c3414bf18a821d0439f8bf10f3639f25f8cc1b232a253c8d0874b094230b42c98beb0f321e5c61f875917e20adc01580538406014a5f8cc3d186622dc35890c897d717a43c54ac58a321c7a55fc5e90bba1cfc1df878f0f152a761cc8d5893270e644c1c383192d25ce1cc89678706327a4a2c3d31539144e61a838f17bd0ade226823d0d0d020e288843f090d005e041801683e30e644d340838f36020a034c7470e96304a017c1c90189005e0b4849f03e201a400b802f204e36a47ab91b7056e1e5c289491d873234c2289c39907060de464742b7891e0aa45f58a952342302461683cd0e961df4490882f0e6e0ee2017c49f094200bc15b89450f2e0e644ca42b7857206142f482b70056113426940378a26134a017c2a9091e1e5c017891b079e00da48dc3991af100be6158a95185a1d2432983d31241005e03485e9002e41f40174053887e1a1a017c48f005d00de01b83991ae500de3a691ac805f0aa40b48ac5006e00bc3a68db519a900de1e483d7155d00be3a691ad1b6a334a00bc0690bd20aa4247878b0e8a1d4400b8c091a522afc8348d2c802f0eec034849f09620b3c01784c1196a05a400b805300ba01840318945123a264c6d38111006d00be15c83bb030a01a40f885e9094212c416784d3005e110401542eb80ae3c9a017c169002e014c02e8061128a24744c98da7022200ba034c1f101060bac260891b00d124863ba89669237144482c9166870b078c31f406980d2127c6d491b705d6123c1c244c3873234f21c2cdab1b4e05a4154851112e63d5c6d4902702d20aa41c284c3079e1d2c0b482a9235a38a4088877502d21b3417444c389860f241eb8ab289871d2c0b484c3022205a4261919903c60ba43f98da30ef90e163a584f723420e143cb891b232624848d186530d621b2445f88cb0e21248654e83cd17e5246e3be88dd105e22ec8d34385a3421d2c5f891950efa20bc1dc834d06f22f8a15bc2b9030a0adc01580eb047a0be2034c06907760bac260849f0a260adc030805f0d1208c41bc838480d30bac24f82a9091e01a448d8cb48197415c339406985d6032c1dd84f7093e0aa42478513056e005c6d38069235503262c8859f0b26260a034c06300c2017c02e80530e9605a48cc8919124204440f18dad1c3e38ac7118e251c4e37542d08593038a0c1c27080c900d1032e175849f0552123c0658cb58a260ada065c74b1232032a4b9cbe90e9a46e48d891ad1b6a32d2175c2eb12e5432647187689c5336d455849738bb243247bd42eb8bd2134c25082a9030a0ae44b985e909a610fc175492787a62a5a175c74b057206142f484d3083605a425082a9091e11046d3802b0162466448c80cb1242044417581e31c5618a47144921924246b44935079879e0f4c54750739816303c4bbc749235925ce247843f088200ac48dc94312ee246c4b9874d20d30f5c8d64db387a62a6a175c11105d524661e783d31231032e4a491ad129d020e0418da9019536b60888dac9b632a7c6d7c38f151126b60f289ac9b5b078c31b9069032936ae00d8019059a02fc0c34da9816a02cc1668025030d369e07c812a9b4b30fc6d0c38f17c5032e24f80ca9b23166451844c39b6a2aca175c54f10f21fcc174c1e30329032e8db879481070eec3ca40379b66)) (q (ReplayFast.packedGroup 6 0x90c247894f0f3247848378972929f1e648f08ebf07ae1d2c494899284871e648f086f7093e47b44a7879507d20fac0628519042b30dc5f18b6718661c7c19b8243161245cc10a86a904a2393a8f6c3d30e9617a43cc8bf10dee123c49351eb866e1c7a493c929124d476e0f2863e862717a4412849f02fe460c2ee87411d7a0efc3438313098a113416381ad2356008488d40838bd210fc041868902fe3af2811c74b23b631ca041c43f0a22134c3d7808300c6408a8f4c5390b0d408e3a8843f09a61a043448741008e408a8f3c0bf03d943663a590d89b631d2c6d888f2a3cb01fc17251c9866e03125f8c17f17e124ee32990ab0836134c38f807f063a1b0c49d82e4a357021c8d551ad87062df28bdc07f033536c643b917a865f0cdc19780c498b33b141bd485f83c6077c4f9473380a6217c3cc8e7f0e6641e48f08c591b521d342478db1212f1d344944db18eea1bdc24790971a653166029885f1cfe1ccc83c848f181e302c568c74912511cce029885f0f3247843998ad118b22a9e1c18aa698b3123c42f86f7079e36c43ba874b212e2b72568c74b10be123c53b8a9b152e0f44494485f8bd6460c37d882c8e671e648f0805310be2b4408883d7091e31648d6838316fa020439951ad8706317262cc38319252b46029885f0f32478424783990eea0f5c3a5877d0fe624a408883d715a23164040819b03c60e0c64b8c8721cb16e47714c5987062de2568c38318b1217e37b8799091e43946008b67186630dc21080810ca212fc42f88a710e619c43538c3f1dc216c42c88ad11835439624783d303221d2c37b8db1124f1dd46188927212f19548724e7fa34e13bc255482388421d2c47988db235a218c45384bf05b24562399c74b042e108441184bf06ba218439988dc9b631d2c4944daf8b2a167c6a24979871e2d5248ec8a722b11cfe76686a28987020473f82e2865b2474604405380a60cb42618cb4865b0cb43cc91e10782261c60943c187322f5a196c0530f320ef48f0832d23923692196d09700a61cfc1968799077a0fac6d783c123c236c41cc89789b5f179437d84ab0046031419a852105ea412448d43c180a6425c3cc91e10dee123c1e087510f16130e2e883c28783130c1cc83c117c30e0c64744c387a61dd43a58daf0986167c45b838f11c62f7c5f091e38d4e448a839c4e30c853a4613286a2865b02d4061832d09560bd400e809498570e6461644c38eea1d2c61584c317f50f063ba874b07a6078c6d7877d022220fc3f982e9033605a403f83c105ea0f6c54e4daf8eea1d2c61a8c05098723cc46e842110c622a425f84c321552a7618e83fc8e6f21dc2a744c3841e01fc17b4423882e19aa029c2a9212e1cfc24780530ea21e6437b84230f16174439b84c320f23a4239bc3bf0e6e2a748398c3e953b1e648f08737130b0e646d047378e961bdc154848f1b5e2a7439b8984a3bf0e0c6304a9d8f0e2a726d7c79923c2477c1cc8daea3bf0aa424783d3153947761c78bd48987130c6074e91a3ba1d341cc8e911a7147760348e91181940be153902f05f1261657483cf1d211cde3a583d70e6d20962a081850bb9173e27184aa80a70aa484b873f091e1e6437b91e10846014c1e786f700a6173c4bb89729047208c41288770efa1cc42a645cf8dee014c8ee896080a726148ea85cf1b66249c8cc86a707a6014a2e7c74b23be25dc6d044238e9e32d42e78422a3c30f9c3ca51df98663a4461851dd8e9a3a441cc8d809c1b38342a751db8a4e204a8ecc42115a1014e5468a970842014a8ebc40f09d612aa8eacc350f0e25dc61f51d38906010c245473f8bd605fc2ee83c30e7e150420a82b90f1612ac3d080b701823ad404589f8a12f005c8c181f093370e0c1cc8c70930f0e0c638497987062aaa4a8c383190907c66d38017078607c40c480270df612ba3a2c3c3077a074c0c441f1802e07c4250849f078606140c1874500ba018c0414745866a1d1411482f292931dd432988839d6219ca3a2c3350056023c17a41f18bd232d424f8017091e369c3cc86c707d21e2c3a28883123207c4494899b129124a63ba865321c9220e19a9097018901de03c8077130e254449489791b66220c82651d183c6077c52a4c8b871e322a8c9c1170055418e88b90632325473e3278680a39b229c85551cb871e32028e4c39920e5471e1d18a60a38b12bc27184d2a31b00ac091918ca3870e5c53249bb83c626ea6d9c3cf1b6525861cc8d82889717cc2258960a3832304453911ea37f1d1c3a48c34a03b407432349a18be646fc07c89a083e307c44a751bf8be610f4091855ca37b044476d51bb804a009c16680c3095d2176442885ca37322ec82a51b78a4e22f28dac38f19392a2e0118a8aa3670e5c53651b18a7600aa5ebc38f17ad46be1c78bdaa35704a40d74a8b817a12ba4fcc1f303591c961d189f8806f0f3c5454017802e00dc392519d8a9a461e43b88aa8e4b13bc18a919c8e47461c39187250d9246a689785c8a30f237c4908ed9230d469e20b91a388121a025f9c20b17e546761668029095d46661e98a98a32b0f3c3c351938d56448a8c4c7410b0d44ee21f9058a26b08c434150fb86fa43be0e880fd03111cde3ba811111b6248441088730c9e1cd439b835d0a9a083c20d86869db7399476d9076a1970e0c650508b871e) (q (ReplayFast.packedGroup 6 0x47be529859b1a8547b601591eb82f6246a4d0c73702f61cdc4d081770289427e03e909ea3b73afc8ba91d587320e0c1cb8a1286971b9c2fa834b0ab947160d581af01b607ca8d3c4fb234d46fe3bb87751ad546f66428c7b18c2327c8d6c5fb1d19469e24a8f50a3331b9c3405193a38a13428c6cebf14b945fe0bf8da722ef1e441df49a187ce26841c0517587ce316289dc3e7220b0ef484bcecd0e8539fe1f383bd062a39fa83ec8df1db239e273fc795077a1e0410a434b869639fc268434b8dce0d2a7f0c7510dc23f82830c4090955416e3a8865f0e85415e29885f522ed415629891769ea317ec42e8e649cff06847174cb58dc232d2727c5f50e82197c32e91930ab938be75e86889c4f05a415487229c4b1b9c89d4da78ea21b9c7474da582d21722460c3db118135c603f81ae961307740d547ed82d21cde1f383be8b6f0f9c1de44bf8eee38ba225c4d30f5e121a224c88710fa3b221ffc6e720c10d2e1a5868086bb0894736434b8be611242ae86e71516197c20b891b095e03e406084e3089606221a4c1430b1d065e58480170bce065c3d085330bba060c412917d07fe1b8c25f4197802e1d4c39b81970b6e005a0cbc197069230fc3cc91e11b410d2600b917d032e36cc1a585e70ea61e648f0834913021bdc2f385330bba05a41cc8d831a1e2bb46bc8bd11b12327c10b88630ca20d141ae87ec8f3b1b843444197802e065c3ce8eea8b6f14cc2db4d618052246a6a6c39714a5316662c83bc99ab19943a14197832e2c26584905493cf0e3c1d189e698670e8c4fb4b09802e2a9e3a986e30be63f824d0cec50779266e1e88b6492c30f445b0492b87a2476a225c5f3089600ac20484d30342157248dd17f07852086740876887af1d1c7a8435d9042229c1ae83d70ce9218e040905a8a27197c112868286970d2c00b4197802e065c1a5c5330bce45f41a585dc832f065c1a4c6e11cfd066632f82290d05065e00b85330bce45f441285dd0306144c1a48199032e0f3c24790968e9f0e0c5c04513802e45f41a485330bce20942ee81830332065c1e7848f0e9a1dd446f88b90dee445c6c0419782d21dd424791bf16d61e1c28981970dc61e8425fc515097e246a0cbca9f186a46fc3ba8c2f11b623cc8ea81e3114e1fc40ca8197020a0b642ae841b2155144e54f816907fe3014617808111e61fc482d44bf83da039c38f41998732066400b917d071e2a243cc91e083330d2400b917d0a66179c2ee8183104a06641a5c6e3087a2684288855d008a134a0ccc7870e8e05a43ba848f07fe23cc3f888630332416c494834a87ff0ffc2558029004600748c643ff816e138c0f6891a83332d845fd8081097e06641ebc41b020a15721a5cbfd01022d8a1a4c6e5002e179c3a98fe080a7179c299804f0096157200bc01700a6389210accd5058d01de2958ba0802f01dc00b879923c2266a095c33305f101de00b8c130f3247845eb401780a6144c1a5879923c21bdc0298a8b1a0a123c495874f0f2a1bec1eb83e907d612bc25680c51c4e00a4013801d07fe102437180171d1e01dc28c8249025636cc10a896116121ddc5538111069246b2584c383190125866b08d711a9a46f456f492b80a61bdc3cc91e1069636943a589611256362464f8d6b0ca21d7c3bb8529212524ae1a5879923c226121ebc0530df612b43718c328697014c1eb834b0f32415c37185ef002e246c277892a94ef447c4c9d105115525ce29489278a4e350a460c1dd07f9144e3708e4e87af0f5c37080531c9d0f5e3cc91e10dee123c82b86e3002e144c3a78e8f11820f3c3a589290eea1d2c4b983d711be22e436183830caa3242460c6f70e96123c493878787a60f4453b45138a261e648f0874b091e2c244c9451380a6415c2898653002e1b8c37b874b1516123c27784af0052102437e89290d860b1c1e988c1077a23941f580c50a323ba43c38a950b3e369a774c5f71dd1369e3c391e32331005e37180531516005c6d386fb0669144e3cc91e10a25415e02990558df612b2821c4211ba93df65ee8c2e99ab197c66a4be9884243621a5c4e3069524ae54584af2086007406d892b01260f0c1df81e917d138ce1d189f09c6305a415483c29c5f14a486c4e2d88422672581c26506f51e9e1ea8b028e730d5c46a41f187a223ca00bc1f1002e44521a5c51509590d263a5821711b638c47178e2d1c66208443984db00b6109c1ae873906960d242a587a70aca212c7f24c3389de30cc2564e4fa34e13bc257419b8102066a6d4c59f190d30ce2f78cb49607085c4a44943871e2dc249dc56f1c05014e49d8052905b1e248c184ef105924ee3c286e30e6f1bec2558d4120f91cce15490548487224442840838e6e22aa029c0530e6617a441280830e661e644a1824323c2014c6d485e90f322a6c5f890790dfa478424f8383091e2dc4634895b1efa24ea54dc3eb0f2924ee32982170d86415c49d494384861ccc2f486fd0dee209424f8053091e2d6c6078c0d0caa1b0c46088a71286020c60549438f321bdc606894322ea2c0c3ca83eb018a14648f542438e6617a441280530106090a4a7c3991555090e39985e90f322fc48f080530486253c5538a9a929f17a43cc8bf123c2123c4a789730e962c261e7892892e70e0c552494f94ee0f4454b874b091e24a2121c73300a6) (ReplayFast.packedGroup 6 0x2d4c20d9212889314a43cb9175145a2e744f18b7f092a16c42248bb6945b42243cb85290e9616c47708591167228b42fd8a48967314a43a58cf9073e2ce41e891ac99f31ddc8338cf8889317ec2244ef1891e3bc2696cd2d178614a41e8874711b648242d18a58a4430f4446d4887a412221a90ac7512429487e1e8920aa43b21dc8fa521b897a269c21c521989f624aa90bcb31073e28ea90ac7430a4a14f429d854b1d26443a746c74b09f62c8e2d0892a944b2c8c1cf8a24967f0c9438a88cb07a222da528cb3f073e294242ec85d0b85288e1cf8a22945b28b474689e2a42708d434252118a761d0a907c1a306c12bee1d08afa88731b9c775817b20b202ec340868308723a4a905c8db241321cc8fa520382d245fa8face2f0a95460619288cea2ff3af41af510b9db21712833c3d10bf607948834e8d87a23a3282cc11b047e0d8a717c10506c1368e1a98c0e889311247324c0f9d7e02e25fdc52b0bf63b225ebc8910d752c0619287129517106c86c4961888e1a12444c6e7087e38ba05cc34b017212f42f5817f111225840348a8b180a304c6178b6b187e310427d877522c6467c1e88be095170d2c25e817f017222244b08069151617ac58091630e6e2f5c2cf8bfb0bf236843ba8be523ba13ec5f0863123ea225c29388710a961524082841b01b606bc023868497f705fc2f585df105a3baa580c4bd02fe480c4b0c0b9097a05fc1a5888907320f3c4b085eb0e9a458c39b89872196477c27d8b010eea2f842c98da297c322dc44b817f0bd618fc31881dd0bf206b41e191810bbd2c0625e817f07321cdc4b34a318c62225c438910a92c30e6425e817f17c122260bf8e2690c313b425547cf820a06aa25eca31097a30a41c7917517b512f61a58a31097a304c05c8c05185e30940348c3f092a2dac1e888f311ba222c3d8904d02d2389c6078c40897b02e4518834b00d22584612834b0f9e2fec294859f241212549058b01110e2224445888510e6218447988970a9640f48fe8105083613ec83184bd0c6e266c03f81dd20b21e240d84b01984a1254905859f209a39940b48a8b0e6e2f94831908b160247d423586a31d8a0f0a580c52911e612fc43b841b1602152c8338685046e04148bf520b8b3e482c443888910e622ec81e841b15d6193c361520b8dc241340b48eeaa413167c904838f1cfe2f525fdcbf716b60f4447988df11ba222c45c87b117f63044607c4fb064a1c525fdc4951c4e05a473c87350d851f3e1a58c0f23f2167c1c78e7f17c5044e3e7811292c30d2c6048529184a2584479888b17f605a4901c73717b947de08690f49c4f1b847754a3181720e64518917512a128c61e791bf0e9a23cc4458e270a52480c9058a310b4247dc906c73702d239e4517520b9af2168453652039c4e14a43a691bf11e621dc2a5810d1cfe47de1c18a1294631d341a591bf11e6222c518816917c31cdc5f04e278696389c4c351f38cb21a1273fc7770e6e05a447984bf1116106c8be85f91cfd476e2fc8794a34f1b846a9519788d61a8a8bfc78901b545f629485c4946334045188d5f1cf235e206dc1ab035e036c04b4e27a37e349c69e8baf19ee0f5424a87371c4e16da8bbc5291cf1416e3bb87751ab93df639590d89dd72a2c75e86829c9f1d4432c874290cb08dc34440bb8cbe19748f640b9817202ec3cfc6190f3d02ee373843f10ca369c05c808d01761a046ebc65f077a47b43c88dd69ac30f3c1e88b6a96030e3c1d08b009a471ddc3ba8d22889b1d6c3ab8c6a811b17dc373801d011a11348c94a8b8cbe246a518cd5f0a5234c21cac39513a50c4e8ea91968173369c1a580b902fe45dc3738313230902e621f80b8925f149c86c490d804a150c82d42bf8042083415f80c48713480c8f640b98dce0d2c05c88651462255c1c8919a825303a477440b98bee1b9c1a58865232628c40468087003e02e454583910712132427b8129238a07cc0b4892f121a245c48785991ac10e264ca838912bd28c62fb86e72326393c046905b23d9005e00b8fb0842b28c47ae8a328177085405d82bf23d9393e3a085430d0e05ec75e434b88860d2c3cb8eea9ac33d742fd885c86bb13bc256434ba3f617d41a5853322fa05fc30e85e122fe3584255434b8bea41541a591750bea3f848ed91f306ba3df48d385f51fc245d48ed920517ca17d42ae811d022e3f843a891f70d5602f47278c330d0a3abc015846508321c1c25651f7984a1da41eb88e323f222148fa91f71cca1254904c3d116b147de1e88b5ea3eb0f445ae51f3874a30bc60f859b13f90d762fa8fe123b60d2c8ba8f7d06ba469e61f8c29188230148d38c1e86bb1d04292920523e602f434291f706ba1adc8fa51f38e8e30943b488e3240247ca903c6550d8930963bb8775184948163ad875917b10ffe4fe838d17cd0d2e1ff834aa3f7047c1b051f987a22d9a05ec05d00c602c405e91f89c9f197c32e86591c9e3ad4237805d23f5480e05d82c6a4031a140b48ebca3ff0e8c4f943a5874a27cc2ce8c14a3fb0f445b4435d86ba27ea1d2c5a50b3227ba1aec3a506b92fee6108bfb1cf230b28fdc0b123f3148c24351f7844a08dc73651f5874626fa4a9d1c5077e07340d5435d961608dc585895306b930e635b86af187147ce44288b707a22d9c5ac8e7916bd47c64f2859b1771))))) (q (q (q (ReplayFast.packedGroup 6 0x288e01291ea93b32eec5cc89d91749278e1e8838d02c6056c8118c6693b32ecc4ef85970e29273e45390ac917b0f444ef4345868a1d8445e49c7868a1d848db49c587a22d8a411c495104526562cd90c31cc9263e0828dc092f7012c7d242db8b421c52065c6530e260b4c16d80cb12c524ae247832507a21d243be881705ca01fc46e88a92156106c4958b3e91930c941fe88c912e31e5c46149699d163d724b1c6530d89257e49b90f892b7431448d49398eea3ac488f4937902e22b2497c0c9090524ae27b84ca923b237432990e084a3094434c490d9eba222c05d461d8c3a127c2ef490787a22ef2282c5051f052286826889ba25e1b0a44ac0631f3d22260148542910f0fa418a83bc8977125425d483d923a236a3cbc20f06bd1cce2fd83d1220d1c5624a8421207a375443a816911761ccc1e145719172445a25ec421125d0e463b088d48173246c1e1802501710e2676c88a286971c7c75d84868193403423740b98052150c863408d8696368c046817f072202e48bf8c0881730e440468da306960e2405c85eb196a30443a887971b4e1e2c06485f9097a2fdc27d8b5b064a18c444d87b10e290e461c480b9097a0e4404685eb071202e46d18c2d16c21d2c0bf875122c61e5c60a8da70f16149c064861f017621dc2a5810523890e46046817f1112368c1c8838916ce02342f580b9196a30f43a5817f0ea2300439b91630f2e13ec5f191f918361e2c3b083250b26149c06485f9146218c40828899114206ac43e883f03ba15c41b583fc872302340bf8889071202e40468da3072212f62c88ee0872317ac65a817f0ea21cdc8b187970f1603242fc839116aa2d645b48b5d09f6149c318889910fa3b244ea43918eea1d2c2f5817f07a202ec5f0910710ee07740d5810520ee307427d8bf8871302340f8c17f22fd03262f5817f105a177a05dc77503e10236064808d0176369c3cb921a819302340648391071e258a046c08d0176369c3cb84bd06960e2221cc7b110790e266d38797071225f421c438988720e441c7895a811b02ec6d38797097a02346d387970872263c1c8838f12b90d763a588f310ee0f5c39591f4811b023405d8da70f2e03244ca8391071e257a064c0bb1b4e1e5c21c84bc811b023405d8da70f2e12f421c893f07220e3c49b40bd8a52221c7ae408d8176369c3cb84bd0eea369c3cb86e7011a10e47758021004605a41c483bd0f2203241e88021011a008c1c4874b1b4e17dc7f086e7097e237c3be841b1db2205c340868923263d746eb820f00fe24e417240bb981e02ec7f0920f1c4d02ee607835d20b602f41a580bb1a5a357205dc35d20b602f43a39059069622544b88ba51a3e33c405d83d1092a0e8446f8b2f117208d488b83631a5604543429113086a09848cb890c912b0d7405e88950742422459d489586ba02f444a83a121122c9244ad089017a0d7457d905b0e8e16c242ec53b1d2516c61e888df1db2480c8bb4449871e32321aec0bd0e8e0d2c22485b106ba348c5d5889519e50d761ae83a121122cf21aec35d0742422457f435d8a521ddc2cf835c8b631d1c1a58d691a762f3c2cf83d1071e39fc64e4449817a1d1c1a5877510ba16c42248ba319de225627d8b3e88931d1c82c859f089225a45cb80bb07a20e3c4798c5510ee48544d04449a11211241d08af8889313ec192874708920f4470b86b7138d16c642e80bd069616c444a83a121122c7a44ac34b21123bcc27d87750e8e2cfa2d8c85d017a16c444a83a121122bca44ac4950b3e13ec7a883a320b21d4448389dd0176225242ec0bd10ba0e3c8ba8c8290bb1dd405e874720b20d2c3a8885d19ea25ec73780bb11be3b643a185251cf205a439b8c6f072628f242ec0bd0b620e8c4f145b1817a167c294877506bb1d1c90f40bd817a42248ba835d13920e2c504435da11245d41cf838d161d02f605e835d22ea4224640838b16790d763ba80bd069642241ae8b2d073e28ca1aed089144a42248ba835d138e0e2c503435da11245d41ae8b7507162be21aed0891d1a294205ec0bd06b911263a58b2286bb0d2c8ba908906ba485c22484fb164e0e7c51544498892283c1c589ce889311245be838b15fd11262d0874b0eee24aa1aeca6b073e2d4205ec34b089202f42d88b9306ba422424a89db06762bd40f283271c8e28b407481f30182148a2d8c0bd069616c48ba908914060e2c4e245b1817a11241a585b121120e7c59a45b186ba422419d83251dc216442d88a23163d16c63bb849509f6373449540bd8892217405e89e50f2e276424a84fb1dc216c42c88f5113b902f642e84491d7e02f451748c987b60aa41de40bd892a1d2c3bb905907a2232446f841b1db202f48bb80bb2401217622490590b42217457b8b9f127e079424a84fb017618dc7a88897177221c490a4af78b4241641cf8af7165225bc1e88235017643fc25f4af78b421d2c59c48959d2a1d0a42ec5a10f2e45d41ae908916422174579849509f63d442d88af690bb0cec3cb85a10a523b842d8885d16de2e540f285fb1d922254319485d8f2e125427d885d0bf21e5419381e507d628b47448e46964342243cb85a10e961ddc2d8839f1672419c5904b398eee4862516c49509f6397a224c34b089245d48448c6f07162cca224d059089226a45e98a6f01760f441cf85a1097e) (ReplayFast.packedGroup 6 0x259e3a4879f237e0f4446e8815104628cc10b88c3055216dc4a885f712cd28ce1e888230ca60c943a48529180a0db41b38c5917cd0db62fb83250e920f44479888b11ba205446d8873116e232c29481dd1466152c515810514a239aa1b3c8b710760ff41b3836d11a9259e1e8892886bb3afc3cf82d718b20d723a7cebf017a1f3c16b83e712ce1d3c5b5496787ce3afc05e879f0f9e0b5c1ae896707ce1e7c1ed83eb07d22bcc3a483d1237e236c57b88a70ca6208c4a885f70dc62be43d3893912ae106c28280171dd218840624af98dc62be410b83830cea259420d85050df63ba40624af98f32255c37b8c3b0d522c347e086fb23912bde8658c4095e746fc1ae8af312cf259c61f4af38a521d241e88325017622dc46e882310ee222c41d881507fa07744a885f71466152c51581051c2e29460d5862d14d528ce3178b3e9457152c2a481050cde479483f4951a3be30121aec95118510b5e16b835d13b30ef41af82031d950d761f3835d13c61e7c1f38a2b0b3e27643538a330e2a29445ce86f7173529ae0b4917c94a30f9c3aa82db14830e3c5bf4a338f3e25c2515c3e70f3e1ac44ec89e3871e2df24ecc59f12e214a41af820f21f248744554971871e2dd21aec3e70b3e1d543cf835d12e20f448e584bf071e46d421082db18b925c61ae83e70b3e1d543cf87490eea0f4405d838f11b621dc39f89419142247629492089143320c16d8c548e7f108441e898f0a9d0d762cf86b107a20d743938797227d0b5e3aa879f1d7e0b5c1df83bd02d224745e88bc10ca61cfc5e982db14562e7a39fc2a917a225044658ec50e7e2f443298bc1055205a43aa8dab062a22844b48711058e125420d84f704062e7c1b185f70342132a39fc6a5179a11ac39f491d85ae0ef415483bf02d23afc3cf91bf0e9225c448e8d6b1b1a0f44294879911e61e5444590ea923b1d241e8891c92e31e7c8df83bd05521d241e888dd102a25c216bcebf05ae279416b8ebf07ce0e345c042d79d7e0f9c3cf91bf0eaa1d2416b8c9f190a0f4441188b711ba318441d881505b6328446481e514250b5e16b89c681971d2406588b711be252446588b90e260b444b149c7871a29b216bc2d707a21d541c6835f041e29bc41e82db145d261e6b682db19fd0b5e3cf91bf0e920f4459f838d09f60d7c1b08a2f041e3af40d189288197032c46588a5117e43e416b896292d347044b147cf8f9e22f68ba88bc928322fc4b1490d85fa40ca45ec38f14611f3e75f8761a2ea0cb65288c7085b71e6449542bf85521b1205ec0bd057e3afc19682db073245d475f80bd057e0cb45ee82db9d7e35e46a48c2f05b645d464742db8a4e194c3ba87490ec2424a15fc7cf073202f416d87cf22ea36844bc9205057e30942cf874907a202ec1c783d7111625045ed8bd90d62208c7ae8be523ba05a445e42bf873205fc39b859f1b4205fc39b877512f205fc39b83d1071e2f6429390d9057e10848ee47cf85b602f475f89690f9e24342c9838322ea31ea486cebf0f9e45d43a491bf079e23cc43b89510a52152c0828383237e31ec48691bd0bf605a42fb8b09220d1f3e8df874916d6307c614919f187e0f4405d85fb104621dc445910722fa301483b81dd02d217dc3e7496985b602f475f817f0e6e25a44b38ebf017a0b6c4b483cf02fe1cdc3a487750ca6236c4538987042e2ee44e38b80930f3afc0bf873705b602f48ac8383057e31824b4cb6b183e467c61f83d10a4e1dd486c8421057e301245eca230bee0f0c1df891b07d6006c8d586fb213920f63a48775107916c637d862485b73afc05e82db078345d41e042bf82fe17ac30e8a231d7a0f0c1df891b1d8a0fac00d820b23560afa16dc7491a3a2ebc69e8c1307a21dd416d816902fe25a469342db8e6e261a10ac7691d0243e205ec1f1017a1d5475f82150b621e6449582db20b61d244d08a0713c614a490488db07a227645e142db9af2357c5e282db1a0116c60f880bd042a16c44d08a0720b61d244f18529117a482a503c5a30b2a290245ec3a31179278e1c78c7c8e671da447188a510e243e44c7854a8b6307c405e905b0e923afc5e28d7b07a222dc46e883b102a232475f8bc51342278c52e4215817a3afc69883a3146902f60f887551d7e16c43cc892b017a085216dc3d1104502f64d087330b3e45fc0b4838f113202f463b8a0505b6314a44cc3a3140d1cce3a491bf0e6614a451985a103ca29ac2fd8633220e22641e8887d1d922e02535ccfb05b63562519ca2f14da292c2c987148e672f046a191ef19fe0f4425e421583e21d246918ebf13420854399492b8dc63a3a399ca3f1a3a349c5d781e521421cca2d8c1f112561d2475f89a10b6208542cf838f074628045038715141d0856691917f02d208541c98a6a8b631d248df8a3322fe05a4486838d145e29b452985b113c928ce68e8baf1a7e28fc67b90a1243124ae51981f11d7e26848bf81691256167c1c78af2925705a42fb874912562432579c3a3140e02f4502490d993e2e0463d890d190924ae8df838d06be0d845378a6d1496294c4f2820f020a24ac76d4a6b98ca318c636890d16e108564ed821507a23a2a519c9a11d7e28cc528c38f071a28fa519cc7114630e8c5014a2d82fe1d544ad4a2b892a2282411c775104524a63ba8749125624a2512c7971291)) (q (ReplayFast.packedGroup 6 0x7c4399888a9253289c1af47338e6645d4460c38f117b0e8c5074733a2ea22f404688c114820e3c5ba85290e661d6439f8b7291831dd48ba88bd09621d543a48a3307a20e3c4a088da8e671ac4399488b8dda3eea3f6c79b201d005e3f680169073106c241482d872e304a3f6c08d0e7f17c43cd861102ee28ac0b6460f957e255a24fc8770e7d0d1688588de85c71b8c04687a102fe0b8c010891a85c717c40bf8bf1077e0f0c767860b0c1e42720cec08d02fe246c7678021018a127c305918482ef0fac0bb83be817314540118613018a021c895407f915242b200bc01700fe0b8c05c8baf17a21c545cf40b980fe005c171897d0eee1d240ce865301720d4c1e788db068a1c544b38950868b25f43bb8d1d19ee0d1458487ed18e1067669e8d0f07a22fa205cc07f002e0b8c4be861d011a1e6c3a485f1105a1c54602896f0eaa02ec3c580b911161bb40b48177033920b64be8c1319ee1d541e88b0f01710b8e04685f110724394376419d8b8a17e4011407f802e18744878a4d237e349c6a184bd19fd008e3cd85f12119005e00b819d0eee3afc1e78023175e2ee46d889e480471ddc3a483cf11be3b6446e8815115225f430e808d0f36288c10b807f02d205dc2e285c90bf2123c8f0879507d2008c3c282e3157e141a171c5f1223a067c267402382ee17c416d80230e86193c33a841b105a269c49489a880ff187404683bf12360f0c76780b907d20fac01082a9213a1e1428382e300fe13bc75240778a5201da0cec0170c3a243c52691bf1a4e350c6d88a52802f067449f8777011a1e6c3a485f1121e304c61f8b6b12ae25f405d83d110ee222c45b84bf0a9620ec20d8105002e310419288c102d205dc82685c5091e17e44168a2b87d21e52460c3bf118206aa4bec5290a56347249fc08d0eaa0b6c4d087770c3a288c3a480b900461d0c327890f164e269c4be893f12ca359429483d101760d9c46e8a2510ee077440a8a2a964f02343aa8a230c3a02e4011910507d225743a18177164e47b4102835e964f3da420b882c92bb046c1b0490f8ee602320cec61d033a3afc614419d934218740ce895d071a243a4c3c6a5019506760468a230c3a1d543a4917f004612c43a1864f033a321452691bf1ad6261c6938bc11a8602ec19288dd0a4e21dc1b388150a9607740828a2b06c6083c4a4419d82ee023444383610a0e1e6c2f8819d0b721932011c1770a86008c7b48415110e20b63cd85f10a0e132c0cf8087223a184c06245078a2e141c062461d811a1e6c2f8817f0c1a0efc48d8a9b230a2fc41f48021105a3b3c30e80c4964b29542ce8d44964744bc73c4b218b3216945214b1f9b5e166468a4b0f82d22c222e3c6c3225e171a586c70f10312c263ba907c95ff0e5c52e4afb8e862be6331914095ef1b8c21e8fb094d7199413086a2945b3354015408d95f202324f3c3a313a902360468af714d6279c3a98a2c95f30e6457bd1751d7e29ac1ffd1d507fd2bce6a68c2894d747ec046494d8b562532528c3d1177129361e88bc0945b2684298913a944f088c119802a9307099433184650d4522661c7889892f33af4224c19d06c1005e3718511002e13242fc848f0b850b5e210808322b102f629d9098811b02f422482d7011a24761d18a5488930b5c05e8449011a45d43e7c38f16f1112616b808d017a11243e79175071e0e645ef47cf811a1f3c1c7917519251f3e2cf808d22ea1d1c3ba83d111b60e3c3e7891d18fd1f3e5168525241111261c7917518d10b5e05e8ebf011a34d40468ebf17920b5c61a83d51b061dd46b9874b11e621dc2248d6323ee2992224c17f0e6e260a16bc755011a3afc5e48d830eea35cc3a583d1017622dc46e8877111620ec40a82d71ac611241df816922ee45f468382db1b0a23243168b3e88930f9c1aecc97071a299216bc17f0f3e3af46a78363020a41da05ec35d05ae112405e839916c102f616b844906ba02f43cf905b1856194c3a4839912ce2f72224c2d708921f3c8ba8b768f9f0e3c1ae44498f9e0d7405e879f05ae416c3a48449077e05a41e889791aba14a447988b71116232c2e285f90f2a1e646bb86b1160125e632989789047194c3a48e0688930f9c3cf8c8b07a20f9c3aa8a3308920b6c51385a31045289e3a480bb10ee0f4439f838f18ad208e5268823144d28ce1e886b1144b1d24512495f8d62257c461435d817a1e7c16b905b06ba3afc6bc8653178a25e63a4897892cf259c2db4979877a259e15483d11c0d0db645c86c486bb0b5c75f83e7191e0e3452e42d7817a1f3c16b835d06da259c1cc838f18b22d524b3c3e7073225e21b6c7cf06ba02f416b836d07321e7c6128c590b3e0f443a488b711c6478c1c78be321161bdc5f2874f8d62032a1b6c7cf06ba02f416b879f07b60f9c1c183990b3e1d243bb83d1116e238c8f184bf08420e3c5ea908b06da1bdc5f2436d8e921ddc1e888b710760c941b683fc87070e648d7435d817a1f3c16b879f0e923afc8df835d16d62f041e788db10e647dc4f2435d8e9e3afc05e879f237e1f3c16b874906ba14a41e888db11e6229c439888b1466208c4b38a51042e47dc1c190ab083629ac39b920d14de05a42fb86e321d6005a535c95112ca2bdc2fb86e3002e14443cc86231dd23aaa528cc410f321e542fc8a6b077d28ce61f91f714d9) (ReplayFast.packedGroup 6 0x412c22c8c3d801a004c1644c2d894a411a615c5e50c1a1772614c0f7028d307618c826c9837075c0a4460b8c1641cc2ed4c118bf618ca607c04f1f4e0922600c4d70a012fe6027824897ef198c23686a297e71ac45f8c74921ae1ca43938882974b259c2c744178e8217742f0841710c1276e5d289df0b3e276a5f3cbaf178a16844f24ba58b4a168c5d243c1893e0f025f2c75521312f8e259871097c339b42ab4bdf894e176a5eec6a109112f6e1e688b692c7194c45488bb12c619ca5ecc04f12a51cfe30c873e97ab017c1df80fd00552f3e02a8f7097870d841204bbd853208041344bbb896610aa5dbc36f20092eae2708fe48f83039402e81db0f812e8e18880c4974313742028456973b06f409a4b9b838a3f4a5ccc6df0cb644d25cbc5e722892e561ed91da9727033c0354b7f8f763d9a5bec1e30c692dde030805f06fd1ece3d9876896eb15bc4d2496392c6083c15482f296d30c5486388f696cf1a8439942e987a60ba25b0c1bf20892d7e1b78f00930b17ac4c245158122145257bc5f315ed1e1e1e7878696bb1ba47934b5b8dba4462189c5eb06250666374819896b3179c82e4b578bda31e25aac0291bc917063bb85c094230a2c50844cd80ae3c820f3c0cd03cd132e2668789099526960a789a51d6e2384008800320612d463a488b6967f1de43a583c71c192cf63a490d494a31e6c2f28a509623077c5874a0f941e1dcc5884b3b8d02144c8894b3981d23d12596c3d1064a0ff2594c6fb21052c9e116835e96230e8c64f4b0f8a52042c2a58edd1dcd2afe18790b094a318343244a4783c618ca1abc8db10e6152c86c83570836473c46a4a41827e349251dc265027e0dfa519c0d9012d10ee32e843b0d010ffe1c183fe9457097c1064a238fbe1eda487c5f5121e00aa4f1cbf305990e7e0e4818e83e307c41cc839e85bf0aac16f49c3878e2d5a4e0d1f1178926fe370868293533eb416249a783b60efa4d0c9a105a20b7470c49a19c260b547284985822a05f40d7431382fa0c4a4bcc5390e850ce6061833892e307440a24339816e0ce24b7c2030595259e0e880fd0285255e0e9818e92a71024015495180be075c07f91b1029525061bf837b127f075c0a2485d8ea21d0c3a88e1f10b901a63a68068927b150c07d8360926b0c5c13549338762270a224c5eb0a8205f4224892b90c21782224c5eb08921774255817d1d69249e4be89271a4d05e60bc85dc921f045c46bc17b12a51dbe3b78e9291430dfc3f6c0ff0e851f265fa82ab187d1dbe08a83608ec30454015474f8aee1d0a39fc53908911cce18c826a8e370c6413745598bea39b401581170ab10e560489100855b33447348c8483e307c41568394873f0ab41d089be87170e7c1c5838d13a50e7e509839f16211c561d1838f074227020a0c1410b1d18766f18295052209fc6f0460f81f61d0a2dac0b7018207ca28ac5f7204911262f585da86cf07fc3e44351a11e0314042893c862715042ee42b7857a460c32d86df057a1b5c27782b7234612a215bc65b0dbe0af436b80910bee369c15b911509460bdc187871b046208a41a080b101ce00ac0bd81ac85c725e41af419f8a7e12aa00bc0150b22005c0cf41fd8b6a16542d18a4683d3167451e41a59a7e29bc2cb8d5a802f02342db8177002d067e00a8591011a17c40d287a10a2a1934321808d05c607a40f585150dc61bf43098f7f06a2067c75241a5802a0d9c2c8808d034a11242c8808d062618447fe90a707d607f224fc49f0b2a168c4ee449f974216744ed43138626127a2dacd190b3a28ea24fc49f0732301a189c7630b460c4a24fc59d073227b2224c59102ee02343cd85f10a1e190c326861303d611241a841a5a0be06921b3c367093e0ffa1a8c3bf12360d441e1449f811a1e6c00a85910edd0d9e046850f23f600542c885f10f361fb432681dd0ee60f041b38d3d1ab2165c53643c1975e2ee42cb89e486cf47ec00a890f06ce31c463d859714250d9e30e83c112fa194c3ba87490ec2127c2cb8a6f064a0f441b3449f9ab6294419283668783349c6a1859714a502e62c58ffb0b0d005600a80b922ea0e0a0fec3e903f906962f8843d0a1e3bbc2af85350f3617c43268643034a3ab426543838ec60e8c1894351804242720f8c2ad13f9005605c81f1002a3b8c8ba83fe802b07c404685f1002a1d4c3cd878b0dda0d440468177077a005e18a801703f90d4604685f1002a1d4c3cd878b0dda07c405c83eb07d20f9c04685f10ea61e6c3c581fd22f2183a0fec79b0be2141c321864d0c26423a0f8c08d0be2005463c80b90b6a26841ff40b9a3f6005200bc021058d005600a801703fa45d40f8898522ea07f40bb861d07061c541cc808d23ba466c05c41f1a2ea07c205cc6e30dfa02e20f8c01703e200520fec61d011a45d40fe83512396278c29487770e92487a1a8c7a10eaa24ac3a4877506a214a438a921f071e2dba1a8c70d12e21d543a483d1071e02ec24f88a083fb45d40f8c61d1a46250c3a483d1071e236c47291e30dee31aa00ac1f1002e00541cc917517c9005630e81f1002e0f0400a838f073245d45f14015811a0e6439986530eea1ac43a483a7126624d45af852914ee109c20f873f16ba1d643b4821511c621c446b854b03fa03cc00a838f06a11cce3ba874e83e3005c04685f10eaa))) (q (q (ReplayFast.packedGroup 6 0x267a7a5c2011fd93b1607084d91ba6116422b86910ad215946f88de91c060c640e584f52251374e070805d09b2213c4288f3b1d6e3c0c4358ec51e0a37d46e985029e0b038402e830f157e0c340628fa91c0637dc0e48de901e20dac5cd4ec59e7621ac4288f03109e223c07084d909ea380c2b286290a0637d475d8f131bde09c414d8df10d2207e412b80a92171140e06b870f0a05374e3148e03039e031417d8315063237cc6f881ff0d2209ec12b49819c0211fc6fc45d18d1601e46f5807d1bfa01ec6f98d950d2237c427786d322ce12b476287990ba22602121c2430d712d7e03d8dd289c737e426084e28f8313643e08dfe96a7175c682480d88f237ea34dcdff0d160bfc4068065063a36543e184d909b637ec70180630ba637b40768ea91bee3d1c6f481d90d352036000800b2011174e34581cf09e2018c3508df11c0a0bfc13d8709207203146ff80e11ba220342e98dfc901b01f426b87c28ba738140708dd10d4237c413d868b039e36543c98df70d3637a42e983731bf22d4c78290368d3711ac34d87018fda0512377cb5f1bd119060e18de90b0a25c22e9c4070d4237c47028063157e37d413d8de90ba6218432086bf0da61e4c40645d38d4237c40318e05157e37d417f84b1098237fc06b870f0f2637dc0e18063157e37d470286a11be209ec2398409039e13b46ca8df70dde37ac2eb8641095e174c3808f27018a03846e846ef9bee018c55f8df51c0a1a846f8827b08e610246ca81691e96174c43086ef0da637cc1e283b119553d2e79384751ba1174e34d8409087a11ac3a180ff0ba6150a249c493202d3c9e6f481571f0d3c861428dee9e370fdc6fb4f0187f637b277ac27f1c093bce04281b09dd70cdc38f8ee981ca0a9a666c3e70de231624dac775199926ce4d989b50b3e26f2771c35f06c238e602581249bbb0e8c52f44b989720e5c1d18c049a53168c2d28d28926f1b9419989368aeb15d43a1457f8afe3bb2136cee304d92aee55d8ddd02aa38e255dc165157525b61588f4b12d93b8e86682a697cf276c5f341798bd605e2666c7770ef2333271ac6a707ad27ae2fb84c8897328bc1cc89ea896f12e471a84b71bfd12e625c84b31bf93b763cc8c369db70ec415a449781a2125c6004ecb829e04e2755c4f31d553b263a887550402091a755cb670d4200a42374ea5a29e3602750c1b70ad204e274ac4d9229930062598c0095871eec036438587a60e1255ac01108ad29ce1e181d3077904364dc8ac3021a2a624d5c1d50b9a062a496c92d03ca077c539492d9392078c4d5490992122ad44964e9183c63b9a746c43f19f13a2e1e3834d07ba4372744c7750c7d3a0e27d863686af149c1ab4e818a4e16542a54e7f8a52042c2a54e798be23eea737c76303e11db61e3876c913705141be4811892a226c2e1436d85be0aac1b688109ccb09941524e5f904e39a2728cdef0cde37e2476c8ed1f2a26222f1c5390bc531fe013853f208e31fc2ed48219042447a723c02b030a0efa713c027057a3ed41e184ef030a12a204ac2f701ba025249bc22d05e5233e3a386ab119d0b9617289370ce938661d1839913e91cf639e878588d63a423bfc77f0f0a1c7a709c5d71d412136262884c9bcb0ccc7e044c7898e21326f1c65121c534ae69585a5147137862cf85a314ad3766563810d153d375e2cf85a314b537560a1802504dd20f6107883c9b9b168c5214dc18a3e1c7a06cc0df01b2122a2e3c5c7092a3a0c39a91a88b8f12542e342518ebe09425f1cbe3222d35e619882f892c70c744b14d5d8ea6404a3d3c7a72319330e20a85d3095d1e9e3d38d789437183c01549498ea60dec1bf81d7114242d40a247a79ad21e9c4ef8b271ab91e9e35f82cf0f4e0f641e589b5011a286a3d3ccc314aa1bdc52d86b10e921e9c4a4879713e52c0e1f38b029b63411c8a185da85bf0f2c16f4da7933a43226d1c653092a3c6a6d0c23306bd35e637f8a589aef04641b04d69873227ca6b2c6610e85357e022809a99873afc52e8cc31abb0e844e44d4d8dd23bd26a2c6e90476354a661ccc3211227ca661cebf198534ee1188d338dd21a0a696ce1f00552afe27a8abe9a4b12948c24c378c461e524d3c1d5134d2eb657a832717592d965b28bef055630da691c7890359347e3588adc9a331d4c2f3878a97c31e2417a4a338bea2f8201ec03d146516a687e85ed0b5201342ab4cfb8a5643da67cc6e70d1133d607c80fb0bb933ce2fa855c86d30da45a94cf1937a0e3c4d74cef9aaa29a42cb8d3896a70c1c12d48fb8d220c1c47d4b4f8e1613d43ca4b4d84ca0a7a5a4c5f30abd2d1e32180e90c8d1aa65a386a916962d4c3528b4e968f33bc5a68b490d562d1a5a6c6a70d622d32677c6af0d6a1adc6bf46a98d5236143568d808d531aa43598d8a990700c46414cb5852601ba64ec0311ecd324e0a8815f02c63762646d0c70589322e0e983bb2035320e1428066990316cc8ab44e389c641821dbc34d076d31fe0ea818698fb07640a44ab582b607744848ab4901b37dc6f48deb1be220346f942418082091c12086e90d012b5e56b81e5137131e606a8fd88ed71dac00c807498ef081c188826898df2ef402080b51e2506ae8e281cb035525c607e897098db03840f94c5d9ade34cc2cf8d8098ab13ac207846e94231a44508845898a7) (ReplayFast.packedGroup 6 0x25b23b5ce0100ba381455f8e03061e03843b58de90ace0d0476b871d059e37fc1ce8dfb09e609cc1868f711be637dc0e481ff06e625b46f549819fda03847898317039a038402e8271053237bc7028f9f018a37ec2748dff0487090c22a89809fdb0c5c0e6805d0082010c6f78df91fda09c47028f9f1bf6090c59c8dfe9fdb381418b801b04d20ddc6f4836504d61a2c02e80e1039a031426a80431bf201046f78f9f051637ec12184011bfe116481c884f0902380c75b8e01038a05627cfc05d01c2073418b8f9e9fb311dc6ff41598ad2056409c4fd3839a19ba139c4f301c2017488d83151bee03147d48307039e07246f48e0306e603c47e987d71e0609cc6f78fd91fc30fcc6fa4fd9853a0b9c76b4fd3a03211ec7004fc38d223f0c6fd4afd87ee37b2481c3b102e5002e0e1805706e6002c79e8f3f1e86003c12e400b8012002c481481d836e06e4260cde9043b0ddc6fb41b580f61a846fd805b1c0a031c05b80b3016a06d46e880e501c23dc46ff8ded1bea136438782fd05a20a1c40c832903762074701886d15fa3a5470041b583f6083c3508dfb1c0a1a2c06380b700620a34035903f0f6a1edc3de8dfd101206d43fc881b1bea0bf416882b3043a0ca435f8e510e1e10246ff84c1095506d60758dff036a3ec626c88fd8d4237ea0dac0e71bda03ac6ff80c7016600c4345807b1b2a23f46fd903b0ac206d41828df70d3a32746f48fad8ade374a64ec3770fda052a0dac05511ea21046f481b5037237ac6fb8377212923f60758dff0062284434587b51e2a23f44d2c6a11be123f60fd830304ea095a249c0e31ba200c40758dff018e02cc6ca80ad09ae136426d8dfd1bf6380c2c28c5509261a841b2828911fa37c22bac0e31ba200c40738ded01d637fc06380b5036e053c7d68df10aea135c26c8fb11bfa37ec135826f18aa09c41b2856100ce3c1c7654575818e038c6e880e71bda3eb46f8814f036e00c405b80b51b2a26946fd857504d609bc138836500ce1ed43e881390ac203224d2c0e71bda038c6e8814f036e01540758dff018e26942b78c9d1c061ee4782857f8f2637da2bac0c701c637440758dff01ce37b47d68df1041200a40a781b7016e365423785750ac215fc7008c9d1c0618bc3da888d0c093ec66ca84d709b2136c6fe8dfb1c0615fc62a4fad836e0c0c4194f77829e050c6f44f5b85fa0b447bb8f5a8fef15842b787f69f4f07140e081bb1bd237ac8158dec9f3721243e88f9b06ca0ddc6f4815502713e6e73b8e671bf61a2c22e4f839c023b840b2876713a5058e702870f063a13dc0ee80ed00e611ec700862f02c60a447c14f978b0a380a7bac4db1ee93e560638dff214a039423b8ded1ba23804702816119693e361dd81db21213e1e4198df09f0727444e487a10e3e1e244b54f7f8d7e0b325e5c84b17953dc602e8f9a9ec70f9c7acc3f51bed3d4614a84591f2e01ba782c07b060a3cf22e9c0a10156136426b84db1bf637f47018c55157e174c6fa4ec585fe0c0c6fa8f8d1be53a6e2708dd38f26380a5ebc3f51bd92d0e7b4909a960b01846ca8c8300ce37bc0168201006600ac7b48df891f30174070847f039e37e423d84811bf637fc20084d91c0a0e746fa84f5018a0bec18a83191be637c40ff869104f623e257ec1b3036e06d46f48deb0af603f40a24ab59ec6380249dc1d90289212e3488e0490070a34018903e8fef052c6f442f1840e080417880e3061644e417b47d5840237bc40182071c0a082423a86851ca21f547c58df9007611e423d8df303ee212c167821d0fee202449d81cd039237dc1588dea927737fc7008ded0c5e2d0c30a8644909708041038def1006381410484750d0a39447ac87d59be637bc6fa82f105a21f52401c209040e37cc10780e31bea0bc416884751c0a1a1472887d5850e2bf23e0c0e101c61b2e6f685d187f637d2215cea912750a0e100829904d50276141809c85d713843e08e02813b10ac6f88159013a0bac17d80ad05fa0c046f98df7040e2e8422e8dfd0d161b4c13783e71ead0276030884f10a63adc3df8ea1026e04e46f68003013a070c0e280671bee380c6e880e11d510bae2158df102b20bac6e880cf19061ed43e8813702720044055845685d705642e884d901ae115c00682eb1bda115470245d19bfe17442708e0306321f04337c3f31bed17467f2847d1bf110ae0ac82ff06de07e413987d51006201c75b8853156a04da121c40109b20e743378df501ae1c3c12186911be20c6421584570ba213bc6fe8c010d962eea2e8c0e100ba3ea40628de9039e24ea215c66f007610044258845177610ac6fe84b110a61efc4288891142237441ce84ef1bea1c3c2e886b89423034403545d18d2237c418c806110a61efc79d84d900b6035c81b85d11ba2038406281b3039a3cf44cfc3011bed090e1218458873b1154700847f1bf2100407084d91d7637bc728803b051628446f8829b1e260d8c00d87330d1647cc22c8b05139621441ce8bd688ab1154229859109ee120a22ac0e100ba136402d80431d8a003400984051bfa374c277899f0d2211546f883191f5203146f481b3039e07347018df70c523a6c6fa8f050fb21d9c0ac88810b4d267e070805d09b211742b085690aca37a470181cb00ea25c48948abf1d5209c46f583191bea37dc0df8df101ae)) (q (ReplayFast.packedGroup 6 0x11ac34584711bf211dc70091d71a0a12c42878e2501ea080c72886bb1b5e10ba07ac5bd036602fc16683a7030637ac0b980f5077e075c6f44981a18e0b32007c0211be20a0405088e11c0613846fd800f0f6a01bc23b8dd491c300846f881b303b2076c0e78de9130237da12dcf271bed04e605680211be21a44270825b1c0607640ed8de9013b0dcc6fb400f9e2a1f743e880ad004237c404e868b0ffa095c12d8df303ee003c09c8de906e637dc0e681db1bda380c470856708ee380209cc1b3018202fc0e881d91bd6380c26f8dfd081e1b4c16684af074e3fca04ec7d1101202840108df1036604e46fb809d1c0607640e78de9130345b46f64139839a075c0e981db1bda37a40788e0311c2137c2b08c551bf9027605080ad004237c40d980c10bf2137c6fe840f18aa11dc79381d11bd642f489e86bf1be607fc76d4021804202746f6807503962eac6e8409d827202744c04f798f121c7a04ec15f004302743e880211bee2f5c0e581491dad2ef606980cf0d1f37b403a8dd0804302743e8868f0366075c0e985d11bd203c46fd81350042428a2e8c1b303ae074c0ed8de901e23de4701409d82721ed404e85d11ba102767028139013a2ef46fa8297200637ba5dec0cf19691a3e09c868f1ba23ea414b8df51c0a033c5de87b519692ef634781391f52374414b8df506ca2ef27d4c68f1ba20d9404e8def006201b43da87d111f637dc1b287d117ae3b5e0e581c91bd23c5c6f54bbd8fa219bc47dc1cd03ae074c6f688fb1bd11a3e09c85d180ea17446f641399dae04e2148ceb70f7601ba09ccde9052204e4347893382aa3742347cde900ea05446f642918166006c7898de91ba21a3c1488de88d1f055409c8ded039a37dc0e48deb013a081c4998df28523374404e80cd029e04e41008def0062019c3da87d11eb206cc0e9802101e204d204ec0bf1ea20a445de809c85233d44148868f1bd10a467d482911ea13ea613880bf04d2080404e42919f52099c0978e0500860a446fa4fa9817e0a0c04ec09d1bdd3d467a88e04867b0cf46fa4f51852a374209cc0bf04d62d9c6fd826906ca1a2c0d98f511c06138476b8de90ade04e276bc1d703963b5a7cfce031ea3076c0e78ed79eb237b2499c3c5126504e609c87d910a62d2a6eace0102ae05840e58dec9803057c6f681cb175705546f44b4b8ade11724c0c5d11ba125b64018dec92a31ed43e8864a8ba30a6c2e848ff86d637da47dc8ff1bd523e62388df890070fdc6fa442b88e637e2010c2071be608046f7802110061a840da842b1bf5200e2b0802910023eb46fd480189e611ba3b5c2fd1bea06d42ba414b815a027c17d8061080a1dac3458c1d1cce09bc86682711be600946f782fd006237d403587b51092115c2b0814b1bd215bc2ba87d59d52380a0a5c1d702951dae04f876b1bea3be44018dee8ed71014056845910a61efc04f8d9505fa410465a8df3005a081c733869d02aa37a44a887428e3b0ddc6f481551ea10a2e07584e91f15010e071829b061609ac7898e050082010c8f98043008239446f78de900ea37b414d81510516272a347c0750d1b37b41d7c3771eb10ea6060803114221ed43ee8849061613bc27a8dfd1c063cd45d0856f0ad61a2c347868d0ac237a46c98d97028a37544b880ef06ee37ac4c48df707520ebc46a44559bd20e761bb866e848713cc385415980ea3c0204ec28b1c0901d67028273073a37ec38e8075053237bc1218dff013a05620a4c36b1bd102761398075053237bc76b8df9073a37ec22a871d1c0a090c6ff89811bee017404e8de9039605241b1877107fd02761b5809c88ab3b5c139807504c60e746fd871d1c0a0a646f782431bfe017422a8de903962ce222ac27300ea0a646f78df9073a37ec702805d0e3a090c6ff89811bee0d9404e81598902380203ace050e3a1dac7008767073a37ec22a8dff08fa09cc7ef8e5100ea006c7708b4b23e61cca04ec1c30ad2056404e87d91bea214c1858bab2072380a1cec39d0e3b09c47028fdf051637ba1cec27309e60e743ea8b66873b09cc4c08df705363f82139c2731c020e74216c47b1bf50e761398e0111f2380c23f8df9085a09c46f88e0501c20174348840109c211644288f3b1e0621ac3fe8df3062a1c746f481cb1f522ce42778dff1bfa0e746fa80d70e1e300238ecdf1085a09c4702869104e6380423f8df9080223e470184e108b22144781884f1d6e0dbc12c800f173509ce21682711be23814070805d1dae37e41398dff09d21c746fd8401100237cc88d83151bee40e47d48e031bd213841b988fa900309cc6ff84e9085a09c4070805d10020c3c4b68df48e3b09cc38e48019be213a44008b3884e710b41388df11c0a038402e84551bf613cc1398df31f3e0314400cfa9039a07246f48df71bd60dcc4004f9f86360c3c7f08df69daf11fc7008e0508fa11d46ff84551bf51c7623c8dfe885b37c438e8df5085a37ec279896d81c201747e980c5063619ba216ce0504f61dac70084551bfe11f46fc84010d220bfc0708f131fbe00b46f78e5103f210b23b5ce0509023f7c6ff847b1bde090c6fd471d9c0a1c742408dff08f60e746fd471d9be21dac1b28e0100ba381455f8e03061e03841a08ed70e3a0b3c6ff839d1bf613cc139830d1ee23ea46f98df7039237a40ff8deb0ace) (q (ReplayFast.packedGroup 6 0x3bc013801f004a002c6f8830705fe0c0c6fb8df51be611f46ff80a5061a3dc46f68dd1014e0e9c1dd8deb01ea0b1c8a883351bde1e4c385803104ea380c316849901fe15046f484af029e37f47b58a231311126634580ad013e36543a190171bf640fc42b8dfd0962350207acdf1060e37dc6e98df1060637cc3698dfd0d7e0c1c6fb80a7077637ac1d382ff1bea002c17d80a51ee2374400f830d1bda11f46ff80ad01de16fc4c487e10fce1ee442c849d0936001c20284b51bf611cc0668e00814f37c417f8df500160bec0528f711ba20c1c6fb801f061a37b423e8dff060637cc056809f004e00946ca82cd0da2387c3c9842f0dfe380c07f88011bd22dd46fd40a59be213bc6fe84f31bf6101427a8e03003e11f46ff83031be60bfc6fa83071bee02b405480a7014a0bec07780250e060b1c16682e7074e0eec6f78deb03f216fc4c487e10fce1ea444980310c06374431680f488fb002c2748ec4885f1b443a1436989de1b3c85e4291852204ca008c03104e203440058e05085e01ac7c587b501ce0cc442487d1111a37b40af847d1bd2117400883690aea37cc7428f631ccd11f66f6847d1eb112061828df288fb0c640058d9506ee1e4c70184db037618b43028561193a082434e826e88bb37b40db813306ca0d8475f83fe8087070c3dc805701a23c146f987b5109204bc00580090022210418383011be237d40218dd106d2434c86782711bde38142178f8b07ea039c6f6442f89e60ea46fd4043840e010a216c1c300ae03440a7840f08561ed43dc88490fa23b2c099856100223aac6fd84d911a23c1434590d31be510ae0688f66881f070c0038003006204cc6f787d9219e214c1b4c68b11a223f213fc279172509ce7b8848684b7214c6fc81cb1bf613647f285651c06094e3c98f1a839718bc0e58e0309b6093e2818e048397018c1fb8df702c63aa20d9c4f30016054e1878f7081ab0c3c7a240cd819a05847b3402180f60b4440c400f9eca37e2005c00f1bfe002c26d8f9e8017003c6ff81b301aa37b40a98df703ae074c0ed8de901e2380c0a8800b1c02159c09a87d9112642e2005c0211ba2002c216415381aa2f5a04ec1531c01008606a8ded001e37fc06880211be2027403c8001001237ac0e881d31bd237dc0a7916b204102760078dff01a202740108df10366381414087c3060e37dc0eb81d3085637a46f5813980de1ed43e88fda81ab003c6ff80d1004237c40d98273039607346e88de91c5237da068c0d101aa1a3a07ac0751bd90276345800b1bf6003c6ff80f51ba201d46f6847508f638146fc8e010c5e02740058dfb001e37fc0108df100b206cc09c8c550ac2093c0578841111e219c27f84b11d3216f430d86011c05093e0058dfb081e00846f88307060637dc6f981d303b644f209cc00f1bfe00846f88059036602fc6fe84b7080613fc435886910ce211c42a88411776126418182ff1bde1afc6f98df504060b9c16340f581ea00846f8830704a6093c6fb842b052223ea07ac68b004237c407a8e011baa3814140842f0002096a07ac00b1bf600846f881b308e638146fc828100662f3c04ec07b00fa01e46f98dfd1bd631548b381d31db9002e0078dff004237c426c800b1bd2075c0e58df71bda0c1c06a809d1ba2212c3d280d38502381204ec00f1bfe13640058de903a237ac03c81b3004237c402c81cb1bda03540eb8df7060e02bc4478f3d1e76076470180f51c02159485c400b801e37fc26c80211be201640d9809d1c02034c6f680d5001615bc70181db03aa37dc6f580f1060e0dcc03c8f3d099a3cec0a78dd101eb11fc7028fc91bf1002e07a800f1bfe034c6f6800b1bee076c701862d09b206cc22e9007109d03d6010884b1be1002e0078dff01a637b426c80d5004237c4183884b0015034e0078dff09b200846f882730392073c0e68dd11bd6380c6fb80d10ade23ba04ec00f1bfe13640108df10ad202746f68273039207346e88deb1bee0344477409d8ad2003c6ff84d9004237c402c81b31b2e03543178153013a1f64792885310da22043fa845708ba3a542d38c79001a0f4c79e82ff119d003e0108df11c0a09fc007409d82a600846f88ea10ba20272007c0f51c0a003c6e880211be2034c6f481d71bee1aec1b440d3801e374407a80d31bea38140108df106de3aec6f781f90d76096207ac80710a638140078dd1004237c4240847908fa38046fd8df90d2245a42b2856901ea380a069ce05001e374403a8ded004237c40d9827b05fe034c240847908fa38046fd8df90d221004629813909c2201c701885303b2116c2b48de88d771a4440640f583b237a2007ce05004237c4140800f019a37b40e581c9039a37a46f58df706e6300476b8f5f1d6e0014561400f801e00846f88281036603d46fd869118a60c1c6fb842b0522174207acc0101e910ae0e681d71bda053c6f440f581ea37f403e80211be20a044708e03001e10bc70086bb1eca10aa35dc07d004237c43da87b90fa242ec6fb81d703a637a47ed8dea885f00846f8828111c2380c03787b50f721f4485d8df703ae074c6f48deb0ace03c45ce40f5804237c4140800f08ee11c46ea8df900de00cc3da87b70f7a1f74422889104b60c0c17f8df31bea1b4c07a902c84b737540108df100b206cc78c80791bd607440e9825a81eb) (ReplayFast.packedGroup 6 0x96c09a82910f8d096e02c8baa83ff04dc1b280591bd20094061826f06de37c209bc4f300b204dc75b87bb04b637441828df104ea37d4158815708e607fc6fc42b1977a32d4702400f88ee11c400741b580b2365426d8e03036a2d4c661810284eb00940058d9505620c2c7c588e704ea37fa182c25b1ba204dc75b87bb0fae3c0c04f82b5060a37d405082b084b704dc3ec886d00ea11e423a847b1bda37fc700825b036637d2182c09f01a60012007c157001d0016002806a856b09e413f8005800a095209bc0591bd2009c6ca82b5038a06dc0de8e031bda37ac03a81011ba20c1402c8de901de15842bc8157026d0c1680b846e856b01646f480ef026624cc04ec07508f602746f642b1861e01646f4809f01de007c00580c51ee2031c0738dd11bda053c0db8133099a0a4675b800116fd09d626b8dfd0d4206d413a414980b2052213bc0e71bda38140a783751e1107fe81b8e0483831f9440787e11e8607fc1b982b10646095202cc09f01de009c6ca80fd01fe37ac03c829103820c3c18d8315063237d46fb8df31be22ef41d8805906ce09dc6fd84b51c060da46fe898909be3c4213bc291061e37d418c8df104ee0c6c6fb83151be63fd414883191be2016407e8deb063637dc18a8df3076207fc1878df5177a07040618079013e03bc01387ff1e863c7c3ef8f3d056a05cc26e86bf06090d9e14883191be20c546f981ff061e37d45de831b1bee030c07e8deb01fe027c6ca868b202e37ec702827b0962201412b43058b7a12bc6fe42c9862e19ba0e0c291016a03f46f5801f038206fc7018ea91bed0a461b8801f00160b2406280c7060a37dc1488df100b203f46f5807901fe027c0778027004a36543c987431c0607041b38dfd09be16fc05787cb0f9a1f8c4478f0310b2262430383a70ac20eac1668df31f9e3e3a1d5c6bf0cc2127440084051bf50dc616482911be20dd470243678d9e13fa164c2911be23bd416484f31bf50b261488df109020d9c6f981ff09aa016407e8deb00f2027c0778d931b2e13d42778e031bfa07040578f3d05921f8c79d86930d2a26245d083ab07663dba1b3c0fd1bd60d9c0e084f51c050d9e26a82911be2016407e8deb00f2027c05787cd0fc62164052c4d501de009427984f509de37ec7018dfd0b7e262420280a4860b0a446f8805901fa37ac03c809f01de00941ed81bf090212643f1836709aa13cc27a84ef0f9a37ec7018dfd10b216fc4c4840507620c1424e436789321f8c24080fd1bd60f6c1488df101fe00946ca83670d16405c6fd8e0506ea12c41b88df2896306fc04f80ef004e07fc1d88b5f0ffa05cc26e87ff0b7a37f478f84af0d7e0ad21bac00b04f60a046fa8f711ba10dc637f88f686cf007c00580c509321f8c24080fd1bd606fc1ed82911be203fc0778027004a12c42b283671bfa12dc47b8ead1be616f44814367804e120407e8deb00f2027c0df82911be2016407f801f0016031425887cb101e126441a87e307b603bc0128d931b2a0d9c47b8df303fe0ec47878b6105621d0c0b983d906ea0dc432785c086cf01646ca86bf0e861b441b34565890203f46f582911be2009c07f801f0016031425884990fc60f6c07780251b2a380c2b28dfd13120ec46f9842f11ed15966f584b709ff12bc25585e90bb912de02c86bf0da60d9e1b38df2896336542588e0309c2137c6fd8dfd06d320041b487428963365425a8dfb09b237fc25884dd1bf912c625885190de2218225ac5851001126624080fd1bd606fc1488df100b201e407f809f003e002c6ca87bb015e135406284991c0612d426c84d71bf637f42c2901718a912d63dd80fd1bd606fc03c809f052237c402c8481015e007c00584d5018a12647018dff214a3e844b644b18e16126e36787428933136c2708dff1bf603ac7ca8df48903007c0058480860b1afc47b8df284bb3d0412e42918016365414883771bee0c1413283f307ea37d489b8dec860b007c00583050903031c06880c509d237fa182c02504d609c41828dfb01fa37ac14883771bee06fc03c809f090237fc26c83f31bea433c14d8def1ba200c45e7448185220ddc6fb801f00162ce45eb43c5a14a03ac3654305852203fc6ca8743027e009c34f880085f71a7c3a142919b2a03fc01280a781ea09ba052c49d074e3dfa04fc2fb014e0094052809f0dfe09ba145cdff214a03ac0728ded1bea37440a78cb4813f029c37f8365014a02a404f82fb01de00941358271051637d41808df706ee37a414881591ba10a460aa82908517002c867829b1bde3744008828b1bfd06d601386a10d9e387c400413b878a04ea053c0a505f603bc01280a709e613d42778dfb1c0637f40da826f06ca0c146f4856f17360f1675c8ba0860b009405282fb036a09bc6ca80fd01fe0ddc6fb8b6909010a5607e8377077d06d638380a7814a02b404f82fb003e00940058d95018a029c1668df305fa0c146fa8df71ee2039c6e88ded04ea1a2c34e86a1036a38146fd8def1df20d943a183770e3a057c14a81011bd2001c7998dea84eb1c2c19b826a814f0bec00f800b018a02940128d95014e03d4137870b04d60cdc1f3899f1be903d634e8742814f009c1d380a505f603bc01280ff0a8204046f484af1bd637f4053868b0d4237ec1df88ed1ba5029e13783e711ee0f12052c09f05f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c423985791bf231540198dfd1c0a07046fa82930e1e125a0e0c00b1f1600460738ded02be433c6f780eb1bfe07040089172838338140738ded03820ebc6f441c1818e433c6f7828d00de1ed43e880e71bda0d942ba8f171be637ac1fa90d3040e37dc1989086837b37d414980650b2202d4058800d1b2a09b41fd8ded01d23e0c153825f16861232066c031018e03340358ded050a039c6fa417384f20bfc5de800d00161ee47a1806f056a055c0b8c3650285059627b8279177a1a6a0a4cde903863c9a06ac65b0d0d033e0b2806e815f1bbc6e840a5801a002c7f1409f861609a45b38dfb04d6100434580610016381404f80a1826a37fa04fc0d109b21c72036c063001604d41524057801e380c2708dfb08ee37b46e8814f1c0218ac4e4400f9ba2028405580ad00ae002c007830f1f41015e0308f86801f37b41298df4801b3654013800f1bf601b46f58101001a135427084dd1c0637f42eb849b095d00360068e0300ae2ef40528059861e37d202bc0591bd2003470180af00ae37dc0068dd280af003c6fd80591bd203546f883730292033c42580591bd2027c02b8f3d1e863cec06a8df1001e09746fd4149829201ec18a8df282930c3c6fa80b501aa37c402c8de900ae027c00c8f3d1e860c546f98f8f04e209e47898dd081ab0c6406a4137826e055a077c15500dd035602c800d1c0601b46f58101004a365407a81b504dd02be0e1857e814f13b470940a5803e002c06380d1018a139c6ff400d80da37ac08080251b2a02946f8800d062e02bc1b280a6815f02946f8800d062e01646f481c5001e37ec2b7806d1bd6040404f80ef1b2a120479f807b00fa37cc6fe83bb1eae1b543a1400d803e002c0578df7001e37ec07780591bd205245cd87d910a63c940528df1038a15bc02b809f004a3cfc782800d1be6117c188868b06fa09ba052c0a51bea01646f481c5001e37ec2b7806d1bd6027c077800b061e12040678f3f01aa0d941b98ded1bee039c1f8817b03d9033e0368deb004e009403d807d1be6033c6fe40d5814a37d4187848100b237a40e2800f1bf615bc04f80ef02e1029602c8de9038a003c6fd856f013e03bc5de80a51ba201d46f680d502e305443e340d5804a01ec03e8df31bfa03543698f7a81ab01b46f583bb1e3502965de80a4819f13bc36982cd030a12ba052c0591bd2027c0e28832813b412c61e845e80db02740368df100b237a40de809f00160c3c24080a51ee220cc6e840a580b237a40de8079001e37ec02b809f09aa13bc27a87cd1bfa380c42984050ade115a04ec0591bd201b46f8836f1bea03540368df1001e37ec02c8de9003e002c04e8df7014a135426c82eb018a42946e888d91bd902966fa809d1bee2ef402c8de9037a01e40078dfb013e03bc7d68f3e813b03545de806d1be201646f481bd00f2003c6fd8057013e009400581710f8a23bc04e80cf0fbe21542b0856f0ad237cc1d38e031c02029416686bf0da637f4202849d0b7a189431c8afc82e3003c6fd80591bd2007c00584d509b203146ff80e5214a37447a38dec81ab2ef40368df100b237a40de800f1bf6027c077802701860c6c18a8df71be60dcc1d881c1013a05cc26e85bd1bfa1c14257406d803e002c03680af818e03445de8dff01aa37d2036c07900b237a40de809f00ae01b40b880af1d6e003c6fd80ef004a0c6413783651736380c0dac79306f905c60078dfb003e002c27084d91c0637fc18c8b391f421b2a036c1711bfe01b418b848100b237a40de8079001e37ec02b809f003e002c2748e05018a0a2c3da8e9b108105c6036831709021a2c02c8de9037a01e40078dfb00ae027c26c87cd10a62d2c6e941378c7207ca09ac0eb01a9033e0078dfb00b237a403c81bd01de027c79f85691c0215bc70180570f8a1f7c1fb81711bda06447b0409d801e37ec02c8de900f206f4077809f1e7e15a4700856f1c06015c3e287df1fde06441fb8f611bd901b66fb800f1bf6007c005831900da135426c80c51bfe42940758ded1e3637d2036c059001e0c64240868b1bd206f403c8dfb00ae027c3e587cd106e214c0a48459080a37f45b083e31be60e9c3698f56801f003c4d280591bd20dbc09b400f80b237a4077802703fe11bc2b0809d1bfe11dc23c8dd102ae01b405580a1026a3c1c007406d804e07fc04e8dff08f237442388df9006611dc02c81571c0a11bc2b08de901de007c00581b51c06071409a825b1d6e031c06787bb018a37d4036830b050237c20dac09d1bfe07fc09b80591bd2007c00581b51bea3fac0758df71f160dcc6f841b5813a37fc23c8dd100b237a400f8bbd04b606dc0e18ded1bee4294754409d804e07fc237853d026e0d9402c8de9013e007c6ca82751c0615e404e8dd102ae06d40db81c3037a37b46fb8deb061a37d43a18f8d0c9e37cc6e88e0101a213dc6c98d971c0a123465a870f0526106c3de881b11220ca416982d111b6229c3b386750d7906d601381ff08de09d4701857900b202746e8815701a215846f4809f01de04d412d909f1d6e37f43dd81b500de034c6f8409d804e07fc23782751c0615e4700856100b237a40778075013a37b40db81350fb206cc43681cb1be909d6068802703fe11bc29e80591bd217e40e284db04b6374423d858884b7009c0ff846f0ac201646f4809f01de) (ReplayFast.packedGroup 6 0x37c43da80e71bda031c058800d1b2a05840668f651bde37e402fc2011685004e3da80051ba209f4010800701ce37b406380051ba2057c0374007819e001c6fd85851c0615f470080051ba237d402f8df102e621ac0098dff09b618a412740139bea00840748f00800f37d402f8df105fe00146e88279019e158400387b510923c5442582570026116a003c00d0016050c0028dd11bea017c6f88279019e158401080c706ca001c701857b015d001e17f80051ba209e401084e100c606ec6f690a514220ad4003900b100d018e01080c70139017e6fa800b001a0e740a1405984e201ba010c00d0016017c6fd8135004213c470181c51bd202940a24021826a00146e8800b027637a40e281b71c0637b409b805f1bf600146e880211be204d409d8de9038637dc0058063213a37cc02c87b51e2a2eda09dc0a5019f0034005814480b300146e88059004237c413c8bbd00dd02be0678e00814b04ec6fb813500be37ec03180a51bd207143ea40a5814a37fc057805f1bf600846f88059000a37442be85851c02380c314817310d6093a09dc13500be37ec0e181c704a504d609d8df3015e017c6fd806300b200846f882ff000a37445de8055001604d479e807d1bfa13ac18a80c4827702bc02c80211be20bfc0028dd1177a015403d8f3d026b00146e88059004237c413c80a51bfe1ee40688df900be37ec239817281a300cc50840a5815e017c6fd806300b200846f882ff000a37445de80550016139470280c5062a37cc03d80d11e7a1ee405240d180be37ec03184e50016031418d8df7038e06fc70186411bd502be09a8e0300b200846f882ff177a00146e88279015e03440a48df700be37ec0318ea8826b01640108df105fe2ef40028dd104f202bc06881491bee017c6fd80630016136c26f8dff1bfa0c6c79440d180be37ec0688e0309b63f62068c05f1bf615e47ec80051ba202ac02f8dfb00b200846f884d71bfa059462a40af80be37ec03180051ba201640108df104f200340058143028a0d942c28e0309b6137c6ff8dfd1c0a3ca418a8df31f1e3c543da80a5a06e23e202fc00d0016029405580af1fc6017a052c0211be2212c02c82ff000a374413c8bbd0f49017e057805f01a213740528dfc81a301640108df105fe00146e88279177a0276425809c814b02946ff800b1e5201640108df1000a374413c8e05062a1a446f987fd100e3c5442987b508b6001c13f40af80b200846f88005015d029602c80211be20bfc0028dd104f22ef426c884b0f4901d62e68188804300841648058804300846ff806100163d12010c06100b200146e8800b1c0a0a4c062807509e637ec01084f509de09bc7018dfd06ca07fc22a856f02762e8400180a480eb381403a84691bf501d634584d5000a374402c870f001613d42778e031bfa3cd479d886b0a0623c431381f31bd901666fa80591c09016e7bb8dec80b300146e8800b00b61a2c02c80d11be201840e090cf1bde054c6fd813500e9054e00281cb1ba1034602d800b0d2237ec187889480b7016c030805f06fe016c03080051ba237c402f8de902aa0dbc48540a590a61efc50840a19dda09aa03ac3a91bfd016e0028dd1001604d41878dff018a034426a84f309de13d46fd8dfd1c063cd403e88511e763c0c3838059207e00c46f790cf1be242ec3fe8df71be61c0c72c83bb22a101660028dd105020a346f890cf1bdd0016005805d000a1f040ac8df5061e016437c80c4800b02846fd8e0500ea37b402d8df10d22001405a80b7018e038c07283751bea37fc0b882ff09b202946678c52800b02846fd8e0500b637c434880751bda01740058163000a37d409a830f02a637fc0628dfd09b213d42028e0308b23a7447840059be20284702805d001609ec0d980c509d200146ff41b380ea07dc6f641639c0a01d46f6805d00161c3402c8df50e1e08746ff405980b20c3c1a0405b80b2381403a8ded00ba002c18c8c1d21a61ccc141881d1be637bc0b180c509d237fc178805b0e1a1c3c19e405b80ea37b42748dff09ea380c068807b014237ec02d80591eea0bf419c8df482c701ec0508dfb00b6381406380e301ca37d46ff82fd05a20a1c26c8b0c814306cc6fa80a101ca37fc03a81631bd9094e7cb8de8814313cc02e800b018a01d46f6831b1bee06cc401405982b237d4005805d00b20344050405982b237d414e8def053637c40fc80e304e2381403a8ded00ba003400580591ee2135412980a908fa0c1c6ff8df70366054c27a8fc31bf637f470184050c5a11644278851111e3c0c12c83650fee1812129ce05001605646fa80591ee2135414d8df104e201d46f681b309ea37ec70186910376314a02cc15900b1087627480c503ef0c6c78d417185fe1364348850310d63cec7a18fdc82a713bc0a940a580ea37b4006862d0c5e2ad470140059bf637c417f80d109aa13bc27a8dfd1c0600144258c52800b003400581bb038a37b46f48075014a37445d0885110a63c0c3df8171000900862778dfd09ea380c202807d03ee016c06884d5001a002c6c98d97049a08041038def1be60bf4168825300421f2c79e890d0e1e203c79d82b308ae116436087f70ada15ac2b787ad1bd20eb410e42539f4e07fe0e281c70981072e27981c0837b13c40e081cb1c0213c4030800b063203140de8e048397)) (q (ReplayFast.packedGroup 6 0x4c6f88011000e37a40028dd1001e37b40a78001015a02a4063840f00ce1ed40218cc480670eec85b9087031e17ac7794013800e37a40028dd1001e37b40a7800101520084058800d05fe11f418383031bea37fc6fb8df3002637ac1dd90b71cb206446f781e70c5a374a009c0071bd2008400880051ba2003c6f6814f018e04e2008c0051ea1003e0008021000a37440738df505fe0c046f88df7001e0a140088dee801f000401080e71bea0c046fb82fd1be60bfc6f880ad0152001c6f480051ba2000c6fd800f0f6a3eb47cd400f804200146e880071bd2031c077400380020c046fb82fd1be60bfc6f880ad0152001c6f48021018e02dc0028dd1001a365435080c902aa15845828f9b0f6900060038de90042031c0028dd1000202ac007800300664292007c0591bea00146e88279002637c2001c001000a016401080ed1bda003c6fd80071bd2000c036851d00ad000e02a8001001e37ec0018def0402428a001c0071bd200146e8814f00b237d402a8021018e02d40058c830f6a202402d8df307ee000c6fb405b80aa00040078e771bf5004e02c8df5000200146e880131e41016600080ab000e37a401080c7000a37440758dff006700cc7c34055800202ac0038de90042031c05b80b5000a37441b280551be209dc000836500aa37c402c84db1c0613dc0078dfb0156001c6f48021018e02c40028dd11bea03b413c85d31e1215e40ab4059800e37a401080051ba237fc85280eb1bda23646fa4055804200cc1e28dfe8067003c6fd80051ba2136c70186a10379003e0038de90042001426c84e11bfe42940078e028027080401080b5000a3744138826b002637d41498e04802700840758fb11bfd0046010820104e202c40028dd1001a36545a1828f1bf2027c6fa4001804202c40028dd1001a365400880131be20004138828f051237d46f782010013017c04f8df88003001c6f480051ba2055400080071bd2071470187930021000e0fd8f5a800300440098df1000201646fa80071bd2008406380051ba2015478c802d000600cc01884cd1bf237bc1b2806e8003001c6f48021018e02d40028dd1001601ec03c80a3000200246f98deb00ce0eec3da87d11f9e04ca009c0051ba2001c6f481551dea00440038de900b6004c0e28dd280273bd4009802080b7001c6f48021018e00146e8807b00f2028c6f98deb20023c2202cc0071bd200840738ded036e004e06380051ba2015477e4011800e37a401080c7000a37446fb81c3002637d40738ded029e00446f880d319f900460038de9000a374401080131bea039c6f6814f002237dc0638ef91bde00c402c88f500ce00244a84059800a374477c8def006200840038de901ce37b40a780eb1bfe070c063805504e231dc6f98f050f7210aa009c011000a3744009828504f2016c6f782011be1004e01080c7000a374402a80071bd237dc0e180131e7a3d0c42087b500b237c41b982b480b300440038de91bee070c0028dd100aa0084063801310821ed402c8df900d600b40188def00df080401080b5016200146e8800d04de1a2c0158953080e37f46fd87ab1c0901ae0038de91bee070c0028dd100aa008406380131e5d01660028dd100660162009c0111bee001c6f48021016200146e8800d00f601f400080091be637f40098def04062f646fc805b00b21ed43e881550c95016e01080b5000a3744138827904d237c202cc021018e00146e8800d0016034403390a500b5004e6fb80051ba2001c6f48155000a374400480071bd2070c01080c706d60272008c0071bd237dc0e18021018e02c40028dd1001a0d940098df100b201ec03e80091be637f4103806f1bf22f646f780111bfe42940758ded1bea053c04e4011801a01ec6f9820700fa37f401080b117b237bc03c8deb001200041b280071bd2070c06380051ba213dc0088df501da02740ab806b0f6a1f44248856108e637ec5cd8e030c72029a035c0051ba20a1401080c700d502760998f07190500460038de9004200146e880e7002237b4132814f05122412037c059001200041b280071bd2070c01080c7000a37440378df501ce37b40a790d11ecd01be02c8009000e37a40e1802100de429457e406f86ca001c6f480051ba201bc3e88155026501be0028dd10f6a0a3c068405980b200846ff90a501d625b202cc0071bd2070c0028dd106ca01643e98df480b300840028dd1000e37a41b280e7002237b4132842c8027001c1268378800f00840028dd1000e039c6f6815f014a004c78a8021000e033c06380051ba2365402c836500de37c404e827106623e3c6f98ecd0e862f2c2c18dfa813b01bc6f880051ba209f404e40a58042001c0758dff019e136426d8f971bf502760378df100b20d940098f151062008400380e71bda3e3c6f9809d074e02946fb81b9060e0f8a052c0cf0042001c0738ded07760d840d481f10b5e24b204ec06f1be2004c78a805906ca3e3c6f9888d0042001c0738ded01d637fc0678561018e00146e88e591bde07e46c3914b092602a46fb87931c0618b4302406f80b2008400380e70d19018e2bb848a80b3002c00681428027008400380e71bda033c06380051ba200340058d950f6a004c6f880631c0215dc776806f1ea63ddc02c406f8042001c0738ded00260ebc6f84063804200146e880070026) (ReplayFast.packedGroup 6 0x246446588a5215a083c86083e906621c0c06241738f0e1ab43528a7117322a5a010c0370f0e00842778a99057a251448c8173152e0fe438988cb114a42b410790c102920c3c06e8a73018905ce3c38037047a246411484a7094605ca11ed0c10292035406e884c8453196c3a8823d045200ac49281010e8512de1e783d3151912d61cc83a8896729bc1cb8c40896301cc153449d857a3dca24cc22d06c5092e742824b06f507a62ca81e880f301e479c449789661b0a249c7531fe1065e0cb83708923017401f8a1a84b70ddc12d4481890212445098595140912462cb85a318f512065018c630b3a31c223ec5330a82049223dc74306c203ec5a144798a6a14dc51390648107108404180ee84a714ac0b7825288ef18348b043af8a6e0eba238c75f221111be0f085a1161d11a63a481c088bf1d2449c445d8a521eca22dc4fb0e2d11660e68c3688af00ac33490b486cf08c4199879d1f3a0d9c17c44558c221e5486d8449839a06f221cc13f0205101e8ae8406862f0df418b837e885b253c544442b844208bc015440f968e07b43234111874627b2084c1111bb2042c0848c12822328fc4de811113f9101e5fa83971441101657f8c2e88030f741db43f79da6061a1facd7b0b4234fa1f1c98b07c60e8c54f43e3872e262a1e2c1e503be2aba1d8c5390c32458c8138588875f023c09143ad83a606f217ec2fd15b2077c52c43ab9a82176a1d4c3a313f50e9e0b48910873b38641caca65072e30d20e3c1c70bc10a36074828c86f3128463f4375839e18ea1b9c5e50c150c8e0128322802f19b400b40158cda0052030c06117450dc62f387ee86db1b6c7fb436b8a6216a21b4c1d11dfd0d9e06f84c686cb0f44464433d8e96207a19cc7770e45032e3ba80ca86530f44431432380321122190c775130d0c4600c8f84861b1d543a143078e2a0e2a182c61f15350c0e0258ede86030eec05980b512ae26a407c8ef280eb075407c81a300e90bf60f289ba85e31de43b642eb8842167c6d342e78c62170c27b848f13d50b76190871285ab18642f3916523ae1fba143cebf050d0b4e18e84f70e2d081e32882070d4a461c07742d18dca3572166c6e11b810b263ab8e34856f147c15ac48d1f9a122a159c45309050ac60f285a10c650a6e3a58812852f1cdc1f390fa852705bc1a2429184623a32054c74b01510a3e08587b2851b13a4002428b87a6236a144c4210a4e042c88842878e4a30fa142c25b1cce0ef2140c29918dd09fe25287830f021b5c3a0878d0bb509f630d817884f7146c2dd4279894a36c42a08125009a01145ad4277957e1c7a13ac5f30aad09a62c580f7017109760bf891a81430df41bf83170141096e18b826e84b305bc1e681df07ba3b9c3f483b684af04c46db4253892a2c8c361424f8dba3a3a06ac6db01a9087630c853911a5081e2c991d88407147432641ff8af631f20fdc6510eba1cea0fbc5890b0e04fc85741e787a20f1c53d41cb8e9638320e3c187031a07542ed401b8036009409241c5816a479a0e1c11b022a2be2086c10d0386042c08889f6838728e40848c0c83831de45ed41bf89a617a425784ca837b3f2c3ca41bb8096011c0d741b98556481a0dbc8db0e5e19c20d9c0fb236105ce15e8e27056e1d120b8cbe5145905b61e686cd1dcd059607c818882c7150429f8e9282c31e8436c41598052055e18a82c482a7167c1eb414f804a0064122414b92021a120a4c6df057a0bda09dc4fb0e2104e637187a11cf5031e08d80c682571b94117812a826f046c1b1413581fa0df2099cb3b0a262404889886481e31bd437940ef884219c2069c65912c103461af837d047204fc01540cf8e561c9c40940cd88d62aa2063c23906c502c627b8644815f0c9459684390e2502b638584e9015702dc7fe83ef0c221e6c2d6816d0c8a17c40f640a98216204a053c62302810296013801d0245028e5e98bc509f62e7a037d0a100de168c2d28d12813f3784695409d8bf62652001c0031c3a38541688e1a80fb0a647ef406fa14201bc6a4407b8a1e07d2037d0a10b423472036c06d14ba28fc2c98a4a80db01b45038a3480db167c6c8406b817e09aa033cd991b36414a02dc6a50ca21c44886867080b3018402f405799262aea02ac3d90985010e3aa878a806710f45a4403187a22d42016c019022a036a010c6df057a1b5a009c12100a60d8a008c4a51ff1003e058812901d22f64267400d8f061e042648f9109a1002e3758394801319541b640078dd208c46a94005863642ca001c0031cba0b6472a400385ba0b547294001800e37a400488ff00120d940098df10022001c6f480051ba2003c6f6814f00020084063800d0016000c77c8def00621dac0338df30f6a081c3e8803301e21172001c00906ca004c6f88011000e37a40028dd1001e37b40a78001015a00840638df501da0bf40018df31bf63814733814b0d1637f456586d309c500260098df1000e37a40028dd1001e37b40a780010042031c006800b001237d417e83011be637dc7028207196a00cc3da8f811bd500260098df10002001c6f48021016200146e8800d1b2a010c6fb802d1be61dac6f78201052e0022016c0431bee004c6f88011000e37a40028dd1001e37b40a78021018e00340058207006637ac799802d006237bc14b82e71785010e01080eb1bfe))) (q (q (ReplayFast.packedGroup 6 0x75c36cc14501ee0d82362c3e71aad00d601a87b48b971c2438380c4806b172c01a8e190d560d841af863313063772029c75300a6398a34ed0df16c5195e1cc8c16806b00d43da42e187ce1b6414b4035806a0b842e5c6b70f750b862e582e10d5637722e5c6ab16061eb227cc13f0c850f86383826500e60dec1bf83ed1ffd00d63da86b7006a1eea1efc3a3136d00d601a8e1905c309941bf8b2706f60fb41f787070d3a260c1888642843f1dd466e40358f6a1aac35b87670f6e1d1c8ad8d6f132e172c56e915f0eea0f3446f88dd117220543d6839903c60e14593870f09f213f45e3876d05560b7c1ef83e105c21b143e580350cae1fec10f47bb8746272a3dbc7b70f691ee645089408f6f1aac37f8ddc8f6b0e8c53147ad873230c23d5c1b30e85155e3c485568f53190c3d2c53b0d291dbe1198ebd06c21dae07c81248ec3128c006428f8b460a3a3a2c3cb16a11cee3718d0a808717bc02145cd8bee1732392d0c7059507560ea83be8e4743bc1c0471d83c61c4e04080668df305bc29586f889eb0b443a985f509e9027624a809c8b9344942e446f9964643b237ac79b060a183420746f38a621a52377c5ed0f3614cc7058c2b0c1a407236cc56b18b11b4e32782408d9f463c0e346cd86560cc406246cb816e03040f646c38c420312360c957031e18548b041b1836206ba35fc957186e063a06fc70301bd0b4e1698c4c8d7b25c40d546bb92ce06aa356c25f00551a7614f8f710545037e34d8639018a037c81a43b38dd60eca06ec01b06c5026606e809889bf020470844cd89be1332123c4df048d00be26f802e8483137c120407d89be01f20b9c4df02e501be26f806e88af137c22b430389be0c0a23cc4df08f111ee26f847a8857137c215427789be09da197c4df065d052e26f814a82c7137c0b140d189be03420d9c4df03651a6e26f91328d2f137c57c469589be2bea0e1c4df038507de26f81f682e3137c0b840f189be03c2349c4df1685001626f80048d23137c723468f89be2402346c4df14651a2e26f8b288267137c099468789be243a337c4df12a5192e26f876e8c8f137c42e455989be1562011c4df0045141e26f850686a3137c1a8450589be1412321c4df144d190626f91128c77137c5aa433589be0cd231cc4df211d18ce26f8fd08c63137c74940c589be0312317c4df1ce900ae26f802a8c5b137c73645b18f320f9c8f08d570b6104e63aa813882c317c48988161002918ae1f38ffc8c53199c908462787ce186e39b860b92e20df2021c6eb0085181e15e827e8a83074c0c3854107ed067e3068c2b033e177a302c4df22c20fbc0114603a036177a300c2ab12ed174e35884210ba617422ebc42105d6174e394872b132619c22e8ce2d219117360488515035e123c6d245c38b4602a21dbc16f1cfe20a41db4327864e43e217bc6eb01220bda1d9c7b112c61c4a19ec2ab11850c9e19388ac8603194c24a852908420c048ec833d10ea0ecc8dc45c18a4e29da2dec025111116e64698d250e8200462f484a50022322c2ef45a989be01f45ef802a8b4f179430687410d9e176a2c9c57f0e85161e1cc82868aff137c7db457589be18340b9456f89be24a22b6c5e91f4515ae26f8223144e199c1204569826236e21cfc6190b1106c61cf81b0868b0f4c1a24275886e09d20c5c3bb0315159e26f811b0ec1159607383090681057e07b814482ab376c0af8e3a82a305540a88dde8ac31c9c39887b28a07149c14d44ff8dc6124a27ac6d9011913ce29480a889e317b47dd44eb823e33ca273c5e71331139611a917089c71ddc46d42f981221bac17c44df9d7e2ddc26f4401878e1002270c1051d01137e26f838f0746242a26fc965071a245a26ed16f07f91366372804289af17b432144d58ca21a9433844cf8a66268a266c07d05860f0a263c7491f89130e2998e728983040406d4497892e1c42248c65f04021a0a229c3ef1db910b6378808c803f009c00f83611fa20d7a20ac5ef1ed90c9e40b82de863b1b9c6a94301892a410a14cc7490e9634d2141c6e51f310a062d985ed0abd091e736855c80df4844696406d80de01b2120c74300fb150429f802a80bf32841ee8cec80bb01f402082991e2602d4141805f1d92080402e824106c203dc14680bd005501f675f807c8483010412386590481094620a8be480fb0944140804105323c4c05a828300ba0df403e865915f203e47a5407d80820a647898281016601f402f8ec904020174120874306c204047368491024a14fc0d183010b6e063a128c04105323c4c05a828301ca3efc03e805f1d92080402e86a10d3a120c12080f51cda0d8430781b3024a3b542dd407b8dd601ea02fc29900823b2402e8f13016a0a0c02f8251053211fc770836103e10afe2ca859f166d0a3607b8f2b0289094607d80f4839f19340e78642847b154c75342298a36120a0b9c79b22c2191c146864281fb0afc2db40218de21bfc4a28021232a1e1c01b82bd071e16dc2164021806e1e1c15e870d153205cc010864f01fa29c41938713119a22c412885b7151103f601b8787057a0ef449281690cb62a5c53986670c9e1d0454c891904521c4438984f7063a1274860820f085641ec0c280fd11462a4c2db83e91db222bc544875f0d2e114c3c987030b1e41245488f5d152a16e432242298f0e) (ReplayFast.packedGroup 6 0xe43ea86a7106d00e603c87d5007247ec70c80d78d4e20d201cc079006a1bc43578763063e035c0ea8113032200e42c34191878e0f3c5f641138eaa007c1af85bb0ade25041118693201a03ce02e848880730f7c32a8775006a01e406b81d5063e2c7c3ab81910e8e100c1cc8c171816252c4a38bfd17da149c1d1829b21b2235401c841d01e60d3c089440387be19543ba803500f2035c0ea831f0f321abc3a38de507321a745f640d7863e00d43788841238e1dd418f80350d5e01e437d84530732100c1e883c701ae2c9c4248b8881af1e6406b8b6288071d1c46d83a3146e27d43aa801f241215bc29489130e7e293a1efc31f0faa377218fc079006a1bc435787d50d4e0f7c425840303aa10b418f8d511a6e3424671852708421de486c442d87a20f1c1e78b8b164e2fba0eac79907ce47840ea85b0863f0c7c201c0350faa1abc37880790d4e1e643718fc11bca1bec685832f085a0fbc3ca861f136a112c201858688970f3c4cd440390460e645b243df8d4e01e401a86f10d5e1f54414809f07be0c7c69b8d0907321084143884906c2338c0828b3e87bf1bec22983d1078e0f3c1ef8b2710922e2a1efc79901ae266a18fc7750faa1a9c3a388db114e0e641d18a39145227dc3cb915881af214440f407989a601e448e40bb98aa112a03cc4d307be1d9c2698079006a1bc405d91c70eea078c3a980350f321abc3ea8747070a1ad427b85f90f2a1bec37e83ef018a0cbc40f8073054a0a9c12f80c91032122c24382490aaa0d8205dc4d303c601e43a980350de21f543a384530df616ac7f3884f03de372416a8189095a390472586b5074616fc527407980f2134c48e407989a600d4357874700f21d5c37880bb1582248c48f8adf0b3e1dd432a80d71592149c1cc8a97164e33345418ab103ce0aac1d190d9053623544908039069e03cc201811281af134c05d80350de21f541cc8855152d02ee01a84d30faa1d8c0f183d301762c7c0f785bb108e37246e38747074618fc46d8a4309ee21cc29386fb0a92032441c40bb87a6078c01a86f109a61abc3ea84530df60cbc4238399238e1dd42cf87470c7e0e8c27b89f50efe214a03cc4d3006a1e6435782710faa1c343b18747132e2b7462e87ad03c60f4c5938ccd178e336c3bc86b90de222d444f8d7d10d602ec883863f0eda1fc406b831f09b6140403c832890531b8c37e879908a61bec1978ac50189134e3ea86a7106e1a9c3ea882903de215c2a084d3106515062d285991489134e0f18753006a1bc435387990d5e1f543a3839918662c9c66684d30a8226d41c286b509ee17e43ca86fb0dfa0fbc06480c5065e2064039809b01d915063a985e71012105c813854106f9134e3a987990a221b8c2f98af7087a3f0426986fb1b56139c77d832e90af07bc41486a70faa00d437d85ab1fce1bc416a84ad10b226e456b8ab9159e2b942d2885690b31f543538fe7006a1abc22986f10b560b543a9884f03121d1c1cc876703c616ac7f386fb08a60cbc37882d50e6e26d425685310f32392c7248e41070a1ad427b85f90b7e207c2ad81f71d0e308c5df809b0446268242bc4951c9520a635380350d5e1f543b1809f03de215c2dd839918662c9c66681e710661a9c3a381e31b920e8c51c88291489215e01a87d50d4e1bc41cc8c3310ab1d54429c84f1dc5214628f868a909f3b4470f484da01a121a425c5990b3e345a420cd29108121263aa835f06c22c9c11982230c660234333806e908f0e8c51b484594aa21062cf8a368ab310cc2ac48378746295a41ac399186520ce1d189b890630e6460c48298a4e482a35ac3d3220d1abe3ea86af0faa1ad23b6c3c70ef2441c5ca876c903f1b9440ec3350e3d1ad635386b507462732357c3a30d5d206e014801d048920662228071090d087e3bc821e8d5f272c3578a5e902b3cb424344ed972e13b4407427d8a7209f2407c5330bce071e0e380f90bc120361f783ed0fed20263a985330e85201e3e08360900b05bc584455b888a156c24648038ea61ff631687428ab700fc2ad47fb80ba121a3fbc50d0a3e031217dc4650a860bea3facb2b0b322cba3f7c3d1170d18ee00e863a8fd30d846da8ee28fc71f9c1f287e28fcf0e044b883be8fcb25ec1af47e38db20dfa3f0c97106fd1f0609087c08fbf021c06241e787a6079a3e6c3d30f991f762b383608fb31e848aa85211ef22d1a3ebc3030ab91f5637b80348fa31f444f6859d180d1f462ca85a313dd0a0e19982828f6f17c431c896a80a714cc02940358f6e00d435886a70fa91f3608580ce8f6f00d435a86b10fa21edc01a87cd09f309945fb837f09f21eea3e2c7850e820994235873d14821c1c38480a70d2a031403891d3091203ac3e247b7806a1a9c35887d50f6e00d435886b50fa11ede1d1839904ca00d435887b713f5063607c818c8fab0e8c53347d38ef2194c86f47d1874627423a2c7790e891f3635884b48f8f1f1c6a3859d14b51f1e2d2859914911eee13283e1054500d63da86ab1bba00d43e387ba8f9718440b947c788d616b47fe8611231216341bb86a28f8b013c15046098c1247a23ddc7bb0f691f0e80684888f83046401547bb8d561eec6ee40a98a4e02a23ddc6b70f76099470c83e1164e0a8c1bf8311128115d62f285748f7f16742ca8a368f7b09943dbc37b06fe)) (q (ReplayFast.packedGroup 6 0x47cc34286890e821e24201855c83b3110c37086f70f321bf43ce843b10020d2c40687f706fa07643ca414b845608fc28040d781ae00d4844814a86331de43ba8b8c861b18342f2807d209e176a16fc6cb0c890ac63a0860d0755052e0a586b5006a035c3cc86fb05620fbc21642b18562052c3cc8795006a1bf41be837b03b2433c3fb8f9c857f04f41be42b18562052c35a42b181ae00d43cc86fb05620fbc345832f1dd23e72158c0350dc2035c3cc87951dd60df40ec868a84e71e6c0ea86fd0df6136c062414b8296035c01a82650cb21d4445089830c29052e3dd80d78296035c0b1c3a30742146206bc0350ea239bc1af865901ae08ac23d40d7806a196406b879b03aa1d440318e6f0e120d7c3178e4f02c61ee432c85bf0a11035e7378063006a1d4413980d70cb645c41b68743047608ac21a843f0d26058c39980ff07020ac476382439f6a06fe38184a881af052c1398e6f0ec6018c01a8751037e08ac15f80d70f02090c49a87b881af00d43a88e6f0ec6018c13981bf057e1d0c11f822b089603fc06b42bf847e197433e85bb1f8e3c4c07280b723490ac61f385b721a61f9a139c6ff1cde00d46a2814b1c9e149403182bf0e8e0d7c107816304e60f6c1f389b50b0a236c90487470efa205c41f82b107420fec57a8b1505be2cc215ac60f02490ac61fe83a1175a0c945994273806a39bc727806306be058c158814b04e619643c0867f0f2a1c1c31280b303b2148c1c08eab0a1109ce01a8e6f1c9e0d7c11f822b04e6112a158ce25006909ce07f837c84872d3c18c80bf0e01052e03180350ea21b8437b87990dfa1bec73780c9037e08ac11f8733056a052c1f7880d0e3e3dc4243867d1141052e37b87510dc21bec06486fd0f321e5406b814b03b244a43fb8273059906fe1af8e6e82971d4433e87430dc21bdc06b80ff00b20dea031c0350732052c5ab8531037e018c2488579088616ac7f38b5d0aaa15ec16a8ec10b020f9c1bb864f056106fe29887510cb2335470f830d09a5052e01a875100c6052c11281bf0cfa387c32041bf806a018c0a58225046e06fc3a8813f00561a3c90841bf806a018c0a58225046e1d440df867b00dd06fe0df80350af2107403184910732052c11a80ab0af60f9c1f682310b0204cc340853d0c9e0ac41bb861904850dde143869d0d562ffc24a8c22837f00d42bc841d00c612440a58235015615ec1f383ef07da08c437391990a0a04cc3a0865d037e090a158c2870e8e24845b286ab0751052e01a8063211200d420e857900c61244055814b06ee0fb41f783e705621ba409989e3027e0bcc23983310d850ac61cc8579083a00d4031849101560a1c26487750296111c20d87510e8e04442c090d90a4a1d0c33c868f027e11cc2fc861911e612fc44e89f1056230821bbc579006a018c248841d0156052c223837706f916068fe86ab133515e601a80630f32114c37d842d8dfa0cbc16680c4883b00d432f8063873200d42bc8063083a16040c88605085916161e883c715e21adc5c745818af2018c1cc835f083b30e42d8431986322d3a031c579006a1b843cc84530df61bf43fb80c50e3e038c03180350dc21bf42bc879908a61fdc38f86fb018a038c20e4579806a1d443b1865908d6387c55482670c8247cc32381f088e71a0c0998ea308e636b21bbc751027e04cc34787810e8616043ca414b8af615e409f8377029615f603882a28993027c35586ae837f18643108ead037e13244f588431356040a2bcc57b07de0fb4248868519f21d041218621018a01cc15390bf0af2121a121c2430b1d15ee248837d027e04cc3c086e70f2a2d3c2c2857b0186120a18cc319070102ae3cd8ffd03aa0fb431780ab0e1515e62bc848c80c7111c06b8751027e1a3c3a1858300c51076575848d090e1d042be841c8a431e6422986fb0dfa3bac06244db865e14847ce44d389a647cc26d876d04ca2fda3b6c65923e61a046a684da8c931844324470d8c3240a235cc4430d71155611a85548d7316cc49885570a6a14dc30a4609a03e475c30446b587320ea43558c328d5f375c69785a514791a766018287092a309a248c7510db645c41b684910a261a4a32fc6590f09185611b82250055181633d86468b7f119449e45b1960e1aac58545578d0a1a243a085568aab1a141b1865d0cbe1f02201c7410ea2028407b8145017e075c2014519939a1aac4e840c3816a030c29142bf9ce21adc15f87f48a131fec34245018c5a393a26dc7510d021e243eb44d38cb2113c401411187320442248c7510cb6387a225c6410d1e1a02216c13f01ad10763a880a08807197c135837a87bf32bc2cc8cb2869f2b5c0ef81e314ad0ad63a8868f0d262baa0c8c6310cba191a06bc37f06fa124449a40398a3214240624035806a1f5435780390f421bc437d81910a360754197868b00e60ad406b834f0c0a1e4c2018e18869f16cc28d877f069e386206bc0390faa00d40c886af0f4207541ef86050f26035c201c01f11350f7e35380390faa00d437d81910a361abc3d081d5065e1a2c03982b50b661dfc3788835069f3b8c1b0831f9da2183a0eac3ef0c2a1e520c8c039006a114c34586110b5a1f62089c7bf1b9a345204dc3d107a62a0a024c049007a026c243801d100101e603c8d170b3a28e203cc5a30b2a291201cc039123a) (q (ReplayFast.packedGroup 6 0x1ea41e88be68f53047c7a7442d8b2213e43d4876308591ea627c87550a62256c4b3880a88971124593828f00c6112c04681d923f61ea23d6c23520c9112e593809b051e13e43ce44498136112c2c884490be21f2a224cb2701360a3c0f384f90891112e593809b051e018c22581e703b241443d4c78106be083c11a80d721f20854455872b24391e061e883c71709112e593809b0eaa13e4225835f04663af40bd87a88b830f445d3444b964e112404d4261871e0e8c4ff40d387a60f1c4d8409b851e2c9c130809b164e0234069409b851e2c9c04d826183ce112c132836106f60dfc08a893e83b30f441e38b8c81370a3c593809b093e16441af8361044608cc31687c1086641c204dc28f0f7e2c9c04d816303b2005c13041d9964e034e14787bf0f39026e593828f0f7e1eb404d83d1211200543e7409b851e018c3c085c10136196411a80d324260d8c29281d88b8319b41e883d3150229f42e08a7e8f7f09943f147ada3f60a3c593879d87a20f4c1c78a788f030f441e98a848cf319e42ca85a3142d19e650a859d195d13b637580891af104b62f486788183203c25580c1025a13b23bfc32b053d1c067b48451809a1142147cb2721120a3a379c5370a6a190c1b146898d1224c22efc7630bbd10b60468591085a01b2147c6f7051e1ade132837b06fe075c27c86d8851f0a3c0b546b58a721a52340c26506fe1d5409f80bd0c850d0e08c856e851f0d0c3de828e88231644326806c868713e4147c28f0d6a1a043aa808d02ee17c43838fbb0686221c376819d0c72141c06280731d9e021c0bd903503861d0c2a184110816121a340c28f0d6a1d5435b80630ec61bcc2f88fbb0dda143c18d89b50d011bce3b1806d0b76373c37946b78e0226d4031838f0efe0f5c39586b68eff16442bd85f10edf1e6c22a47018bd619e2147c6b50dce0a3a33cc46b0a7219e2373c76f06bd11262d6842c87d70fac4d38794878b0f5c395875b0d6d0c6e3cd860d14a211248b0428f878a1ad40318763051e0c6c28785ef20221a0634085df07ad0a3e03187790e4e1cc43ba8ab319720a3c50f431b80c61d8c373831b0bbf0e3c24045c3871e177a1e2c6b500c61d1c1e288b711c6170c380876d871e15ea380c747116e238c031876917e61cac3ad820f1462443c40946f38e8e22dc471876300da1a043b445c38a02170c3b446e78e8e236c45388b711c61da4394872b0eb6170c51880ef102628040858aa08b871d6c3958c691416170c55246b786be0d84107810517e60a6c63446b58eaa1a861af8361044608cc08c869d8c5a1a52246c5b30a1e10f482f8483091a34143d784ca8d13111421987c10c5a320218cc7790eea0c646cf8ab3010232a2341c3d70d031d643ad83a314090f160f787790eea372c1e28a1e89831e243a1860f0981142631785088cfb023421a449f87a2127a33dcce50d4e337a1d4c3cf138909861c783d116f10836130820c86ef023406b406386ee00d438a9089006a0ea435880628b6b2c8459245798bea15e2069c22b01b9033611a836301a619643a880cd04c21eaa285c707033d00be0d785b5005d11ee30687070f361c2434d43438a164042176c2ed068503ae0758486887f16b43e542df8b5a18442aa850b05bd0fc634b8808875311ec01a816a84d314c42d5846b04d20d821b9c5b316b2417c2998373075210cc255431b8b5a11ac7fe831b087e10b41f8451f8a3e1aac68f42378c1a0dc2106c2b90419034e11b80d283d307a468d85a314910e1627d83848af715ec2cf85a51405177e33d85df18cd19ee2cf859918c5072e3ba81ca8cf318645d2906c8a3f2b9c3538ae08a17142c28f85548c8f00d464a86a7193119162cf8595182919062358ba50bc516360f18e828aab363c7fe451f8a3a11ac7fe86110b5a3ee42c6450d8a1a147c29885548c4b16ac4bf4247824600ac21982468bb70ccc2ed46218f323792302c1d70f29177e2ca8c728257022c09545db8dca40ba2eac183134e177a2aac5ab0aaa16022dfc33700e609b613682a48aab03147ff86230b1111ee2aa847b21120dda2d8c3370599162e1e883c7171516063cc8c370d1509f613e86190379001628d86110df616b47fe87d9000a1912226c72b0eb61d5c226858118b516161f58edc8b032fa464843ab8eae0eaa2bdca090b46319a2bcc11f1299155637b853a8a9300d464486a7190d14ee01a838f0746449a05dc6e30a223f9c2f9843d01762bda292c235123603e41b145239912167c6354519871e3222280cd291089136e096836089a70d7c264c2230fb912a6130898c869309f429c8313069111ee01a871488e7009c29d80b888970e3c21d443f83b6075c2c6443b87a20f1c5b64435879e0f444e1442d88d629ac48d89670b1617542c6441d86be0d840a78e388543121c35082a087fb1de43ba8ce287571d643ad8c7486cf1e6437283668563179415843a9901e382a0b5c38f02d50e863a986f286ef00d41c14063871e018a18ec7510dce3ef2112c3c707a22e3a0ecc04d0249058e11a831c82971cc42a440d7878e0f445c440638746282a01ac03500c6035c0ec8443029615540b18225046e140435a4163806a035c221814b0aaa018c0ec91f30d69052e01a806301ae07640a5816286970804135414b8ec600d403180d70696052c0f8434b8886) (ReplayFast.packedGroup 6 0x73c0f6864c911b048434446f38e5a00aa0ffc96703fe2e5a2aec6f30ab922261eb8857145d220e67082ab17911f563ea8cac8963403475a80c884db220c0d84097818a0cbc258403d85da025c01e826c8e370b5c38d829e9107025c440c0b3031d0c3e1878d3f0a06356a2f0c38d193d129e0bf85eb0a7e129c2f0481f878e2e423eacc61173e3884687466788be36221bbcd3d0faa32f2136c0b504d90cfe0c789f8861f0f1c676415989a6199c0ac881e85af0c3c19f41d986ee1e040ec82d7051521b6160881e90d70f441e98a8685e734c469f84fb19ed025604a82f290d3236c8e684bc90cf43cc6b1426f854e09bc15144bd9a7a343c25e8d5890bf1ac40e9415782ae3fe2412c5e510490c4642f8492828f0c440a3486590762cb20fac50f0dba07d2431cdcb07ad21861c68ca090bf1ac40b546898c5a1a2242ec6510ec121660f18a5c90af0e34630485190922af2425c015108121266568c6104b233fa3b0c7491105124e532838f141510de21b87610925211e4b38f0b077d21161d18843871a2aaa420ca6d137a292c5298a2114ca28bc37c89e4907325cc14d42079496297451f8a6514d228bc1038a6e90072f4c4018a6e89371d5430c807d0936178a41bc7770ef23342419d0ad1ae50f161e28bf30eee158469048298eee1de4665428997a22bb46c18d591a7a0a2468748239a7e29bc5778d6d161e33b2401cd111a7e2bbc6c282891ab51f7e03c880285cb02041724461886214142418c5508c21f7c265481f89463fe2409c8131af520662d5843308c612223d9c7b31a1d204e6988d011ae613bc6ba46a3a15a2992232c4651ed203cc35144f394d234e42d08d7487eb0fd453743d995d229a469c8d6707b213ca041cd111b0a362c0418d3e901b108469f48039ace43cc69c48018862141424347ff95de34fc6b68ced14de11bc6bd47b39a7a36242778d8287271aac3588a5f0726324203bc3ab12861ecc293807717611fbe1af82270fb91a7e3aa82b50f3e1a7a36ac7ef2169131626282f50daa46ea3d2c661077b387c3d2802a8607023416183bc82ab012c757874306061974122415182a205523fdc3ab07ad1fe6013801d02491fd67f483628fdf198c33288068fcf34740988c708fc7306c63e91608fb30aac39047d7949635240f08acc8fab0aac5d7479f86be0d840258e9e8d3f1a7c1bf44fd89fa3c321dbc3cd076d182608584ef8d4a020e3288082895716b4304418783aa1794204860d0c0613bc255819f004e061a204c3e708ed0e0e29983830812178228bc0cf07ad09f63cf827c81273c7404985170c991f3e2f787ca8f7f1d642cc83d6889b11341eb473b988a312462581d318851b0e6d48c688cfb13ec735466f91c6239445281b6860b1e6c3838887060a03121cfc539073d19162ca85d08c4717a438644e1883613822bdc7810b3e15961e387ee8aab175c1eb43a78cb20902174ca47074e0ba2292c645180e166460442b7816e0ada275c3c314e60592270c20f01350e0e299892b172d005600a88c0860f1e6c2f6803320be3bbc21e850f0a6a135c0e7864d1f663ab42654015871e0e8c00a8307141500561d1838f002a0e0c501857b0ec6120403184e1135e0f4c22f8421140213a62f7843e89c30e3c00a83830af61d8c10a848087071384183c7630706422418344e1871e0e8c0318a0b09c20e0c4d783d3144913868fd838289b30f3c1e889d488770f4c1e78a94881727b42cf89f2802b005438a43538cb242d218fd0170b1d0c2e17c856505ed0b4e08e81170d1d086e626866f001500561c780151179026e16982f8802b0e0c147838f002a1dd4031831f07a6192200ac38321120e3c185821b01360e0c1a9828f0eea018c00a843b063d00568288063002a32545bc83d107890c2e1c7838306a6102c185843b051e1dd4031831e86170e0c1a9840b051e1dd41c78063002a0c2c5bc83d1063d102e3aa913086a70e0c147838f00c6086c046843b0eea0c7e1eb83a30eae2832185c6e10a2613aa17fc31f02490b3e2aa84e90d96102a145c3c707a22e0a138c7990e7509563cc84d8842b17c421f41f98c461b0a04dc8c103f20c2c031838301360eac3b488e90f620e3c10d8255043209c43cb821484e332545808b7884ab018c1d5876911d21ec447188710eea1d1c1388e2d116e0f4412a823516f109c662f8b0116dd09561e8836309c22dca10dcb27070507e6031828b071e0e0c04d830b03f20eac3b488e50eea1d1c1d1922113ad086611a8e8c83f30eac1a982710ec60b3c1168283066624dc2dd8e671cae396c73081f905fe09543ff87f904360864213882086170e3c1458a3084df0c2c13744eb8a4a04ca225c6e11d2d01267c980488517112c1d580630ed223941c788bd0eea0e0c8fd86490e8e0a2a23cc47909d510b642f842c85a31e6416846498ec60e8c67845d78cfa1e1a205c79b0c91074e2cf85d68317074c0c5423d881608f23d4c775050d0de62f4837886eb03a41ba4323804e0c8a0eac79b03a90a663a3829885271de414947218eea381a0dbc749036d05b63bc816c801f021c00742798bd209e2067c721019d05c63aa817083f71d240fd407980f233ba325c64b06bd1aee61486ba88970a3c1c14449a3a226dc0f28ad4885b26b454a428f851e1d8c04d8b270892112c2c8842d03ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1141af82230eaa05ac3ee81b5a2ea1cdc1f386290c1505ae0da807706be083c01a80d782d6035c41483d70eae37720b5c16b0e521c9c3ab858b0ec105ae3b490d711c622940b541b580ee01141af822306c2046c08a875502ae08940ee81b4844b25e4211873e83bb1d5c3ac83a3148906d610780350ed2238c45f81b50746377450e89e1037229820dac76911c62294369867282d7089406b90ad0b15055e1af87550ad5043e13c84a506c6088c0ab8741185a234c81381b4808b087c03b8045019f0a5c39b81851dc5011603b804503ce00d43a3816b11c6448c3b48ddd0e521c9c3958761041e0d8c08283a3053628e2058c7111de2418a022c755019e01144bc866906be0d84057c2330ed6126a022c0cf03ce01dc01a8755008a11dc0ea80b10b4e0f6c1f682330f720d8c317824d020a29440ee828b021e1d643ab80af17690a2e3b483d711d21cbc3bc856111661a6465b426186be1d54170421f8dfe0a3a0b5c8a510e222dc3978779105219cc4c78780816302c40b540cf83ce01dc01a8747019e238c891876907fa1ca446d877d114e205c1af820f0ce6336c6bf8bc7067a35f2067c0350e8e229445b872f0ef21dd410f86731972083c8878560808b079c01a8747008a448c3b487290e4e1d6446d8d4b1a2e229c339898f019d01160f380350e8e238c47488b70f621de43938261008a337c5808b8884c31d1c47188b704c21c9c3bc849319bd09863a388e3116e1de4475889d006a09842b0810506c6083c59e8ca719a61634558426199662ab42c68ca282d711dc0ea860d0bca0fb4827860281631d540ea860d0b4e1794301824122ce088c51540778eaa005413091fb09a618a42ef80150eaa02c413084d30c520d7c37f83ab23f6088c03b823308f20d84082820f0f3a0e140b5876911c60f143bd828b114a41ec33b838f18b61084279428b8b821174483426186be088c1b08077111a02c41af8223002a01dc119847906c206de2758755024a03ec21740b180ee1e6c00a87550dfe02c42f88393036e47ec130859108aa177a130c75505160e1433e844c836f17c4306831309a600a400e85a88163005403b86ff0f360e140db85910aea02c433e8b5702d619243a3838f0746098444c89d7140a07040b783250a56232c1a287170bf213dc26b40b1802a01dc0db85910dfe0e140f3879b0e8e14640b585df0c2206f422c80b121d106de00a80770dfe0e140f381b716ae219433e87fa836f01dc00a86ff0a320e140f3844d09d21fea03bc0150ec601dc0db82eb02b2159437f876d07610bae00a86ff002a1d8c03b81b705d60ca43b681e7070a1d1c1eb87570eb62dec3328c98870b0e141c78c950d5632421c2c6b10d4e0e3c64c432983ce00543bc87270cfa19ec10e8329099a01163b490d70cde083c20d8ec316b63e44022836286530f7c2ca859f19810bae00a876300ee079c0db87470a3e0e7c17588db0efa229c3f983850eca1d9c1c786c30a461cec328853b01de31946338aa316e205bc194453b98a2054c62b43858ec60e1422642eb8eee1de43938829196219ec65282eb19910e7e1cf859107630ec429d844c87631de42a0439f8c320ec41cf87830c0a06f228fc1e707561d8c3a385410ef222dc47185c30ed20e16681851f0e8e0e3c2a483850c8d150633d838f0e7506de8fd80150dfe150400a876300ee06dc0f38fe70a7619f42da87fa8cf7457c33d467d8eee1de41c78c468a8300543b180770a8209a43a3816b0c9214ec13081c111960e3c1d18a0913ae19f45004541802a1bfc00a876300ee15042dac38f074628242cc8a048a83079c29d86830a331de413041b7a3f600543b18077113e00543b1807703ce0ba40db85910f8e16d45ac841b04c21de426385410a310ba63308808836f00543b1807703ce14cc2f387470756192429d876911c623ac47288a50fd6227445e81c1036e106c2ae8105071e0ba462446f58eee1de450c859d197d1bbe2f686f50ddd22f63a388e3116e1de4266489f8bce16ac1d848658b661bba3cec0150ec61d541c980768f031ddc398854b19611a1e30685a700224582145c79b002a08940f380d70f020e4c2f8828b0ba6164422a849e8acb227c2b280d70f02074c14544cd871e312a249ccab19ae32ec33d82ea88f318342f288250b510e4e36e8fbc80ef1bc403b41e38fee120a03bc75503c647ec1b084d3020a129c314806d08f21bfc0b5839307a201da23cd1fb06be083c0b587550c5201b45f98492886f08cc111847908661a1a1f9c17f099a1d0a0f1c79d03c605ac1af820f09261ac459e88cb07e641a2188c1210f821b7421b41e38f3a0d7c107849302d60e3c32483a3062228244eb81e3167a2192249c3a3092516e62dc87910ad922d61c689e49163077c0f28ada915f43cc2a7842119fd22b61e88bae84eb14c413a87c119d1073e3d0851b0b6617b40e7420b89d6082c0b2c91b058e0592451c57f10110b1e05f82c714e5224e04d841b09a90fd6210919d01dd020e1fa808289e700c45d443d989e60f645e6466587a2460225ec89309790836332820c914334f45d78cbd1c4231c231ec63d0a1e1bb244fc2250d62035a44dcced15de32845378d3f076e35b244aca651a6a358c6708b1115c5224e1e98aec912317cc7d1481f87a2207a447c47f04dd07b61c68c9a839f) (ReplayFast.packedGroup 6 0xa74724451185620902280c4f306c2046409088a2884710c41d588430846215a172ca6f13ca28bc53289bd064a0b92279c361020a13cc37884e51d7e2c9c0f38031106e0a6426b84cd11e6236c43b88a70fbe1e5c85644f386c21d5408c812102d60d8409081190eaa13cc77085510b2513ce1b08b2706be088c01881050272357c0f3888d09e506fe0df86d689e707bc21783aa89af353c53288950b2e34d2266c3c514dd0e3e018838f083615721b2ca651ac6338469a83370a520d92105c20b22420dd600d816484ef0b1c0468ebd0313213c0c441bd906e0a6440f88f30efa21dc41788a1115e219a0d4c799035206c40de878906ea09da25ec4a703ca35d44198d7a894f29bc3518a68894734d46838d4f14ca360c6c08d63092a43c432a887510de22ec76c86c91c6245da12bc77704ae359c3528d6289271d2c2498a3e893f0e145324497989e325c5c08c8521da327a0fdc83718e2349c68e8d391a6a32f4450897d069a20bc0fd44938e96349c69e87e719ee12546dd445d8cea42ac3288d88871f0d741c78eb288b329bc5178a69147e13bc532445591622b3456d8ad30b364202226cbb917822f148f89080886322d45c0442f90a207bc421842391621c4a209c6f110961bc41448aed08462b1a144c86b03be104c1448d27175e33dc65e897d092a05bc04085c8884720dc2098aab15d22af45718acd156e2b4c3af85970601104e08580010272020442443fd839e16cc15b43df950e2bb4574832115c50f1657781df10050ec657486a515c50eae4f28a2f137a1c7452e439f95c6325c6b1825919c10e3e0ec834586ba1a9464d838d14d10cae8df82990f660d1432983c7116e236c46f832b119621cc45c88af092e33da1c2cd351a9e33844b9859706cb0f1c14d434394ca34d46a78d830b2e0d0a1a2cce7195a13bc65e43439a6a358c6c090f32152481a19bcd350b4235ca04ecd071ac6353c6c1809d1ae50cae263866686531de43ba8cea81472f440518e891789073625e865305320b1445b88df08be232c45c8497157a33dc3e68888837b06f40e68794858b0f4c1e38ab685772e7c5e68baf09de2f22145c77d0c7e20fc40b8365014509be4f28b9f150e2ebc5f386091791095e3bb872f0e6233fc6b183f51a4d087e0f787491a9e11245328257192d07a65fd8bc483b32184537405f80be069444d41798efa205c4178e09172239a45c04139972227945c08a8704b22f02018cb27006100be11684ed01220be417b832b057600bc2b384a308621452017c5f7005e41fa079c02b036603dc2c440bb8fea00fc13740778c3e05e2018d089006101167b48fd6806300c437b80450062333401880f3017604e401880f30eaa01dc1b081150ade1b8c2888431122627aa03bc13900ee215209cc03101e602ec01880f30ec6076409c806c83b300c407986e3008a07647cc833703aa1a2a0ecc0f3006214443718045006a1d8c2dd8dcf03b20d8408a856f0862120c62a89ea83b3079c17540f3808a076403b875503d242d410f859106be088c3358f69201a03cc8c4879306f5087e02281d903d201dc8fd889f136a079c01a835f041e09d20f4c04500ee07643aa81fd04be07a410f835e83d3011403b81d923f6079c01a835f1f120c6417541d986be088c1078077008a00d4018875503d20a2c1b08225020a027c2f8827a813f26d40ec857b013d07660ec827584ea0f5a145c0770eaa214c0f4409f813e2174280427b8a36404213ac7290eae1d846ee41e9808a0d7c119822300ee00c43b1875503d20d8408a81fd0e02044e258805d0226121a0f4c07706be08cc0f441fd92823b443dc41c78cd6388a05dd1fb0175044e13d848880ef1bc4018404580621bc400a403180ee00c40e38077006247ec0228591006a1d540898b57216a193c1af820f044608cc13a81fd05aa213c33582610d2640340f389b501e61d841bd844907b61ed43a388b710762cb4772411380ee00c4022875502260d7c111821f84661ff4768866b081a104c0798940822701dc0188113044608cc0fec75502d6009c403411380ee0a2c018c21f006201dc8ba8da10062011403b876303fa0d7c107822302260b144da8077008a0d7c111820f0b2200d43aa84d300de403432791890c2215ec3b0850083fb00c40f4c75505fe0d82089c7630cf207f408983c1065207a219ec3ed1e91016633582408063011403b875500620d7c1b0822304660162170c4a709a501661f3873706f60df407c805917aa403407940318eaa0d7c170862909a61d8c03b8045044608cc16285910eaa01bc3218741027e1624308803085c31d8c03b804506be088c11982c5041e00d437a849f0226217403c42c58b2215d403686190a7207da018c0350ec61d1c35789db0a020e8c4d9803111962c02018c1c100621ddc50c40f38b2203ca147c57f00561cb436b80d78e0a0b12022c077008a035c0e3c265051e19844a440d7808a01dc3aa80d706c206d41a140d780ee01148fd80350eaa0b841af820f0446071c06b43298556257a0e3c5e70a6620241948423038d0ca640484e71da21a4a170c07705c208cc02287551aee05aa189c673115223a40ee876885d707741eb42e180ee0114145c75506c6048408c816b8afe1d0c4a4825f0c59011603b835f008a09941bf837b03ae1a0436c404580ee)) (q (ReplayFast.packedGroup 6 0xf741db403d9d7e00f201fc2991072237469c8d3500fe34fa01ec03f007a0d8408a835f0466088c59384d30eaa05dc0da814300aa06cc314900d011a18442c74055806200f4593835f046a0d840828223007e47ec3aa805505c63af4046825d034639e425186ed02c216444b54055807e00f43aa8b2709a60d7c0da8361006208d408291fb05c21bc402a829906c204141af820f078212040d283d104ae2374454838d094d015622c838d065a325c6308c9b09de328201ecb271d7e015401f80310eaa207c01e833d21120d848fd835f0e02046c08a820f0446096c07684530df6134c3fb80c508c6462a01ec35f046600c411a80ef103e083c02a825b00ae00fc3cc827d007a134c01384630d7e11cc0d48591020a06f2077c0570af200fa02bc35f046a083c02b803100aa0ca440f803f06ba1d248fd806d0399015e02a803f0eaa17c473c805721120d848fd835f0e021bb408d8115044609ec076c11303f9015e3aa803f1cf21e6c02a803106be088c11a82330dda0d8408f811500ae184437d86fd0e321a6a02bc105041e146c18d80570b221c04258822880af07ec4b9854b10ea21bc45488270092015c3ea4055807e01543aa835f0c52132202ac6f1164e139402a803f00620d841af8105023604541078ebf02ae207c14c883711ba03b44548ea5094e0e1414e907a81db0a6441b8289093d01568fd803f807e0d7c1198055046a0d843aa80ed01de0bfc11982230eaa15ac0c2849a81df3afc076803f164e0d7c119836101de1dac75e40ef8de200fc02a835f0466088c23c80ed006200fc1af823505322c9c4358361020a3e242dd81ef00da0dcc1e288131162372414540ed807e0d84593835f04660464130822301da0b1c07980ef07d216fc34540f381da00fc593835f0446201c02a82350eaa1bb468c80ef0f221cb41b840ef964e2762076c35f06c208cc08c88a300ab00fc1af822306c208cc02a81b3164e13ac3aa909680ab3afc02a803f06be088c593836102ca08cc0db4055806200fc593835f046a0d8427582a904460414119868910d63e241b981ef041e0a5c1428147043e22c402a87771b72370c1b78c8480ab22c422a844d071a015463040b98886155a057cce715d205b46b3403f964e1d5401f80af0de203bc429803f015e1bec5ab83611abe07bc05c833d08a60cbc062850d00e603b205cc361007e046429885ab0172118c2b740ef8df61e6411a897508961b844df804d081a3bac37e851303f2160406280f307de223a057cebf015e079c01880ef21121e5c12d40ef806202bc19482d903ce00fc298889f211216ac1038749116e20ec1b081051abe04841b988b101de0cf4137802903ee07e4039881884df0d8408c87c10c86097c1bd83db153a0a7a077c1e70652081c3a488df1172209c3ea838d092d02be2728ebf05b200c419c83611abe04140f3803f00360dcc07780af06bd03be14c88370ffe0d941ec88b711e6237413786a50ca2232c43b88a91cd60aec17985a101de340215dc8af05760bcc7354339807e1d542988361023204842c942d9807e2d5c30885ad06c23b8c3cf80fb0b110a767528d030d4a2032144c8f311ba21dc45486750e6a19442a68d3884b70a6419488df11ba22e4454824b08ba3a948568d8d1a22456469f424b9b0636040519206840f079c6838d8319c22b8c6b180a302de125419c41cd90d2237c41387d50842228205dcd8319c2325c7458bc88147220c6c1405788421172024cc971b0633847108bc8807f3afc1b08755053a02ec024810b00362c9c6af8105030e07bc0f3803106e616ec0518799211207f417f8019007e071c12d8056814702ec14e8049030e1d541b0810b0b7601b40188105164e357c0f3837303de092c1038235116237147228e111c860b64051410b81821cb440740499d7e0d8414e80310512012403685bb039a042c11685da839b16ec0368031065204140ec810b070e11641ae83450399042e0f7810503ce357c1b984311086215c45884de80930d8405d828903de00c408285e70216095402481e708450dce0f783aa82170a7401883610512422459381ef065204140f38d5f0756042c42b428986c202ec14e85e50c1a33d414487f90add0a263cd837281773afc1b0829d0eaa02ec0cdc01b0ff23a9c3a190890cd502ee018829d03362c9c1b08d5f020a02ec3aa81190242250412f84b10f8218b43968f690832197404e41c786fa24ec3ca409d9082079c0f789b5116202743a488df08aa113445c80670102343465681b91a1d066e0cd80bb053a3afc0189089164e04140f38d5f027210bc420419b81760a7475f849903de00c421889751082210c458885701020d8c7c4896f1c1e0e3464f82ab189d042e1ae87490862079c0ec8345064a385c1c684fb191d02ee75f83fd21120a743aa80bb03fa097c1b087f9038d02ee01883fd21120a7408581050036066c11680ba8337135c0f38841027221440fd842112e6153443c87f31086077c0cd410b806242241fe829d0932042c02f80490825042e0fd884103ce0a644da83df11e60a240ef810b0fe245ea1fec4cd039f0ff403981ce899b2c9c14e90890eaa1bb4278447d858a397c46f429d9d7e0d8428084e509e61bc4103c105164e00c4266835f046611f43b5879f185607bc03685bb040e22c415d8057064a) (q (ReplayFast.packedGroup 6 0x9c0828ca102f21b046b840a38efa20bc710834d07222ee203fc03102ad0156017800d0f36010c37f803102c6028c14c81a5103e0ca43be882f00aa228403f8157038a0d345098aab09022c4202ac3c100a902be6758a0f14da2bb412c8d6a81470034017879b00861bfc246407f903e0ca43be882f00b2055c155816c80f3003434b87550d3a1d0c11184a8805f2c9c0174059938e283a017c00d0dee1c1c0188755103e1bfc01784ad00f239e4376823523e61eb41b187e3083604142498058805f1e6c383802e80f300c400690890dfe212c0ab838d038a21145c08c61192e327c37c8c7a807f15d431e831a807b1784536402f8c1a17940cf83ad0f29003675f800c802f1ddc3bc8a18801b00bc0068b270eaa005c0da84d2802f00bc006835f04662c9c1f38737026a0982006cb27007a00bc3aa800d0f321b8c3c585e909fe0b6c00b837506c1005e378800d964e00f400b85f7001a00bc01f843f011900fe2fb8755072618a4127803f0c8618cc46b403f86c6159c3c78302802f2c9c844800d005e005c01f803d0eaa213c03c807f0446190c13b89130c4501fe3aa836301ba1fe4077837480f317bc167403f8062003401e821d007e1ddc0e2403f801a1d54844801706be083c018803d0726087414c886b11b6229c43984a706c20414196838d038a43d4647401780fe0036593802f007e4224018800d007a005c1ae403f964e00fc00686e7005d00fe018886b001a4224017803d007e10f40578105108e087c02b835f041e3af40b488f311b61fc445384bd094e0654422405783de1dd45368d59193e0bf42b4403f801a00bc01e814704460d843e08165094208da006c02f007a003401f822d0122052201fc02f001a1d5401e8393007e16ec84482990bee1aec0bb805704660d8408a86330afe21b42304057807e01b42dd80310eaa0d8c09b8105022a15fc1f9805700ca22b452689730a9621bc43d83d117022ee40f489e480cb01b4479883910fe31c451f8d1d1a622fec693403f886e4192006cb27006242244358755007a00bc1c9800d0b7601b41b08105108e1fe400d806500ae0d7c107803e80cb17a4252856d04fe16e42ea82c10d2214140268ec280af1ddc6df8c851a8604c4529400d8eaa00f40178891087a02bc00682bd0c0e13aa006c75511220484188800d0586129427540498e9636f43f38a3e805f2c9c018802f0652012401e805704e2066c2fb8755103e01e419e836121120d7c427810502360a641078223087e1f7434981b311b6403405388a70fb6129c25e85051002120c032805d0b220dfc097816680f30d7c0cd8143053200f402b8271005e00c440f8329041e236c46f88a71172055c253838d1702326c0dc8c9e80932c9c017803d00ae09c40cd803106c242241af8105041e01e43aa805700920d8408a811b06be088c258802f211207f402e833d007a09c40cd830d0b761a4c244407981e60a6440f83290146056419488db1072229c85680788147028c1a14049806200bc01e819b06c2050c19681570092041440f8329039a069403681130861073619689730536120403c834d08e10716642838d14a50696287831a82b306941874049809220ac12540f3997a03cc69c402f80ae00f43aa8393005e05620cdd1fb00af015c0cd86f1038a050c42a41c5954e00f20cdc03d00ae1b8c3cc875517d6015c3cc83610de207143aa819a838b13fc01e41bd8e5a13420dbc7d302ad06a614c8329197a31c41bb847c83470e7c5324057964e015a0b6c3b902c320dc156847d02de2aaa0abcc4f071a2882087c779151503ce5d78d351a7e34f419286a5064d02ce5638acd20ee2b6a02fccbd198e41dc66c4059906e236c3be8873105e22844b9854c80af00f402b814300b2017c10e885480bf01640a18057007a00c43aa835f041e055c2f78393059d016603f805780ae079c01e80310eaa0d7c1078223046a08cc059805f021e0de402c405f853220dc26b805f02c23ac4253907b19ce2ba469c8d6700f22c42059c03d06be08cc1118755087a02bc08c80b30de60032059c35f00ae00f421e80af0232250402e87550466088c258833d038e0fbc400802a815f17cc2ae405f95de069453781df1045015e01e80310eaa050c02f80af0166083c111805701e6055e14c81e7106e1ffc0ab83d9139e236a059c0af00be00f40b685e922c6136c06e80b30e3505b60578031007a050c02f80570532079c41b80ed0ffe0f6446e87b102ae1a94580415794ca0cdc44a40578b5a015a057c05f00ff3f9c01e405f8062079c01e807f086202bc2dd806d00be0d84082801b185209e4165811306ee28fc3f38e3c80bf00c403f8143015e01b40f3883700be083c1b1810510720cb2057c07f0286079c01e835f041e088c05783790f82133a057c03d0be600c41ae874903b20d1441b8761071e1944082834f015d01fe018814303ce00f40ab835f041e143c02f868700fd017e14c883709ae017c75890ad03da129a0b0c4d707621a946738d391ace01e45888a6882af00f40a38233012716cc0498032828f00f41b1812101271e6c2f7843d0b660c1c04981f48287086401e411386521d2c46f88b90a06355466381b91ab103ce10e837901df14e480a40ed97ce015203fca510d96071438540578bde1dba02acb8117222a1c5d789e51782) (ReplayFast.packedGroup 6 0x434c1c090ef12f218648f083150da2459c3c186170e15006e01886f700361d5400980030062099c049835f04721e941b0805d041e00fc006804b05320ad4092869f0f3e1d043278dad1482007c2fc86190b2207bc02c89b502a2034c3d387610892441a025c2670eaa012a049c0030062006c1b0803f001a1f92025c0bd0f8100fe3aa865906a60ad411f835e8037004c3f4800300620d7c00d82270eaa02f440340318006004c0068031007e0d7c1008ef7009602cc1b087f901a1012e0c8813f06f900fe0188003216a14c410480ec80630d8400180130eaa006c1af804b044e08ec1bd837f07da04fc3cf90b50afe19ac8068f690a6216ac0fb8489090603940fc401b86c2000c009800d0eaa0d7c1bf813f0f3e14c40aa40038026189c1b08013001a1d54001835f0096006c092879f01f61bdc050401b8dfa003408c89410dee0d2a001c36100261d54001801b06be012c092879f01f603d41bf40298a0a122a00dc01306c2000c00d800d005209ac49a80bf02be0df2014c361001a004c3aa802901f603dc05040299282004a001c75506c200a431d8003007e0d7a014c3610232004c0068755006204c4014403186c20464009800d0eaa1544014c35f128202841a580bf02bd000e3aa801306c2000c31d80290e821f0413387b88053000c1b08121023205c2001c093005204e4006833b06c2048408c87550d5204c40858eef1abe027406680310e4a000a098c1210a6a154c06e40cd9abe0274066813081270d8408c8755012618ec09a409386c204643aa80930e8614d409ac63106bd024e009813706c100a61b08121012604d43aa80290bda1bfc445413586c204643aa80290c7604e42ba8e4f047a18c48f94029801a0d8409081390f3617b4014801303aa103c3098119028a15d43aa80c9026a08f424441358026003409a413986c2048408c87550aa204e466a869c82730d842a8813902420d7c085c00d0eaa3f5204ecd5f03ce04142c9831902160bac04e413980261d541b085510e8604de0068402826b1d5405040db9f8e010602080da8263000c018c031138104be3a0800d0eaa1ee418b826a825b3ebc022411387de04f41c040f39f7e3aec17a40ed801a1d5407640ef818639f2076c0f50e6503767e380db801a1d5478980b701ca24ba066c705191902ee2f2843e8167003420e4075877e01d43ca40af9d5e405203cc755044e08e42f586df00f20e6a051c1bb01b500b62f5817d005901fe3828703018901e63c685a880cb2c6c58a8b19162e217c589405f808e0bb202cc0630ffe016402f86b314ea2cd45a289d30b422d144e98b4103c22c3a02fcae31ae6358c69a846f14c9016658e8ced0d66338202bc5b3060d015629787a2809b18bc32640498842378a01fc227100d00c601885a50b322772018c9df0b3a2eca014cf2d04063c4a00ec57f037d004e006838b0e2a003600686b71d7e1d540068013017a00742698028803b1d54006801d002602f430c8031078644f42f14031802614e430c800d12ce3d32014c01306c22c9c00e8755001a02f410586610c1e15ba00fc611063d004e006801d0eaa0d8400981c3023605dc00f8d5702fe17ac1f9824107d2088c106808d033a142a00fc755001a0d8400981c30e86045408f80450a862c9c01f801d011a1d5400e800d0e5a00a40bb86f71cf2221c1af82350dfe246c37681a10a0e132a009cb27006221ac1b0801f002601342dd8c2900da012400d8105003a00fc02b891b02d21df447987f310ee02cc0ca81df10b10136006801300361fe400e879b0c1a221c1f58825060a18bc015864300e6294402680e70541004e006801302320fc200fc361001a00743aa801f0ff2006c75387430cc22c9c0b2401f8eaa1a84006401d9d7e007c00e84f9001900f609083a0803f003400e801f0a72186401e836100aa04b43fc908908d61904228858f2292121c37f85ce80ab1b54006403d8c320034269846d0691007e593801e805f20dc1b2401f803a00343aa801f017a134a00fc01f006200bc40f8361020a20dc076801b031a07bc01f82cb21120a640d4877d11be23cc4178ed910ee055c01e82ab038a05842008e3f0a5217147d590f2803f0d84082801d001a00c45ab86ff003e085409c881f03460a640db80ae805f0074134800c803f0334006401d9d7e00743de800c803b003400f8755005e134c014801d0cc60902017cb27006200bc02a832d0e9610c40f7806d0b760b1401f8329007a236c4398059020a006c02f850305960aac3eb8e4480b300c402a832d0e9610c4162803f007a25d40db835c80ab47ec5938031058a007c844802f06ba003402a803d0ca6019437b805880cb1d5400f853300aa1c9408c812100f101660f790890062382c27384cf03fe11fc20d890906c6083c1724055803e0ba4006401f801a015402c826506fe250400f879e80b300c402c8b27103d0166018802f00aa0cb43a588371c5e019202ac00d00aa09946bb894080ab47ec018802f007e42245938837007a0b141ae874911be3b643be882f0862055c15581c51c4205846478f5d18f500fe37f800c805f00343de800d0eaa1e6c37b802f02c6010c37f803f001a00bc0b1805523f60a64018879b00861bfc194881f0dee17bc47980bb10ee0cb402c89730ca601fc0518b81142631ec15584d321e2)))) (q (q (ReplayFast.packedGroup 6 0x10fc03240418836004c0318041086a00ba020d17122ea003a017c01b0221008e3068022803b003c00980630ec61d1c01781f107c6007403e88350eae448c4718041038201ac037915c808301041eb8297006d01f63a880d50cb6113c0b585370e8501e61cc91a080df0f9c2f388090c16105a035c5e70e1a350485a405f913e18640cb404b87ce1a4414b402f8ec6004c007804b22e2017c01781f080bf1ba439b8297030a04cc0f8402f8dd22d74223802f0129006e3a3801b11c61da43938f7c803721c400d404b8096004c02f806587321f4202fc013022245c43c3806300b9012e8b880130f0e018c088804b008e017602c87751eaa158202cc3d70a2e1d5c086404ba2e20b7c009800f0ec61b8429081f0808f167c2d18d68808b1dd42c340438eb21d5c41840418732309201fc5b3009900f63a082d319e500c601484e6805f3d5c0cc8f3106f500b63748d5280530294060401d8b2202e200dc14b116d005639183be80271d8c001400fa2e20052005c5e50bb9000e3aa80130006007400d800b0e6e16dc0bd800f018e0ae434b83bd0c4d003e37f808c8017000c01485f704e200740068755005a0244007811502361a54017830b05f20bdc00581ad06120d0435a8880805f04543aa82270ace1a4c1288514801702442fb830b05f20bdc0d683091cfa313400585d90479003e0148003005a024437580130bee006c3aa8363132242140d78227039207cc05a800f01ce2614080911500b22602016c003002600743aa802d017a00f2016c01d0026000c0168361022a046c0188267128100b60018029003a00343aa802d022a047c08d86950b7a0d7c7128244805b004c00180290bee006c00683630d7a00b40a781b100fa011c1f78fa5070100b60148e25003900a6001801d005200b43aa80bd0fdd00b6014801b003a000c1af8227005a16ec1b081c30ace1d54232402da3f6000a014c003005200b40178003003a1d544ae86b4805f000c0098029005a0074006803f06be0d8408d802e807f393c29f864a8053004c3aa801d005202f4001803d86c2070c2b38267232d00a6009800323f6006c2dd801d0eaa0d8408a81c3008a0d7c4a0805d17b9006e00980030f36006c1f387370c5605ec0e3401b8006006c00e870700261c240ea863906a218bc528401b8036007438380130e120754001800d00520d7c0a7803d031e141c23d403d9d9e0312014c7551cf20d7c01e86f70dd9006e00e80030eaa39e42f8801320b247ec32c86e9063a13041af822b0cfe006c1d387ab0e1207544a0865905f6142200ec013001a01bc1af80030eaa00741b081150052089c2b386930e5a1452014c04106be0d84001811b022a00fc00e85f7002600347d2810b06f625041f78539031e00a47df8c6d035900a6009803f06be000c1b0811b021604540068fa512820dfc2c1857706f60fb41f78029003901061af83610006046c08a803f003a17dc009800d0f36010c21f802f9f4a250200ec01d06be004c001800d005e1bf41a5836106f60fbc37d8041044e09547bd81a7066a2f82020c75506c2000c08f8013007e1c041af800d005e1bf41a5837b07de04544a0837f0236042c2bb858303c500be00e835f000600343aa803f00d60d8408f87010096089c0178789034e3dec5f080f301de21342b3402f8026000c1af800d007e0d843aa804b044e007401785670a7e0894050807702bd00be0018361023e01ac00e89b506be012c1138755007e004c380811b020a0034354820f0ace0104806874101420da403c80a701063efc02f84890b2200bc243827501860d2c30e83c700c9020e08a800d067e06b4074881480f316ec146848880971d5401f800306c2047c380811b020a01ac00686a9003a0d7c107804b013e01e203ec18f238901e640f825a80d700fc00e835f0026000c00687550f3617c473c86ed0472089c177806b022a10fc4a08935038d01ae2f881af0a221b040138101015d00fe1af801300060d8408a822b047600343aa819102aa2504035815f025d006e00d803e803b004c006801d00df16dc869801f87ce0dea00ec01300060d7c00f800d0eaa0d8408a811b003a17dc36e8fa300de089c04887ef0d2606f2037cfa50f1e0dea00ec00306c2046c08f811500260d7c00f803d0eaa1c0400e807900970d7c006881b021614e4025401d86be0074113800306c2046c08f81150026007c01e857f008100763aa801300060d7c00f8361023e1c0408d8115001a00f440d9147048a3e94085804b040a0dec1bf8703003a0fbc1f689571ffe1d3c2c180d9091231b469140598eaa17dc7d186dd007a003402c9085012206c40d78175020207cc3a1812901ce03a4262800a80b317dc0a781b1010e011c7d2878f00fe0e040e881aa80970d7c2dd80da80830d7c3aa806f0b7604b406e80410f8500fe05181b1008e09b200fc03d001a1d5482c823b0456196c00f82410e661d0c013811501fe0e0408080d707de47142fb8242807b00343aa85f11cf20e4c36f86db029e00f408d8fa502160dfc4a085770f9500f60ea85f10f36028c360860d0e0a037a017c02f0656020a018c07d02e1007e36d828e80371a3c120400380260034001801b07ce1cdc2db801f0dee1b1c86986190e45007e00d80130e6e000c1b080f9003e00f4067401f8b6e1cdc1f3800d0eaa) (ReplayFast.packedGroup 6 0x16402e8777043a27c2033c399074627543b183e30f0e19b43a985311fce005425c8f890102019c01e8105088a189203dc76303e2005c01a83990746136404489f10eee01ec03f8bf10592083c3dd883480f7005c1d184d900c217d403d4089802e0e641d184d90ec607c401a808900fe2fc410786c50f7602f41648834811317ac00b83a309b2018403dc03520ae253420d8433088a045c22f84570b0d018600b803500c207bc3c3809307320e8c21689ef0eb2218a030c3990746005c26c89d5012600d44f787590ed2238c472874909c61d144f886c513d1005e009801680b73f9c00a404b8a7a10e2013cec3050d005e3b181f1002e009c02580518b5a1f12025c027002e16b43e788350096009c3b181f1002e19440458015041e029a025c02716ae005a013c0170ec607c4013826513061e141bf813f0d2e10ac2be4027808e00d43b18835004e04440e9859f0972014425a80b30095014601c801680971d8c1f180352246238c452801703e242b4234820f080e13b414b873707ce16dc157818300c20dea013c835008e005c3b181f10b563f9c013805b00a20ccc051825f1e6d009e3b180171fce12e42d5853103e200d41f18015041e0884117907b03ee22ac2fc889d004e12d4372833300671bf43cc850d0e3d009e27d8b7c802f1d8c0f88027014a099400b8283096a00cc0888065009617c42e984b90a1e01ec048821b06fe25c407b81ae809700cc032876303e2009c01a80af0ec60f4c1f140338ec607c405280170b6600cc02880a28067009c00b876303e2260c05282650b6600cc00a822f085618b41bf80f722ad009e0ee80170ec607c401a8283004e044403285d1011212e2013c835004e005c2d9876303e2014401bc0a50145009e00b85ed0ec607c43288033002a083c110822f048e009c01a8763009600da00bc0170ec607c413289830e0e0f843dd8e650856044c36640af97e2083c3dd4017808e00d43b181f1002e04440e984b90c42024c3b185bb1b9e077405781ef07c6049c1eb8e4d032638da00bc0930ec607c400b8333106a00d4049912311d222cc32881dd0ec607c4189820f053e093434c4017906a00d489188e90f62238c45286510ec607c43a484b5215a19c4107841b017e1bac2f9809b01620f8c2c381c1002e101a05fc05b002900e637584530dfa1bec3cc80391039023e131877e80f7023c220807a817b1de48ae40b38b3e448c47188e9114a26743d884e120f5022e10a800d006a1d8c04540af8ec6010c08884b5106a01942e887690ca20c4c25c88e311d2083c45287b1112502a662684f707f21c5a044c5ef00861bac01a8111096a20d4032876911c623a44ce87b1083601ec05880890142161a053c0350ec618ac01b408b822212e40e9804680d70e64292405b801a00d43b184b5106a12e43ab804709f6016c2c8876921ce23a202dc0510146016c03580a480a3022c1178071088a047402840a5804a097c4a040a38ab21a3204ec0c507de0afa01bc0370ec21de4203409387320e92046c93105021d0429b8535023a1ab44a440338b66003421e8eef00660ebc03d407f8816168c2d28c0880d7106c82b404d809a4422010cec309ee1c4200bc2bd02920224539807e802b0d7c00e8e19002e00541af84b6802b0d7c00b8093006a00dc1e783d3004236cc329808d15221d640358015087616644108769084a238c4758885117e227439b85b702d20aa47ae86c9085210b431b4015806a01ac83c8753004200dc3c385ed225a07543cd809d07ce1cdc4438015169e130c07a408d802e0f3c1e98021012600dc3c38035003a028c21d808d0a6242d42d587370b6e01d416a90ef057210cc405866a8147005c049862b006d01ae3ac8644802f0d7c00b8763097101361aa8760802f0d7c00b81ef012600d43b183e303e20e64023842d03a604443dd88350eae01341d28862809b0e641d180350e8e16ac03589f10eee1df46f187f3083625fc03a81051d22457200bc0170126004c04e8b570ec607c41f185ed006a1d1c1d1839913de27c4295877711be16cc3dd8ed902e620d42fc8de319f600b420d8587009a27a2050c1d500fd005e04980350ec61d1c009811103e20e8c041859100ca1eec2ba862b106a005c024409f8dee16140c4407587ce41544bf878300e901363a983e70bda07545ab879b22c216cc30986ff0e0a0134064807f0c5e0384242409d8ea614cc158874281271c543b1800d07fd023654781d31519020e210801a80fb17b43a9800d1262157c29b80c9024601c4242406f8bce0e0a031c775060101062cb80a8807b042c731402d879a0a4a00ec01d005a003e00e800f00261d8c0f8802fa34e2d3413282a301c60b5a00ec02f003a010401e8684808f0e648ff4041888600be0098763005e01045ae81f08083010401780d5001e004c3a38111106a168c8ba8079086a237445d8399050e27540dc89e8808300bc00780130ec607c45ae8013106a1d5c03180d522ea01e421a83d6805f003c0098763005e1ba4020859103e2111c0998d3303321d04032813f148207dc1be846708ea076c36682a6808300bc374841b003a004c031876303e2044441a917102661d5c19187690036238c438854f207a0d64719402f8836004c8b880410bae00bc0238110805f004c031802e8083007400985f10082)) (q (ReplayFast.packedGroup 6 0x140068ebf078e101c005862b0c4d002e009800d1d7e00146b083c7080e005c044800b001a0f1c58184068017004c00683c7080e35842599195005a013c2db82a9240e25a445f841b119602a401b40059d7e006400880050026003400580190022007c7fe83ed015a00640288010803f01fc37f86f10076013c32880bb15e614a421f82150bde00aa008c013001a002c03f8019004e00443d0801f00761d740ea86fd0df60cbc06286f10112189c203802115e63f0403984b9056e1644031402183aa1e840118fc1030d007e37b801180260034005807f003212cc00f803b009e004404487750e92032c22f8ad1009243a4041841b091e12e427b84148023004c0068027003e00ec328804f0966002c03f85270032075405080b50c5e004457987770eba149c3a484c70092013420d84b913fa07d4020808707c500463cd80a1016e02d4009800d00fe183423b85a70d3604240088028803f004c0068027003219b405286ff1306075458187070e120f843dd862f018a39948a980e7066229445fc84af0996007a005c01916ae189c00c800b00421bf437d81cf0b661eda010c0130032002c006802700761944203804f10ca2bcc0108089004a015c25c4025801a368c129841b011a0f8a010c013001a009c00c800b10ca2bcc25981d50f3600ec20380a1004202dc05a852b0f3617b400683e302de16cc317840f00fa17e420d85c507121352010c0b50bda07ac01f400b80260034013801904ca1bfc005801300321c2438381d500ae007e0068af30a56022420387490972007c40283e2803f2bcc24a840706a21804041400b8a6618343f0800a8033004c00680190076007c01286270ca210143a4802101121dd446f88b901f90086009800d00fe00ec32880170de2020c259804f00421ddc3988af30d8a0874015c10900530fd425c402180fe19443a488b7098e01243b088cb083612e410b80210dba46440148af2804b004c006802b011200942038779003e01fc00c80310f321bf422986fb065e03147e08073097220f415340318e9222dc46588df1172237401d84b3009e131c1908be301060ecc25c402b804a004c0068407003e006420286f10ef201fc01d86510e9212cc02784c700921d843be88b7083612e410787f311961b7410e8af3005246442a382171d22020c04d83e2805301fc2948749116e232c44b88df1db2236c43980490972131c213841f083619443b0854b00b60414084895912aa27f42e682e705ba079408380830bfe17f431f821109f90096009800d080e1de400f80190076101403685bb0026003403f80270a4e1d74328874911b6018428190d910fa27f40ad814d083618fc2b984f70565007e006866d0ea6007c012879907ce13d437883bf0c4e017c04f4025803e1d4c33680250a62114c37e86fb018a0cbc2d5850d00e600cc153855b0dca00f2012c01f002600340128af70de2123c5688088804b004c0068019003e1bf401384050e9219b425c86f101120ca446f8ed9004a440c57940258ea60034299802b006200a4037802503020fda015c6fb0a660034168807700a6025a013cc1f072e292a00fc02700aa16ac03a83e7003e10cc222837d04be04fc0154055804e004c0068019009e12cc2028fe7097213ec0068749080e1de487440278c4e009a01dca69072e30ea013c013001a006402784b30a8a10143a484070ef2236c46f88b7114e22e444b80551876307c4fe84c720f6166c0f2841b007618fc7418c11085213dc25c8af3222e009a02ac7490ef2237c413839720d6292c48a8a690ca2131c3ae805909f60152027c4b300f61a941cb8a6880330064132878508d61cf43a0837b0f2636b40a0869500e21eec2e582a5009e03aa00cc6f7003102268d9828680332c0c009800d096609943a4801900da16ec1bd83db011230bc2038c13183e27f40f287790a0618fc178815d0e1e0f846f3408984ca0dec00a81d707b6004c0068749080e1de446f88270dfe022200cc013001a029413287490ea600643168d6506f6005419483db03ae237c3be8827107e022461789fd03ca0f8426e408984ca00342038397068e0ed453682ab13ca1c1c1f086cd0549020e4f2839716d500661328019128101fe4168a3e80f731043528c3a80cf019c5b583cb17e9019e1ea83c917210136328804c80ab1a94328875d0ec200ec1098355221214b402a40618a4e1ce4281405b8ec20d6c14d40598e9223cc3b08e17113a0d541fd863511aa158c31f4037879e0fe4617845b180900b61e78c3a804b179c29986fb0d9d005e1f39074802b09941bf4013802619b400b8059006e00b401281110f0e00d41cc83a313aa016c2c887cf02221d8c1f187870cda005425c820f181e3e2404084211b3a3aca02dc763010613a425c402586d643f409180250492016a02ec4b91fce0442016c017006e1e1c02c8399074627bc3ac805d00ca1d8c02c8017006e1e1c1cc83a313de1d6402e859107c61d242f686ef02e627c42fc852b005a0a5c4f4405d806a0f5c3bb877913e210244f4403780b200dc10a801707320e8c26c806500b900de02c8b57002e0e641d184d900b21d8c0f8805d0b220234222803680bb27bc3ac803507ae1de431389e880b3011c3b1807b03de005c3c3806103e200d41cc83a3085a019c088807f03a62fc425c820f0f76) (q (ReplayFast.packedGroup 5 0x2d745cc801d0836009c03f85271cf201fc044877500d204248ca8f22802b00243b98013800a0e72008c835007500260008011001208c43748ebf001a00745ae8b990266110c69d83230c9e249c25c8027080a022457985fb10210046000800d001208c4374801d16ba2e64099841b0886049c0089195011201b403f81090395004669d87410462023c5ae844717321ba43a88ee108fe025471589810c360a541dd8102801b00041488009800a3afc1ce400180021d8c004800503e238641398011001a124405540118002004c00480051c321d8c0f88035002a1ae400881110c4e0f4400d82eb08360db403c40158ec607c435c806480270e644f34001800200243b981f0801b00340174001802a0024009877316ae0c7410a8000802b004c3a8801500320024009877300d235840138083007601fc293802113fa165c313801f080e043c1b640218012004c3b98027003201fc01d875d010601a46b0879b063a00042f88627080e1de400f80a10db614740f5841106ad000625c808307c6049c08480008033004c35c8008802700240028773072900463a880108003020400087af01323e2415340098012003e75f81f0801300240238009001e1bf43cc80130df6114c19780c5059a005a009c00f0f321bf400c800f0012001437883a90cae00d402287be801f002401a8ebf00260084007849122ea175c03c8747096a20d43ab88b702a6232c09d805c80270024010800f1d7e00240108043006a004c011806b006a16ec6e783d70c4e10d2011c0430886024c1b687a90aa900860048017800a3862009c3990011003e3a889831c4a1964009800e80133afc20280091d7e001400b8c350dc204cc37e87990df616c404e401780121bf43cc801700331b842d881330df6027200bcebf002d002600480211d7e001461a865f187612441438c4116d645d43e49207118e205c00c8069118616ac10780b88043002475f874d002e124432f917500333afc0338083007600640444017800a470a004c0170ea2004475f8017004635846208b6b18760c9460f89fd0042166c0f282870c4e1f245fa920700122314107889d1d1a3a0c6024023802e1d440088ebf002e35843a680830076007c010c0a50ea20db432d841b088e110c120806d00fe12fc579401f8112189c00cc6550fb2101a00bc0051d7e0e5200ac983005e1964009c0150fda1852008c2650cb21ee2006c26517ee28ec30a400b9d7e000a002cebf00063afc0f88013001a0014005906f232a35841e38407001a41bc00880890c4e0f9c2db87370d8a1b1c154816915e600e42fc85c709710046199849d20ea02141f280f08017) (ReplayFast.packedGroup 3 0x3afc00183ff0016003c000800706660024006812b000a08c469d8b5d0d1e0a9c23f847514810036000800706ce0012003c001001a1d4400880070dd239e2008c0110002003437482310012001c24886b916ba04cc2558127088e04fc025837d03160252008c0010522003600480070b5e004a003c001000e005400b80078002002400286e9000e08c4006877109222d7409984b3080a004425c80890836110c22384fb0caa01a400c832315e612ec24a857110b500668ca809505521c82002c005073a1dc4004401584623a3400e4009800200243b980150ea208c437486b90522)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33769 : (runProg 6 (evenMask 217) (s33769,get4 s33769 0) p33769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h64 h69 h76 h89 h94 h96 h100 h116 h119 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33769 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z4802 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1663 1),Z5369,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2423,Z6897,Z2423,Z2423⟩⟩,⟨⟨Z267,Z3732,Z267,Z267⟩,⟨Z980,Z4928,Z980,Z980⟩,⟨(R u100 Z1862 100),Z5484,(R u100 Z1862 100),(R u100 Z1862 100)⟩,(R Z2607 u116 116)⟩,⟨⟨(R u65 Z431 65),Z3955,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z5073,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),Z5736,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u119 Z2864 119)⟩,⟨⟨Z638,Z4610,Z638,Z638⟩,⟨(R (R Z1393 u89 89) u123 123),Z5220,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2228,Z5855,Z2228,Z2228⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3566,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z891,(R Z4824 u76 76),Z891,Z891⟩,⟨Z1729,Z5390,Z1729,Z1729⟩,⟨(R u127 Z2444 127),Z7053,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z306 7),Z3764,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1019 u116 116),Z4955,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z1902,Z5506,Z1902,Z1902⟩,(R u119 Z2658 119)⟩,⟨⟨Z486,Z4098,Z486,Z486⟩,⟨(R u32 Z1191 32),Z5139,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2076,Z5762,Z2076,Z2076⟩,(R u57 Z2933 57)⟩,⟨⟨Z683,Z4699,Z683,Z683⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5268,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2255,Z6110,Z2255,Z2255⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3620,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z911,(R Z4869 u76 76),Z911,Z911⟩,⟨(R u100 Z1751 100),Z5415,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2498,Z7303,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z331 71),Z3805,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1064,Z5015,Z1064,Z1064⟩,⟨Z1951,Z5552,Z1951,Z1951⟩,Z2738⟩,⟨⟨Z538,Z4254,Z538,Z538⟩,⟨(R Z1233 u96 96),Z5170,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2128 121),Z5793,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z720 7),(R Z4753 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5290,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2313,Z6271,Z2313,Z2313⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z947,(R Z4890 u76 76),Z947,Z947⟩,⟨(R u100 Z1792 100),Z5462,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2544 121),(R Z7728 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1100 u54 54),Z5044,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u7 Z1995 7),Z5575,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z2809 126)⟩,⟨⟨Z564,Z4351,Z564,Z564⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5201,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,(R u57 Z3034 57)⟩,⟨⟨Z771,(R Z4778 u76 76),Z771,Z771⟩,⟨(R u32 Z1556 32),Z5322,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R Z2346 u125 125),Z6807,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z4806 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1692 65),Z5375,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2428,Z6911,Z2428,Z2428⟩⟩,⟨⟨Z289,Z3738,Z289,Z289⟩,⟨(R u28 Z984 28),Z4937,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5489,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R Z2612 u116 116)⟩,⟨⟨Z452,(R Z3986 u76 76),Z452,Z452⟩,⟨(R u71 Z1158 71),Z5084,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2059,Z5743,Z2059,Z2059⟩,(R u127 (R u119 Z2869 119) 127)⟩,⟨⟨(R Z647 u69 69),Z4637,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u28 Z1398 28),Z5229,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2238 u123 123),Z5864,(R Z2238 u123 123),(R Z2238 u123 123)⟩,(R u126 Z3207 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3593,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z4854 u76 76),Z897,Z897⟩,⟨(R Z1734 u36 36),Z5395,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z7077,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z314 7),Z3780,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1023,Z4963,Z1023,Z1023⟩,⟨(R Z1919 u69 69),Z5538,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2670⟩,⟨⟨(R Z490 u76 76),Z4107,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1205,Z5146,Z1205,Z1205⟩,⟨(R u57 Z2089 57),Z5768,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z699 u94 94),Z4722,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1450,Z5272,Z1450,Z1450⟩,⟨Z2269,Z6134,Z2269,Z2269⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,(R Z4873 u76 76),Z915,Z915⟩,⟨Z1755,Z5424,Z1755,Z1755⟩,⟨Z2504,Z7440,Z2504,Z2504⟩⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1073 u69 69),Z5023,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1971,Z5559,Z1971,Z1971⟩,(R Z2744 u54 54)⟩,⟨⟨(R Z544 u76 76),Z4290,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u57 Z1244 57),Z5180,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),Z5800,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 Z733 71),(R Z4761 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 Z1507 62),Z5301,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2320 u46 46),Z6335,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3386⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3690,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z964,(R Z4896 u76 76),Z964,Z964⟩,⟨(R u100 Z1797 100),Z5467,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 Z369 71),Z3862,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,Z5049,Z1105,Z1105⟩,⟨(R u119 (R u71 Z2013 71) 119),Z5581,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u126 Z2816 126)⟩,⟨⟨Z599,Z4522,Z599,Z599⟩,⟨(R u28 Z1346 28),Z5205,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2198,Z5832,Z2198,Z2198⟩,(R Z3092 u64 64)⟩,⟨⟨Z788,(R Z4785 u76 76),Z788,Z788⟩,⟨(R u127 Z1594 127),Z5330,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2382 126),Z6884,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3527,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z871,(R Z4810 u76 76),Z871,Z871⟩,⟨(R u65 Z1700 65),Z5379,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u127 Z2433 127),Z6942,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z293,Z3756,Z293,Z293⟩,⟨(R u28 Z988 28),Z4943,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1874,Z5494,Z1874,Z1874⟩,Z2623⟩,⟨⟨Z459,(R Z4031 u76 76),Z459,Z459⟩,⟨(R u71 Z1167 71),Z5100,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2068 100),Z5750,(R u100 Z2068 100),(R u100 Z2068 100)⟩,(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨⟨Z652,Z4655,Z652,Z652⟩,⟨(R u28 Z1402 28),Z5233,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3606,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z903,(R Z4859 u76 76),Z903,Z903⟩,⟨(R u100 Z1739 100),Z5403,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7090,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3787,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1044,Z4973,Z1044,Z1044⟩,⟨Z1924,Z5543,Z1924,Z1924⟩,Z2677⟩,⟨⟨Z503,Z4171,Z503,Z503⟩,⟨Z1220,Z5153,Z1220,Z1220⟩,⟨(R u121 Z2112 121),Z5772,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z704 u94 94),(R Z4737 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1461,Z5277,Z1461,Z1461⟩,⟨(R u100 Z2276 100),Z6151,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3335⟩⟩,⟨⟨⟨Z87,Z3649,Z87,Z87⟩,⟨Z926,(R Z4880 u76 76),Z926,Z926⟩,⟨Z1763,Z5454,Z1763,Z1763⟩,⟨(R u57 Z2509 57),Z7508,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3830,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z5033,Z1077,Z1077⟩,⟨Z1975,Z5564,Z1975,Z1975⟩,(R u119 Z2758 119)⟩,⟨⟨(R u28 Z552 28),Z4299,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1256,Z5187,Z1256,Z1256⟩,⟨Z2166,Z5807,Z2166,Z2166⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z742 71),(R Z4765 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5308,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2330,Z6713,Z2330,Z2330⟩,Z3422⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3708,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z970,Z4905,Z970,Z970⟩,⟨(R u100 Z1845 100),Z5471,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R Z2581 u54 54)⟩,⟨⟨(R u1 Z389 1),Z3873,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1123 u94 94),Z5059,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2021 71),Z5710,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u119 Z2853 119) 127)⟩,⟨⟨Z620,Z4562,Z620,Z620⟩,⟨Z1352,Z5212,Z1352,Z1352⟩,⟨Z2212,Z5839,Z2212,Z2212⟩,(R (R (R Z3121 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z808 u96 96),(R Z4791 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1600 u96 96),Z5336,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u126 Z2390 126),Z6888,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3545,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z885,(R Z4818 u76 76),Z885,Z885⟩,⟨Z1706,Z5385,Z1706,Z1706⟩,⟨(R u127 Z2439 127),Z6978,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R Z297 u69 69),Z3760,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z999,Z4947,Z999,Z999⟩,⟨Z1894,Z5500,Z1894,Z1894⟩,(R Z2635 u55 55)⟩,⟨⟨Z476,Z4058,Z476,Z476⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5109,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2072,Z5757,Z2072,Z2072⟩,(R u119 Z2907 119)⟩,⟨⟨(R Z677 u46 46),Z4675,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5261,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2248,Z6041,Z2248,Z2248⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3613,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z907,(R Z4863 u76 76),Z907,Z907⟩,⟨Z1744,Z5409,Z1744,Z1744⟩,⟨Z2487,Z7198,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z327 71),Z3799,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1054,Z5007,Z1054,Z1054⟩,⟨Z1937,Z5547,Z1937,Z1937⟩,(R Z2689 u36 36)⟩,⟨⟨Z518,Z4218,Z518,Z518⟩,⟨(R Z1229 u96 96),Z5162,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2121 121),Z5781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z713 7),(R Z4746 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1472,Z5283,Z1472,Z1472⟩,⟨(R u100 Z2285 100),Z6175,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3353⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z941,(R Z4885 u76 76),Z941,Z941⟩,⟨(R Z1788 u36 36),Z5458,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2535 121),(R Z7586 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3837,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1082,Z5038,Z1082,Z1082⟩,⟨(R u7 Z1984 7),Z5570,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2800 126)⟩,⟨⟨(R u28 Z556 28),Z4307,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1300 28),Z5197,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2185,Z5812,Z2185,Z2185⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z749 71),(R Z4773 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1520 62),Z5318,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2339,Z6760,Z2339,Z2339⟩,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3715,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z976,Z4922,Z976,Z976⟩,⟨(R u100 Z1851 100),Z5478,(R u100 Z1851 100),(R u100 Z1851 100)⟩,Z2592⟩,⟨⟨(R u65 Z418 65),Z3877,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u94 94),Z5065,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2038,Z5722,Z2038,Z2038⟩,(R u119 Z2857 119)⟩,⟨⟨Z629,Z4575,Z629,Z629⟩,⟨(R (R Z1388 u89 89) u92 92),Z5216,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2220,Z5848,Z2220,Z2220⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u1 Z814 1),(R Z4795 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5364,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2401,Z6893,Z2401,Z2401⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3503,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z4803 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1666 1),Z5370,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2425 u63 63),Z6898,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z270,Z3733,Z270,Z270⟩,⟨(R u28 Z981 28),Z4931,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R u100 Z1865 100) u116 116),Z5485,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,(R Z2608 u116 116)⟩,⟨⟨(R Z436 u89 89),(R Z3978 u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1141 7),Z5078,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u36 36),Z5738,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u127 (R u119 Z2865 119) 127)⟩,⟨⟨Z641,Z4614,Z641,Z641⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5224,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2230,Z5858,Z2230,Z2230⟩,(R u126 Z3202 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3569,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,(R Z4849 u76 76),Z892,Z892⟩,⟨Z1730,Z5392,Z1730,Z1730⟩,⟨(R u127 Z2446 127),Z7069,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3775,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z4956,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1903,Z5532,Z1903,Z1903⟩,(R (R Z2663 u116 116) u123 123)⟩,⟨⟨(R Z487 u76 76),Z4099,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u32 Z1193 32),Z5140,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2080,Z5764,Z2080,Z2080⟩,(R u57 Z2935 57)⟩,⟨⟨Z685,Z4703,Z685,Z685⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5269,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2258,Z6111,Z2258,Z2258⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3632,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z912,(R Z4870 u76 76),Z912,Z912⟩,⟨(R u100 Z1752 100),Z5420,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2501,Z7407,Z2501,Z2501⟩⟩,⟨⟨(R u71 Z332 71),Z3806,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,Z5016,Z1067,Z1067⟩,⟨Z1954,Z5555,Z1954,Z1954⟩,(R (R Z2740 u54 54) u55 55)⟩,⟨⟨(R Z540 u76 76),Z4274,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1234 u96 96),Z5172,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2131,Z5794,Z2131,Z2131⟩,(R (R (R u121 (R Z2964 u89 89) 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),(R Z4754 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5294,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2316 u46 46),Z6299,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3382⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z948,(R Z4891 u76 76),Z948,Z948⟩,⟨(R u100 Z1793 100),Z5464,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z366 71),Z3859,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1101 u54 54),Z5045,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2007 71),Z5577,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u28 Z565 28),Z4354,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5202,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2190,Z5826,Z2190,Z2190⟩,Z3071⟩,⟨⟨(R u32 Z774 32),(R Z4781 u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R Z1579 u63 63),Z5323,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2347 u125 125),(R Z6816 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R Z4807 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1694 65),Z5376,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2429,Z6925,Z2429,Z2429⟩⟩,⟨⟨Z290,Z3739,Z290,Z290⟩,⟨(R u28 Z985 28),Z4938,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5490,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,Z2613⟩,⟨⟨Z453,(R Z3990 u76 76),Z453,Z453⟩,⟨(R u71 Z1161 71),Z5085,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2061 100),Z5744,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u119 Z2874 119)⟩,⟨⟨(R Z649 u69 69),Z4638,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5230,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2239 u123 123),Z5866,(R Z2239 u123 123),(R Z2239 u123 123)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3594,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z899,(R Z4855 u76 76),Z899,Z899⟩,⟨(R Z1735 u36 36),Z5397,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2461,Z7079,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z315 7),Z3782,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z4964,Z1032,Z1032⟩,⟨(R Z1920 u69 69),Z5539,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2671⟩,⟨⟨Z491,Z4110,Z491,Z491⟩,⟨Z1209,Z5148,Z1209,Z1209⟩,⟨(R u57 Z2095 57),Z5769,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2940 57)⟩,⟨⟨(R Z701 u94 94),(R Z4733 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1455,Z5273,Z1455,Z1455⟩,⟨(R u100 Z2270 100),Z6138,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3644,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z916,(R Z4874 u76 76),Z916,Z916⟩,⟨Z1756,Z5425,Z1756,Z1756⟩,⟨Z2505,Z7475,Z2505,Z2505⟩⟩,⟨⟨(R u7 Z338 7),Z3827,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1074 u69 69),Z5026,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1972,Z5560,Z1972,Z1972⟩,(R u119 Z2748 119)⟩,⟨⟨Z545,Z4291,Z545,Z545⟩,⟨(R u57 Z1245 57),Z5181,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),Z5802,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z736 71),(R Z4762 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 Z1509 62),Z5304,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2321,(R Z6343 u116 116),Z2321,Z2321⟩,Z3388⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3691,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z966,(R Z4898 u76 76),Z966,Z966⟩,⟨(R u100 Z1799 100),Z5468,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2556⟩,⟨⟨(R u71 Z370 71),Z3863,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,Z5051,Z1108,Z1108⟩,⟨(R u71 Z2016 71),Z5582,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z2818 126)⟩,⟨⟨Z602,Z4535,Z602,Z602⟩,⟨(R u28 Z1347 28),Z5206,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2200,Z5833,Z2200,Z2200⟩,(R (R Z3118 u116 116) u123 123)⟩,⟨⟨Z799,(R Z4788 u76 76),Z799,Z799⟩,⟨(R u127 Z1595 127),Z5333,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2384 126),Z6885,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3528,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,(R Z4811 u76 76),Z873,Z873⟩,⟨(R u65 Z1701 65),Z5380,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u127 Z2435 127),Z6955,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R Z294 u69 69),Z3757,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z989,Z4944,Z989,Z989⟩,⟨Z1877,Z5495,Z1877,Z1877⟩,Z2629⟩,⟨⟨Z461,(R Z4038 u76 76),Z461,Z461⟩,⟨(R u71 Z1169 71),Z5104,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u100 Z2069 100),Z5754,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨⟨Z664,Z4658,Z664,Z664⟩,⟨(R u28 Z1404 28),Z5258,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2243,Z6029,Z2243,Z2243⟩,(R u127 (R u119 Z3257 119) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3609,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z904,(R Z4860 u76 76),Z904,Z904⟩,⟨(R u100 Z1740 100),Z5404,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7092,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z3789,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,Z4975,Z1046,Z1046⟩,⟨Z1925,Z5544,Z1925,Z1925⟩,Z2679⟩,⟨⟨Z514,Z4189,Z514,Z514⟩,⟨Z1221,Z5154,Z1221,Z1221⟩,⟨(R u121 Z2115 121),Z5774,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2944 57)⟩,⟨⟨Z705,(R Z4741 u76 76),Z705,Z705⟩,⟨Z1464,Z5278,Z1464,Z1464⟩,⟨(R u100 Z2279 100),Z6158,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3337⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z935,(R Z4881 u76 76),Z935,Z935⟩,⟨Z1765,Z5455,Z1765,Z1765⟩,⟨(R u57 Z2512 57),(R Z7510 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z342 7),Z3831,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1078,Z5034,Z1078,Z1078⟩,⟨Z1976,Z5566,Z1976,Z1976⟩,(R u119 Z2761 119)⟩,⟨⟨Z553,Z4302,Z553,Z553⟩,⟨Z1288,Z5190,Z1288,Z1288⟩,⟨Z2171,Z5808,Z2171,Z2171⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z745 71),(R Z4766 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5310,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2332,Z6731,Z2332,Z2332⟩,Z3425⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3710,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z972 28),Z4914,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1846 100),Z5474,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R Z2582 u54 54)⟩,⟨⟨(R u1 Z395 1),Z3874,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1124 u94 94),Z5062,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5713,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u119 Z2854 119)⟩,⟨⟨Z625,Z4566,Z625,Z625⟩,⟨Z1358,Z5213,Z1358,Z1358⟩,⟨Z2213,Z5841,Z2213,Z2213⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4792 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5337,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u126 Z2391 126),Z6889,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3550,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z886,(R Z4819 u76 76),Z886,Z886⟩,⟨Z1712,Z5386,Z1712,Z1712⟩,⟨Z2440,(R Z6980 u116 116),Z2440,Z2440⟩⟩,⟨⟨(R Z298 u69 69),Z3761,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,Z4948,Z1002,Z1002⟩,⟨Z1895,Z5501,Z1895,Z1895⟩,(R u119 Z2651 119)⟩,⟨⟨Z483,Z4082,Z483,Z483⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5112,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R u100 Z2073 100),Z5758,(R u100 Z2073 100),(R u100 Z2073 100)⟩,(R u119 Z2913 119)⟩,⟨⟨(R Z678 u46 46),Z4686,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1408 28),Z5263,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2249,Z6043,Z2249,Z2249⟩,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z908,(R Z4864 u76 76),Z908,Z908⟩,⟨Z1746,Z5410,Z1746,Z1746⟩,⟨Z2489,(R Z7200 u116 116),Z2489,Z2489⟩⟩,⟨⟨(R u71 Z328 71),Z3800,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1056,Z5009,Z1056,Z1056⟩,⟨(R (R Z1945 u46 46) u54 54),Z5548,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R Z2690 u36 36)⟩,⟨⟨Z519,Z4235,Z519,Z519⟩,⟨(R Z1230 u96 96),Z5165,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),Z5783,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z714 7),(R Z4747 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,Z5285,Z1487,Z1487⟩,⟨(R Z2291 u76 76),Z6209,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3355⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3671,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,(R Z4886 u76 76),Z942,Z942⟩,⟨(R Z1789 u36 36),Z5459,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 Z2538 121),(R Z7628 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3839,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1087,Z5040,Z1087,Z1087⟩,⟨(R u7 Z1986 7),Z5572,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z2803 126)⟩,⟨⟨(R u28 Z558 28),Z4330,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1302 28),Z5198,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2186,Z5814,Z2186,Z2186⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z751 71),(R Z4774 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,Z5319,Z1553,Z1553⟩,⟨(R Z2342 u125 125),(R Z6762 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3716,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z977,Z4923,Z977,Z977⟩,⟨(R u100 Z1853 100),Z5479,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2593⟩,⟨⟨(R u65 Z422 65),Z3878,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,Z5066,Z1129,Z1129⟩,⟨Z2044,Z5723,Z2044,Z2044⟩,(R u127 (R u119 Z2859 119) 127)⟩,⟨⟨Z631,Z4578,Z631,Z631⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z5217,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2222,Z5850,Z2222,Z2222⟩,(R u62 Z3183 62)⟩,⟨⟨(R u1 Z817 1),(R Z4796 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5366,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2402,Z6894,Z2402,Z2402⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3505,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R Z4804 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z5371,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2426 u63 63),(R Z6899 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z287,Z3735,Z287,Z287⟩,⟨Z982,Z4933,Z982,Z982⟩,⟨(R u100 Z1866 100),Z5486,(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R Z2610 u116 116)⟩,⟨⟨Z440,(R Z3979 u76 76),Z440,Z440⟩,⟨(R u7 Z1143 7),Z5082,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2057 100),Z5740,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u127 (R u119 Z2866 119) 127)⟩,⟨⟨Z644,Z4631,Z644,Z644⟩,⟨(R u28 Z1396 28),Z5225,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2233,Z5860,Z2233,Z2233⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z894,(R Z4851 u76 76),Z894,Z894⟩,⟨Z1731,Z5393,Z1731,Z1731⟩,⟨Z2449,Z7073,Z2449,Z2449⟩⟩,⟨⟨(R u7 Z309 7),Z3776,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4960,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1905,Z5534,Z1905,Z1905⟩,Z2667⟩,⟨⟨(R Z488 u76 76),Z4103,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 Z1197 32),Z5141,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,(R u57 Z2936 57)⟩,⟨⟨Z689,Z4710,Z689,Z689⟩,⟨(R u28 Z1414 28),Z5270,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2261,Z6118,Z2261,Z2261⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3633,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z913,(R Z4871 u76 76),Z913,Z913⟩,⟨(R u100 Z1753 100),Z5421,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2502,Z7430,Z2502,Z2502⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3808,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1070 u69 69),Z5017,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1957,Z5556,Z1957,Z1957⟩,(R (R Z2741 u54 54) u55 55)⟩,⟨⟨(R Z541 u76 76),Z4286,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u57 Z1239 57),Z5176,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,Z5796,Z2136,Z2136⟩,Z2965⟩,⟨⟨(R u7 Z723 7),(R Z4758 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5296,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R Z2318 u46 46),Z6333,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3384⟩⟩,⟨⟨⟨Z141,Z3679,Z141,Z141⟩,⟨Z952,(R Z4892 u76 76),Z952,Z952⟩,⟨(R u100 Z1794 100),Z5465,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z367 71),Z3860,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1102 u54 54),Z5047,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2010 71),Z5578,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u28 Z566 28),Z4362,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1341,Z5203,Z1341,Z1341⟩,⟨Z2194,Z5829,Z2194,Z2194⟩,(R u28 Z3081 28)⟩,⟨⟨(R u32 Z777 32),(R Z4782 u76 76),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1591,Z5324,Z1591,Z1591⟩,⟨(R u126 Z2377 126),(R Z6837 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3521,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z859 u89 89),(R Z4808 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u65 Z1695 65),Z5377,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u127 Z2430 127),Z6929,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z291,Z3750,Z291,Z291⟩,⟨Z986,Z4941,Z986,Z986⟩,⟨(R (R u100 Z1870 100) u116 116),Z5491,(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,Z2616⟩,⟨⟨Z456,(R Z4014 u76 76),Z456,Z456⟩,⟨(R u71 Z1163 71),Z5086,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2062 100),Z5745,(R u100 Z2062 100),(R u100 Z2062 100)⟩,Z2878⟩,⟨⟨(R Z650 u69 69),Z4639,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5231,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2240 u123 123),Z5869,(R Z2240 u123 123),(R Z2240 u123 123)⟩,(R u127 (R u119 Z3245 119) 127)⟩⟩,⟨⟨⟨Z35,Z3595,Z35,Z35⟩,⟨Z901,(R Z4856 u76 76),Z901,Z901⟩,⟨(R Z1736 u36 36),Z5399,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2463,Z7087,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z316 7),Z3783,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1038,Z4969,Z1038,Z1038⟩,⟨(R Z1921 u69 69),Z5540,(R Z1921 u69 69),(R Z1921 u69 69)⟩,Z2673⟩,⟨⟨(R Z492 u76 76),Z4126,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1212,Z5149,Z1212,Z1212⟩,⟨(R u57 Z2097 57),Z5770,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z2941 57)⟩,⟨⟨(R Z702 u94 94),(R Z4735 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1458,Z5274,Z1458,Z1458⟩,⟨(R u100 Z2273 100),Z6142,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3645,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R Z4876 u76 76),Z917,Z917⟩,⟨Z1757,Z5428,Z1757,Z1757⟩,⟨Z2506,(R Z7484 u116 116),Z2506,Z2506⟩⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1075 u69 69),Z5027,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1973,Z5562,Z1973,Z1973⟩,(R u119 Z2749 119)⟩,⟨⟨(R u28 Z549 28),Z4295,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),Z5184,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),Z5803,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z739 71),(R Z4763 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u62 Z1510 62),Z5305,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2325,Z6509,Z2325,Z2325⟩,Z3390⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3696,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z968,(R Z4899 u76 76),Z968,Z968⟩,⟨Z1805,Z5469,Z1805,Z1805⟩,Z2560⟩,⟨⟨Z386,Z3866,Z386,Z386⟩,⟨Z1114,Z5052,Z1114,Z1114⟩,⟨(R u71 Z2018 71),Z5584,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2821⟩,⟨⟨Z605,Z4542,Z605,Z605⟩,⟨(R u28 Z1348 28),Z5208,(R u28 Z1348 28),(R u28 Z1348 28)⟩,⟨Z2206,Z5835,Z2206,Z2206⟩,(R (R (R Z3119 u92 92) u116 116) u123 123)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4789 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u127 Z1597 127),Z5334,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2386 126),Z6886,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3531,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z4816 u76 76),Z877,Z877⟩,⟨(R u65 Z1703 65),Z5383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2437 127),(R Z6957 u116 116),(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R Z295 u69 69),Z3758,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z990 28),Z4945,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1879,Z5496,Z1879,Z1879⟩,Z2633⟩,⟨⟨Z472,(R Z4041 u76 76),Z472,Z472⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5105,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2070,Z5755,Z2070,Z2070⟩,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨(R Z675 u46 46),Z4666,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5259,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2245,Z6030,Z2245,Z2245⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3610,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z905,(R Z4861 u76 76),Z905,Z905⟩,⟨(R u100 Z1741 100),Z5406,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7158,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z3793,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1049,Z4976,Z1049,Z1049⟩,⟨Z1928,Z5545,Z1928,Z1928⟩,Z2681⟩,⟨⟨Z515,Z4191,Z515,Z515⟩,⟨Z1224,Z5155,Z1224,Z1224⟩,⟨(R u121 Z2117 121),Z5777,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z707 7),(R Z4744 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1469,Z5280,Z1469,Z1469⟩,⟨Z2280,Z6159,Z2280,Z2280⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R Z4883 u76 76),Z938,Z938⟩,⟨Z1779,Z5456,Z1779,Z1779⟩,⟨(R u57 Z2518 57),(R Z7520 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z343 7),Z3833,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1079,Z5036,Z1079,Z1079⟩,⟨Z1977,Z5568,Z1977,Z1977⟩,Z2764⟩,⟨⟨(R u28 Z554 28),Z4305,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1290 28),Z5193,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2177,Z5809,Z2177,Z2177⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z746 71),(R Z4768 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1518 62),Z5316,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2334,Z6733,Z2334,Z2334⟩,Z3427⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3712,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z973,Z4919,Z973,Z973⟩,⟨(R u100 Z1848 100),Z5476,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2585 u54 54)⟩,⟨⟨(R u1 Z398 1),Z3875,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u94 94),Z5063,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5714,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u119 Z2855 119)⟩,⟨⟨Z626,Z4571,Z626,Z626⟩,⟨Z1359,Z5214,Z1359,Z1359⟩,⟨Z2217,Z5845,Z2217,Z2217⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4793 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5338,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u126 Z2393 126),Z6890,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3551,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z887,(R Z4820 u76 76),Z887,Z887⟩,⟨Z1717,Z5387,Z1717,Z1717⟩,⟨(R u127 Z2441 127),(R Z6990 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z304 7),Z3762,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1008,Z4949,Z1008,Z1008⟩,⟨Z1897,Z5503,Z1897,Z1897⟩,(R u119 Z2652 119)⟩,⟨⟨Z484,Z4094,Z484,Z484⟩,⟨Z1182,Z5113,Z1182,Z1182⟩,⟨(R u100 Z2074 100),Z5759,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u119 Z2914 119)⟩,⟨⟨Z679,Z4695,Z679,Z679⟩,⟨(R u28 Z1410 28),Z5265,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2252,Z6071,Z2252,Z2252⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R Z4865 u76 76),Z909,Z909⟩,⟨(R u100 Z1749 100),Z5412,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2491,Z7234,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z329 71),Z3801,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1058,Z5010,Z1058,Z1058⟩,⟨(R (R Z1948 u46 46) u54 54),Z5549,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R Z2692 u36 36)⟩,⟨⟨Z531,Z4242,Z531,Z531⟩,⟨Z1231,Z5168,Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z5784,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5286,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2295,Z6217,Z2295,Z2295⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3672,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z4887 u76 76),Z943,Z943⟩,⟨(R Z1790 u36 36),Z5460,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2541 121),(R Z7641 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3840,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1088,Z5042,Z1088,Z1088⟩,⟨(R u7 Z1990 7),Z5573,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z2806 126)⟩,⟨⟨(R u28 Z560 28),Z4338,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1313,Z5199,Z1313,Z1313⟩,⟨Z2187,Z5819,Z2187,Z2187⟩,(R u57 Z3032 57)⟩,⟨⟨Z758,(R Z4775 u76 76),Z758,Z758⟩,⟨(R u32 Z1554 32),Z5320,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2344 u125 125),Z6789,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z978 28),Z4926,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u100 Z1857 100),Z5481,(R u100 Z1857 100),(R u100 Z1857 100)⟩,Z2596⟩,⟨⟨(R u65 Z424 65),Z3879,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),Z5067,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,Z5729,Z2050,Z2050⟩,(R u127 (R u119 Z2860 119) 127)⟩,⟨⟨Z632,Z4582,Z632,Z632⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5218,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2224,Z5853,Z2224,Z2224⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨(R u1 Z819 1),(R Z4797 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5367,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2403,Z6895,Z2403,Z2403⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3506,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R Z4805 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5373,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2427 u63 63),Z6901,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨Z288,Z3737,Z288,Z288⟩,⟨Z983,Z4935,Z983,Z983⟩,⟨(R (R u100 Z1867 100) u116 116),Z5488,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2611⟩,⟨⟨Z444,(R Z3982 u76 76),Z444,Z444⟩,⟨(R u7 Z1146 7),Z5083,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,Z5741,Z2058,Z2058⟩,(R u127 (R u119 Z2868 119) 127)⟩,⟨⟨(R Z646 u69 69),Z4635,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u28 Z1397 28),Z5228,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R Z2236 u123 123),Z5863,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u126 Z3205 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z895,(R Z4852 u76 76),Z895,Z895⟩,⟨Z1732,Z5394,Z1732,Z1732⟩,⟨Z2454,Z7075,Z2454,Z2454⟩⟩,⟨⟨(R u7 Z312 7),Z3778,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z4962,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z1914,Z5536,Z1914,Z1914⟩,Z2668⟩,⟨⟨(R Z489 u76 76),Z4106,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 Z1200 32),Z5144,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2086 57),Z5766,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2938 57)⟩,⟨⟨Z696,Z4714,Z696,Z696⟩,⟨Z1447,Z5271,Z1447,Z1447⟩,⟨(R Z2267 u36 36),Z6126,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3635,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z914,(R Z4872 u76 76),Z914,Z914⟩,⟨(R u100 Z1754 100),Z5423,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2503,Z7438,Z2503,Z2503⟩⟩,⟨⟨Z334,Z3809,Z334,Z334⟩,⟨(R Z1072 u69 69),Z5019,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1963,Z5557,Z1963,Z1963⟩,(R (R Z2743 u54 54) u55 55)⟩,⟨⟨(R Z543 u76 76),Z4289,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u57 Z1242 57),Z5178,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,Z5799,Z2151,Z2151⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z725 7),(R Z4760 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5298,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R Z2319 u46 46),Z6334,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3385⟩⟩,⟨⟨⟨Z162,Z3689,Z162,Z162⟩,⟨Z958,(R Z4895 u76 76),Z958,Z958⟩,⟨(R u100 Z1796 100),Z5466,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 Z368 71),Z3861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,Z5048,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5579,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z2815 126)⟩,⟨⟨Z568,Z4403,Z568,Z568⟩,⟨(R u28 Z1342 28),Z5204,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2196,Z5830,Z2196,Z2196⟩,(R u28 Z3091 28)⟩,⟨⟨Z780,(R Z4784 u76 76),Z780,Z780⟩,⟨(R u127 Z1592 127),Z5325,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2380 126),(R Z6879 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3524,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R Z4809 u76 76),Z864,Z864⟩,⟨(R u65 Z1698 65),Z5378,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z6934,Z2431,Z2431⟩⟩,⟨⟨Z292,Z3754,Z292,Z292⟩,⟨(R u28 Z987 28),Z4942,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1871,Z5492,Z1871,Z1871⟩,Z2621⟩,⟨⟨Z458,(R Z4018 u76 76),Z458,Z458⟩,⟨(R u119 (R u71 Z1165 71) 119),Z5095,(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u100 Z2067 100),Z5748,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z2897⟩,⟨⟨(R Z651 u69 69),Z4642,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5232,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2241 u123 123),Z5907,(R Z2241 u123 123),(R Z2241 u123 123)⟩,(R u127 (R u119 Z3246 119) 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z902,(R Z4857 u76 76),Z902,Z902⟩,⟨(R Z1738 u36 36),Z5401,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2472,Z7088,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z317 7),Z3784,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1041,Z4972,Z1041,Z1041⟩,⟨(R Z1923 u69 69),Z5542,(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2675⟩,⟨⟨Z493,Z4130,Z493,Z493⟩,⟨Z1215,Z5150,Z1215,Z1215⟩,⟨(R u57 Z2099 57),Z5771,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z2942 57)⟩,⟨⟨(R Z703 u94 94),(R Z4736 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1459,Z5275,Z1459,Z1459⟩,⟨Z2274,Z6150,Z2274,Z2274⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3647,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z4877 u76 76),Z924,Z924⟩,⟨Z1758,Z5429,Z1758,Z1758⟩,⟨Z2507,(R Z7499 u116 116),Z2507,Z2507⟩⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z5031,Z1076,Z1076⟩,⟨Z1974,Z5563,Z1974,Z1974⟩,(R u119 Z2757 119)⟩,⟨⟨Z551,Z4298,Z551,Z551⟩,⟨(R u57 Z1253 57),Z5185,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2162 u46 46),Z5805,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z740 71),(R Z4764 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5307,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2326,(R Z6695 u116 116),Z2326,Z2326⟩,Z3417⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3707,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z969,(R Z4901 u76 76),Z969,Z969⟩,⟨Z1817,Z5470,Z1817,Z1817⟩,Z2576⟩,⟨⟨Z387,Z3868,Z387,Z387⟩,⟨Z1121,Z5054,Z1121,Z1121⟩,⟨(R u119 (R u71 Z2019 71) 119),Z5709,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u119 Z2852 119)⟩,⟨⟨Z609,Z4546,Z609,Z609⟩,⟨(R u28 Z1349 28),Z5211,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2207,Z5838,Z2207,Z2207⟩,(R (R Z3120 u92 92) u123 123)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4790 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u127 Z1598 127),Z5335,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2388 126),Z6887,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3534,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z882,(R Z4817 u76 76),Z882,Z882⟩,⟨(R u65 Z1704 65),Z5384,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2438,Z6976,Z2438,Z2438⟩⟩,⟨⟨(R Z296 u69 69),Z3759,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z997,Z4946,Z997,Z997⟩,⟨Z1893,Z5497,Z1893,Z1893⟩,(R Z2634 u55 55)⟩,⟨⟨Z473,(R Z4042 u76 76),Z473,Z473⟩,⟨(R u71 Z1172 71),Z5108,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2071,Z5756,Z2071,Z2071⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R Z676 u46 46),Z4673,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5260,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2246,Z6031,Z2246,Z2246⟩,(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3611,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z906,(R Z4862 u76 76),Z906,Z906⟩,⟨Z1743,Z5408,Z1743,Z1743⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7168 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z3795,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,Z4977,Z1051,Z1051⟩,⟨Z1931,Z5546,Z1931,Z1931⟩,Z2684⟩,⟨⟨Z517,Z4194,Z517,Z517⟩,⟨Z1227,Z5158,Z1227,Z1227⟩,⟨(R u121 Z2119 121),Z5779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 Z710 7),(R Z4745 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1470,Z5282,Z1470,Z1470⟩,⟨(R u100 Z2282 100),Z6173,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R Z4884 u76 76),Z940,Z940⟩,⟨(R Z1787 u36 36),Z5457,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2525 57),(R Z7562 u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z344 7),Z3835,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1081,Z5037,Z1081,Z1081⟩,⟨(R u7 Z1981 7),Z5569,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R Z2770 u125 125)⟩,⟨⟨Z555,Z4306,Z555,Z555⟩,⟨(R u28 Z1291 28),Z5194,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2183,Z5811,Z2183,Z2183⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z748 71),(R Z4769 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1519 62),Z5317,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2336,Z6749,Z2336,Z2336⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3713,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z975 28),Z4921,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1849 100),Z5477,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R Z2586 u54 54)⟩,⟨⟨(R u65 Z415 65),Z3876,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u94 94),Z5064,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z5715,Z2030,Z2030⟩,(R u127 (R u119 Z2856 119) 127)⟩,⟨⟨Z628,Z4574,Z628,Z628⟩,⟨Z1384,Z5215,Z1384,Z1384⟩,⟨Z2219,Z5847,Z2219,Z2219⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z811,(R Z4794 u76 76),Z811,Z811⟩,⟨(R u32 Z1614 32),Z5363,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u126 Z2394 126),Z6892,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z888,(R Z4822 u76 76),Z888,Z888⟩,⟨Z1720,Z5388,Z1720,Z1720⟩,⟨(R u127 Z2443 127),Z7038,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨(R u7 Z305 7),Z3763,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z4950,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1899,Z5504,Z1899,Z1899⟩,Z2655⟩,⟨⟨Z485,Z4097,Z485,Z485⟩,⟨(R u32 Z1184 32),Z5138,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u100 Z2075 100),Z5761,(R u100 Z2075 100),(R u100 Z2075 100)⟩,(R Z2930 u116 116)⟩,⟨⟨Z680,Z4698,Z680,Z680⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5266,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2254,(R Z6095 u116 116),Z2254,Z2254⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3619,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z910,(R Z4866 u76 76),Z910,Z910⟩,⟨(R u100 Z1750 100),Z5413,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2497,Z7295,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z330 71),Z3803,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1060,Z5014,Z1060,Z1060⟩,⟨(R (R Z1949 u46 46) u54 54),Z5551,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2719⟩,⟨⟨Z535,Z4246,Z535,Z535⟩,⟨(R Z1232 u96 96),Z5169,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2126 121),Z5786,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z719 7),(R Z4752 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5287,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2310,Z6219,Z2310,Z2310⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3674,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z945,(R Z4889 u76 76),Z945,Z945⟩,⟨Z1791,Z5461,Z1791,Z1791⟩,⟨(R u121 Z2542 121),Z7718,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3841,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1098 u54 54),Z5043,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1992 7),Z5574,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u28 Z563 28),Z4342,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z5200,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨Z2188,Z5821,Z2188,Z2188⟩,(R u57 Z3033 57)⟩,⟨⟨(R u32 Z770 32),(R Z4777 u76 76),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 Z1555 32),Z5321,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2345 u125 125),(R Z6791 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3443⟩⟩,⟨⟨⟨Z247,Z3722,Z247,Z247⟩,⟨(R u28 Z979 28),Z4927,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u100 Z1859 100),Z5482,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2605⟩,⟨⟨(R u65 Z428 65),Z3881,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1135 7),Z5069,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),Z5730,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u127 (R u119 Z2862 119) 127)⟩,⟨⟨Z635,Z4603,Z635,Z635⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5219,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2226,Z5854,Z2226,Z2226⟩,(R u126 Z3200 126)⟩,⟨⟨(R u1 Z823 1),(R Z4799 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1659,Z5368,Z1659,Z1659⟩,⟨Z2405,Z6896,Z2405,Z2405⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33769 ok33769)
