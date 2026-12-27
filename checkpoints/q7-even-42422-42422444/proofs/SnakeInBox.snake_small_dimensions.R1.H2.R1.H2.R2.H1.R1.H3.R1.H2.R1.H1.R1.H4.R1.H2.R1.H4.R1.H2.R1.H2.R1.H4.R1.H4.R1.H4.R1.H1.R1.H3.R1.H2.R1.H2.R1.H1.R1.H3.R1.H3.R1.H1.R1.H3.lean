import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s25003 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 100064887291958) (lf 548869) (lf 548869)) (node (lf 8633859947400709554314) (lf 1035926878798266420) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1495237412451287052) (lf 693636807732150280) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974899) (lf 8781623047872106397734) (lf 974899) (lf 974899))) (node (node (lf 7526974222789667537028) (lf 1117010364661170262) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 7527136375461634375738) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834406084) (lf 936856480001851400) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3211535)) (node (node (lf 5973155849) (lf 7822257242551085383708) (lf 5973155849) (lf 5973155849)) (node (lf 8120639541) (lf 1117010363385823304) (lf 8120639541) (lf 8120639541)) (node (lf 122060556288154) (lf 891802890870751252) (lf 122060556288154) (lf 122060556288154)) (lf 3490121)) (node (node (lf 11208532131) (lf 954857687458938924) (lf 11208532131) (lf 11208532131)) (node (lf 15235342531) (lf 1026938370301657174) (lf 15235342531) (lf 15235342531)) (node (lf 16040911075) (lf 7674728322658879438870) (lf 16040911075) (lf 16040911075)) (lf 112159246352395))) (node (node (node (lf 1204363) (lf 1116998270033264704) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 7822284278442500816950) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 747687700647411720) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 7305766433879904206896) (lf 2040053) (lf 2040053))) (node (node (lf 783713206245867654) (lf 125353654616164) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 11363446580124630417428) (lf 954865384040333370) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122610110881943) (lf 675616911396077580) (lf 122610110881943) (lf 122610110881943)) (lf 3326235)) (node (node (lf 102815008776339) (lf 8265105201110486532124) (lf 102815008776339) (lf 102815008776339)) (node (lf 1414162721943142426) (lf 8456634440) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364418639) (lf 891813885987192852) (lf 69825364418639) (lf 69825364418639)) (lf 3342673)) (node (node (lf 125905692565667) (lf 1116987274044571692) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1117015860944175200) (lf 125907840311429) (lf 125907840311429)) (node (lf 1884388) (lf 7305658340891777351716) (lf 1884388) (lf 1884388)) (lf 1116978478823964700))) (node (node (node (lf 13221798021) (lf 136347495497739) (lf 13221798021) (lf 13221798021)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 62127843434569) (lf 936839987327189000) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 7674737348549831868472) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 136348502524016) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 8265060184905422045248) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48934106603593) (lf 6124994649384040972300) (lf 48934106603593) (lf 48934106603593)) (lf 3457325)) (node (node (lf 6375596059) (lf 8264952087519248678956) (lf 6375596059) (lf 6375596059)) (node (lf 96114251522628260181950494) (lf 112158642667596) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305041) (lf 6789095455934860443670) (lf 15101305041) (lf 15101305041)) (lf 3424613)) (node (node (lf 127005875364007) (lf 864790092957876276) (lf 127005875364007) (lf 127005875364007)) (node (lf 126457193447558) (lf 134699569807372) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986469458690218) (lf 8781505953182282924068) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 819754097556504628))) (node (node (node (lf 614411) (lf 1008922873824018516) (lf 614411) (lf 614411)) (node (lf 3288719405) (lf 963870383332311094) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 1071953475719790600) (lf 14430150867) (lf 14430150867)) (node (lf 991329) (lf 7674755369545411149892) (lf 991329) (lf 991329))) (node (node (lf 118209782145171) (lf 7084360458003596869660) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968320663) (lf 1116998268758130752) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762043093) (lf 7674674273965792755724) (lf 136903762043093) (lf 136903762043093)) (lf 3473723)) (node (node (lf 15101075615) (lf 837764097147093036) (lf 15101075615) (lf 15101075615)) (node (lf 12953575609) (lf 8634112170965712289876) (lf 12953575609) (lf 12953575609)) (node (lf 195719848542244) (lf 6789167513528898502678) (lf 195719848542244) (lf 195719848542244)) (lf 3285391)) (node (node (lf 1333096279248781348) (lf 8634031088580233429044) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 1663051) (lf 936825693675814920) (lf 1663051) (lf 1663051)) (node (lf 110620845065368920025317422) (lf 7305739406784581795878) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 98964502642699)))) (node (node (node (node (lf 286739) (lf 963872584167505978) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 98964503134260) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 792716001010696200) (lf 130305886871749) (lf 130305886871749)) (node (lf 1666396739890462770) (lf 8781478934883053535274) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 1026943869671735392) (lf 253969) (lf 253969)) (node (lf 12550840499) (lf 8412580091001303466042) (lf 12550840499) (lf 12550840499)) (node (lf 1098999269854716100) (lf 909835981346619400) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3326223)) (node (node (lf 1261056277933621256) (lf 954848888547246108) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 991289) (lf 1053965465221333064) (lf 991289) (lf 991289)) (node (lf 1810645) (lf 828753594659684372) (lf 1810645) (lf 1810645)) (lf 3293515)) (node (node (lf 11476983971) (lf 8634040091381441675308) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1053959968065929302) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 8191246163922941165590) (lf 16040911047) (lf 16040911047)) (lf 810733698323546123))) (node (node (node (lf 1597587) (lf 112155286896651) (lf 1597587) (lf 1597587)) (node (lf 792728653582860428) (lf 8486367065097252634678) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 855774093314916360) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 7674728336952530599984) (lf 8523817079) (lf 8523817079))) (node (node (lf 5435957261) (lf 126451354222603) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296319140) (lf 1008908578629353530) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976631495) (lf 765688905285664780) (lf 122609976631495) (lf 122609976631495)) (lf 3227943)) (node (node (lf 15944730714125) (lf 9150593952646429409308) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 954875278705459276) (lf 102816351084699) (lf 102816351084699)) (node (lf 14967038111) (lf 1071961172301299732) (lf 14967038111) (lf 14967038111)) (lf 3473749)) (node (node (lf 125905692565637) (lf 7896026217641687826484) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 125352782200932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925227) (lf 7969759141945038684196) (lf 1925227) (lf 1925227)) (lf 918828887084204043))) (node (node (node (lf 188423) (lf 954875276826345483) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 8486421108292781178934) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192777) (lf 828755793682972680) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130777) (lf 7969930289725995352120) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161207443) (lf 8456634379) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 954868681635692608) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401673) (lf 7453160222693544607756) (lf 5973401673) (lf 5973401673)) (lf 3375413)) (node (node (lf 1302683) (lf 6863008545114027376684) (lf 1302683) (lf 1302683)) (node (lf 106115691372719) (lf 8486466160781729382484) (lf 106115691372719) (lf 106115691372719)) (node (lf 7181475939) (lf 6789140491931134230550) (lf 7181475939) (lf 7181475939)) (lf 3359079)) (node (node (lf 1035927981531652230) (lf 1026919677798449204) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933166964805) (lf 1103483074916057126) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726117) (lf 7969885242734605287460) (lf 15906726117) (lf 15906726117)) (lf 918833285130780683))) (node (node (node (lf 1663115) (lf 116557293158484) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 9150593966940080570422) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761491) (lf 909828284765110280) (lf 1761491) (lf 1761491)) (node (lf 794689) (lf 8191327254005001420868) (lf 794689) (lf 794689))) (node (node (lf 963870385950048390) (lf 8486313007608072929308) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9076626847213796245654) (lf 1008918473160097864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123159866687700) (lf 747680004065902612) (lf 123159866687700) (lf 123159866687700)) (lf 3309887)) (node (node (lf 15101075601) (lf 8486367059599694495788) (lf 15101075601) (lf 15101075601)) (node (lf 1597507) (lf 1053958869493825620) (lf 1597507) (lf 1597507)) (node (lf 15906676963) (lf 7969786155846221561878) (lf 15906676963) (lf 15906676963)) (lf 3359091)) (node (node (lf 58827831877675) (lf 8412679166894570913844) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758980291) (lf 91262015406088) (lf 13758980291) (lf 13758980291)) (node (lf 131407411994799) (lf 8191183122324250886182) (lf 131407411994799) (lf 131407411994799)) (lf 954863185889493046)))) (node (node (node (node (lf 1106053) (lf 102263910432826) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 7822257256844736544822) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 891795194289242120) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 7674737340853250474026) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 123152819290123) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 918836583665827898) (lf 12282388643) (lf 12282388643)) (node (lf 52232641372183) (lf 1071965570347876360) (lf 52232641372183) (lf 52232641372183)) (lf 3326231)) (node (node (lf 10404224882845128286218) (lf 7822338307344378200092) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 136902151184565) (lf 125351842578504) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 972868784883023892) (lf 15101305037) (lf 15101305037)) (lf 3457357)) (node (node (lf 15235113123) (lf 1026915280557473836) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 8634103170363527299168) (lf 55531042086981) (lf 55531042086981)) (node (lf 15503777959) (lf 8191327228716233981974) (lf 15503777959) (lf 15503777959)) (lf 85771235688476))) (node (node (node (lf 4630585349) (lf 123154362794056) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693858444) (lf 918834384642572342) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5302214727) (lf 972867685371379720) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 7969930285327948841008) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187981) (lf 126452293746699) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 1035930177333149754) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 882782497342128140) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408169)) (node (node (lf 1279038238836817932) (lf 85770363600924) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 102816283967642) (lf 963882477960216652) (lf 102816283967642) (lf 102816283967642)) (node (lf 1585320401457315920) (lf 972885277557686292) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211615)) (node (node (lf 1026915284114751620) (lf 819754096684089396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56629748359235) (lf 128651317084266) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545428901930) (lf 7674638258362913259556) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1026915282100977708))) (node (node (node (lf 1368199) (lf 1026932871938015243) (lf 1368199) (lf 1368199)) (node (lf 11745452199) (lf 8412670160794827784246) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298487312) (lf 972870983906312200) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1941725) (lf 7674728344649111994430) (lf 1941725) (lf 1941725))) (node (node (lf 3557007381) (lf 6641602571436743295004) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 1008911877164236864) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426865737) (lf 7969732107153134878732) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 10671579287) (lf 7896026213243641315372) (lf 10671579287) (lf 10671579287)) (node (lf 7084410014100092207262) (lf 8412724220483030745172) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 6789149499130388987926) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 2617548809) (lf 7822338320538517733428) (lf 2617548809) (lf 2617548809)) (node (lf 48933166964745) (lf 738667307118723080) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676909) (lf 8781415882289246978086) (lf 15906676909) (lf 15906676909)) (lf 963869285632622644))) (node (node (node (lf 81000833945388945089052676) (lf 116557293273172) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751766673) (lf 1035927977370370102) (lf 106114751766673) (lf 106114751766673)) (node (lf 1728659) (lf 1071957873766367240) (lf 1728659) (lf 1728659)) (node (lf 3350935) (lf 8781587036667273412678) (lf 3350935) (lf 3350935))) (node (node (lf 3825393685) (lf 810733703289798684) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 963886874261880904) (lf 3825655861) (lf 3825655861)) (node (lf 136354476007636) (lf 855766396733407252) (lf 136354476007636) (lf 136354476007636)) (lf 3195205)) (node (node (lf 123158188507280) (lf 94565516771372) (lf 123158188507280) (lf 123158188507280)) (node (lf 5570617411) (lf 8412724221582542372950) (lf 5570617411) (lf 5570617411)) (node (lf 15906676901) (lf 7674674279463350894614) (lf 15906676901) (lf 15906676901)) (lf 3408249)) (node (node (lf 96218878664867) (lf 8412724202890844700724) (lf 96218878664867) (lf 96218878664867)) (node (lf 1053954476615417994) (lf 104457765552136) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040902830) (lf 8781505954281794551846) (lf 16040902830) (lf 16040902830)) (lf 1026920779659116598)))) (node (node (node (node (lf 1597573) (lf 963875882433953856) (lf 1597573) (lf 1597573)) (node (lf 1351106279510409228) (lf 8486340043499488362550) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 121509793800333) (lf 1071939182068416520) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7305739412282139934768) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 123154363039840) (lf 1433739) (lf 1433739)) (node (lf 6863008549520194945170) (lf 918836587021303866) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 119311441748167) (lf 999913472794427400) (lf 119311441748167) (lf 119311441748167)) (lf 3522841)) (node (node (lf 10671595675) (lf 8634031075386093895708) (lf 10671595675) (lf 10671595675)) (node (lf 1531963) (lf 126452293746760) (lf 1531963) (lf 1531963)) (node (lf 14832738461) (lf 882802288551657492) (lf 14832738461) (lf 14832738461)) (lf 3211601)) (node (node (lf 6778363941) (lf 1053936878321745964) (lf 6778363941) (lf 6778363941)) (node (lf 125907840311491) (lf 1035951067114553440) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 7674728324857902694426) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954848892238331932))) (node (node (node (lf 2483200005) (lf 128649974579211) (lf 2483200005) (lf 2483200005)) (node (lf 4228259887) (lf 1035927976699035702) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 828753594659684360) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7674728341350577111096) (lf 16712130791) (lf 16712130791))) (node (node (lf 1712273) (lf 1117021358502264843) (lf 1712273) (lf 1712273)) (node (lf 30239992635415) (lf 954868679756546112) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798002144061472918) (lf 972854491231715340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3309867)) (node (node (lf 120956816408716) (lf 7084360466799689891884) (lf 120956816408716) (lf 120956816408716)) (node (lf 69823350956087) (lf 1026932872743518284) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025179345) (lf 972891874627551252) (lf 123710025179345) (lf 123710025179345)) (lf 3440993)) (node (node (lf 88859811120685952352403462) (lf 8265006135112823734324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768226848774) (lf 134700240912392) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411962059) (lf 7969822192339821985828) (lf 131407411962059) (lf 131407411962059)) (lf 1116987273641295883))) (node (node (node (lf 598025) (lf 1117004865827602443) (lf 598025) (lf 598025)) (node (lf 16040452263) (lf 8265105215404137693238) (lf 16040452263) (lf 16040452263)) (node (lf 14027423888) (lf 891809487940616200) (lf 14027423888) (lf 14027423888)) (node (lf 1040497) (lf 7969930293024530235454) (lf 1040497) (lf 1040497))) (node (node (lf 1237015) (lf 8412490002516081475612) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1035933474928508992) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288969) (lf 6789194529629104635916) (lf 6510288969) (lf 6510288969)) (lf 3424567)) (node (node (lf 14966579351) (lf 7084387488397454164012) (lf 14966579351) (lf 14966579351)) (node (lf 864796144030826654) (lf 9150593983432754987092) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007331) (lf 7674593214670058078230) (lf 15504007331) (lf 15504007331)) (lf 3506539)) (node (node (lf 3825606693) (lf 9150503893848021368884) (lf 3825606693) (lf 3825606693)) (node (lf 48933703852041) (lf 828739301008310280) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856929895) (lf 7969786164642314584102) (lf 62129856929895) (lf 62129856929895)) (lf 98963563118603))) (node (node (node (lf 95118293049477) (lf 1026938371845161046) (lf 95118293049477) (lf 95118293049477)) (node (lf 864788446912544912) (lf 1116992771199991862) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 972881979022753800) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 5973155863) (lf 7896026204447548293148) (lf 5973155863) (lf 5973155863)) (node (lf 8120639543) (lf 1117009263874179144) (lf 8120639543) (lf 8120639543)) (node (lf 14966939803) (lf 747687700647411732) (lf 14966939803) (lf 14966939803)) (lf 3227975)) (node (node (lf 2885984291) (lf 7896161321232462676012) (lf 2885984291) (lf 2885984291)) (node (lf 14161584323) (lf 9150593984532266614870) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 7969849206241004863510) (lf 61029808365607) (lf 61029808365607)) (lf 3219847)) (node (node (lf 102816082649251) (lf 1026919678603984948) (lf 102816082649251) (lf 102816082649251)) (node (lf 42336231399437) (lf 114354578161672) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856716849) (lf 8781532975879558823974) (lf 62129856716849) (lf 62129856716849)) (lf 100063074762763))))) (node (node (node (node (node (lf 155659) (lf 102263910105146) (lf 155659) (lf 155659)) (node (lf 8633913991695816810634) (lf 1053941276368257076) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912724082885) (lf 738672804676943880) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 6789194546121779052586) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 117656804900950) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 7822284280641524072506) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269854716114) (lf 972885277557686280) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3244303)) (node (node (lf 1261038683465875464) (lf 837755301054070812) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 532537) (lf 117656200593480) (lf 532537) (lf 532537)) (node (lf 120960373571738) (lf 936838887815544852) (lf 120960373571738) (lf 120960373571738)) (lf 3162443)) (node (node (lf 11476967587) (lf 8265105209906579554348) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 8634112172065223917654) (lf 14161633475) (lf 14161633475)) (node (lf 15504007367) (lf 7969876227838769135638) (lf 15504007367) (lf 15504007367)) (lf 117656804573195))) (node (node (node (lf 1335435) (lf 105562176995392) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 7896071254737473241142) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 765702099425329160) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 7969849220534656024624) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 1387137825643986964) (lf 963872582355566650) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135804250415303) (lf 693631310173995020) (lf 135804250415303) (lf 135804250415303)) (lf 3440925)) (node (node (lf 12550627475) (lf 8412679153700431380508) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 136347898544200) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 936849882931986452) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3375445)) (node (node (lf 125906229436579) (lf 819754093060210740) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 123153758945376) (lf 125908377182341) (lf 125908377182341)) (node (lf 16644882660) (lf 7674593222366639472676) (lf 16644882660) (lf 16644882660)) (lf 85770362912779))) (node (node (node (lf 107763146522757) (lf 136348770959432) (lf 107763146522757) (lf 107763146522757)) (node (lf 4228243495) (lf 7896125297933001785398) (lf 4228243495) (lf 4228243495)) (node (lf 53331750395977) (lf 972868784883023880) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 7969885253729721565240) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 136347495825419) (lf 1812127763) (lf 1812127763)) (node (lf 93696104703966975552176150) (lf 8412634137495366893632) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 5973401685) (lf 6272568601973985820684) (lf 5973401685) (lf 5973401685)) (lf 3506477)) (node (node (lf 4228112407) (lf 810742498443296812) (lf 4228112407) (lf 4228112407)) (node (lf 106115691405495) (lf 1117004866230616140) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272273) (lf 6125057705276382412822) (lf 15101272273) (lf 15101272273)) (lf 3457381)) (node (node (lf 819750800901554310) (lf 918833285130944564) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 126458200121478) (lf 134703328296980) (lf 126458200121478) (lf 126458200121478)) (node (lf 1071986469458493610) (lf 7305793448880598712356) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 837768496066019380))) (node (node (node (lf 1155211) (lf 1008922871206674443) (lf 1155211) (lf 1155211)) (node (lf 7583703087) (lf 963870384271835190) (lf 7583703087) (lf 7583703087)) (node (lf 1745107) (lf 855785088431357960) (lf 1745107) (lf 1745107)) (node (lf 991297) (lf 7969903274725300846660) (lf 991297) (lf 991297))) (node (node (lf 118209782210711) (lf 810733699665920028) (lf 118209782210711) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 105561572900928) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136904298930391) (lf 7969885229540465754124) (lf 136904298930391) (lf 136904298930391)) (lf 3506491)) (node (node (lf 12953297041) (lf 7822284272944942678060) (lf 12953297041) (lf 12953297041)) (node (lf 12953575601) (lf 1035944470044786772) (lf 12953575601) (lf 12953575601)) (node (lf 1603336999258325028) (lf 7969759134248457289750) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3309935)) (node (node (lf 1333096278577676296) (lf 954862084565925940) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 12175202411205714526218) (lf 972854491231649800) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 110621361578709332567638062) (lf 7453313359374526644262) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 837769595577647158)))) (node (node (node (node (lf 548883) (lf 1008908580441292858) (lf 548883) (lf 548883)) (node (lf 26941055131685) (lf 1116991672091082804) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 828744798566531080) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 8781505956480817807402) (lf 2023669) (lf 2023669))) (node (node (lf 385055) (lf 1035951068658057312) (lf 385055) (lf 385055)) (node (lf 12148170915) (lf 8486367067296275890234) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 936857579513495560) (lf 1761367) (lf 1761367)) (lf 3227927)) (node (node (lf 1269787) (lf 85769423749148) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 123152819290184) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 882796790993436692) (lf 1810637) (lf 1810637)) (lf 3342667)) (node (node (lf 12013854883) (lf 963864885774172204) (lf 12013854883) (lf 12013854883)) (node (lf 46734412161093) (lf 1117010363386036310) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 7674755344256643710998) (lf 16040911015) (lf 16040911015)) (lf 810733704162213916))) (node (node (node (lf 1597603) (lf 112159514787912) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907620) (lf 8633941017687197483062) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465223) (lf 882795691481792520) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 7969876242132420296752) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288473609) (lf 126453166243942) (lf 3288473609) (lf 3288473609)) (node (lf 134152768102578) (lf 1008908579568877626) (lf 134152768102578) (lf 134152768102578)) (node (lf 118211661586583) (lf 792710503452540940) (lf 118211661586583) (lf 118211661586583)) (lf 3260711)) (node (node (lf 1279038238836817932) (lf 1026906485403975708) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 104466155454634) (lf 8265105227498765598796) (lf 104466155454634) (lf 104466155454634)) (node (lf 123160269340830) (lf 891820483057057812) (lf 123160269340830) (lf 123160269340830)) (lf 3490133)) (node (node (lf 125906229436549) (lf 8264961099116549947444) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 1117018060370149476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 6789194542823244169252) (lf 61030076604459) (lf 61030076604459)) (lf 954857688062918700))) (node (node (node (lf 319495) (lf 963882479503720524) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 918834387058524214) (lf 11879702695) (lf 11879702695)) (node (lf 62127843385361) (lf 882798990016725000) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130745) (lf 8191327247407931654200) (lf 16712130745) (lf 16712130745))) (node (node (lf 12013756563) (lf 9329164400) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 954868682575216704) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901719) (lf 7674521151578461880332) (lf 8120901719) (lf 8120901719)) (lf 3391797)) (node (node (lf 1302679) (lf 7084369473998944649260) (lf 1302679) (lf 1302679)) (node (lf 106115691372703) (lf 963886876006727764) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181492323) (lf 7231862349700968775702) (lf 7181492323) (lf 7181492323)) (lf 3408231)) (node (node (lf 8486322024707295297670) (lf 1035926877187407924) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 1103490773510832196) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 7969930278730879074340) (lf 15906726093) (lf 15906726093)) (lf 954862086109429812))) (node (node (node (lf 1155085) (lf 116555749425163) (lf 1155085) (lf 1155085)) (node (lf 7583834161) (lf 1008906380545622070) (lf 7583834161) (lf 7583834161)) (node (lf 14430134467) (lf 936849882931986440) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 8781623064364780814404) (lf 3227907) (lf 3227907))) (node (node (lf 963870386419851398) (lf 8633886960198017777692) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 9076653869361651826838) (lf 1026932871938015304) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570708) (lf 765694402843820052) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3350935)) (node (node (lf 105563720745104) (lf 864785693971841068) (lf 105563720745104) (lf 105563720745104)) (node (lf 4765294659) (lf 1117009263874408532) (lf 4765294659) (lf 4765294659)) (node (lf 15369789637) (lf 7010591492808599076886) (lf 15369789637) (lf 15369789637)) (lf 3391859)) (node (node (lf 90067113590792198824411146) (lf 8486466143189543338036) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 93461307097096) (lf 129206375243971) (lf 129206375243971)) (node (lf 16040935654) (lf 8781478932684030279718) (lf 16040935654) (lf 16040935654)) (lf 963870385144250422)))) (node (node (node (node (lf 1138821) (lf 1116994971498381370) (lf 1138821) (lf 1138821)) (node (lf 1351106279510458404) (lf 7896044233139708969014) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 114912724033677) (lf 936831191234035720) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 7969885246033140170794) (lf 2023651) (lf 2023651))) (node (node (lf 1302673) (lf 1117015861950873696) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 1008908577555415098) (lf 12282388627) (lf 12282388627)) (node (lf 65426780905495) (lf 936859778536783880) (lf 65426780905495) (lf 65426780905495)) (lf 3408153)) (node (node (lf 10404224882845061103626) (lf 7896161312436369653788) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105565532897460) (lf 125352782102600) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 792726996127137812) (lf 15101304989) (lf 15101304989)) (lf 3490125)) (node (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 1026943867859796064) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 127008828350631) (lf 8781623039076013375510) (lf 127008828350631) (lf 127008828350631)) (lf 918820090991050763))) (node (node (node (lf 1409392645) (lf 123154631229512) (lf 1409392645) (lf 1409392645)) (node (lf 1433647) (lf 954863182198407222) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 1071946878649925640) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7231979461982978293816) (lf 7986798679) (lf 7986798679))) (node (node (lf 11879456909) (lf 126453166358630) (lf 11879456909) (lf 11879456909)) (node (lf 34638441930791) (lf 1116994970223247418) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 891789696731086860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3457321)) (node (node (lf 156132597465100) (lf 1116978477951549468) (lf 156132597465100) (lf 156132597465100)) (node (lf 1564735) (lf 8412724216084984234060) (lf 1564735) (lf 1564735)) (node (lf 123710025212121) (lf 936857579513495572) (lf 123710025212121) (lf 123710025212121)) (lf 3277151)) (node (node (lf 1026919682161262724) (lf 837768491569725492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 56630687899719) (lf 1117021358905032810) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 7969786163542802956324) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1026915279751708683))) (node (node (node (lf 1630343) (lf 1053954470104891403) (lf 1630343) (lf 1630343)) (node (lf 12819226795) (lf 8486457137089800208438) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461298454544) (lf 828759092217905160) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16376496348) (lf 7969876249829001691198) (lf 16376496348) (lf 16376496348))) (node (node (lf 5704491029) (lf 6715389547731715719196) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 1008911878103760960) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973385289) (lf 6789149493632830849036) (lf 5973385289) (lf 5973385289)) (lf 3522869)) (node (node (lf 12819095707) (lf 8412535047308448284716) (lf 12819095707) (lf 12819095707)) (node (lf 864796144299327662) (lf 8486511196778003169364) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789603) (lf 7010510428015306260502) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 3825606695) (lf 8265060178308352278580) (lf 3825606695) (lf 3825606695)) (node (lf 48933703852101) (lf 747674506507681800) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906480301) (lf 6789194543922755797030) (lf 15906480301) (lf 15906480301)) (lf 1026919680415924276))) (node (node (node (lf 81000834017446539126980612) (lf 116556688949259) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 864788446912544912) (lf 1035927978309894198) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972254741) (lf 882809985133166600) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 8191327255104513048646) (lf 3514795) (lf 3514795))) (node (node (lf 5972877333) (lf 6863008536317934354460) (lf 5972877333) (lf 5972877333)) (node (lf 3825655861) (lf 1008922871206674504) (lf 3825655861) (lf 3825655861)) (node (lf 14967087307) (lf 891795194289242132) (lf 14967087307) (lf 14967087307)) (lf 3227973)) (node (node (lf 123158188490896) (lf 8265060173910305767468) (lf 123158188490896) (lf 123158188490896)) (node (lf 6644359235) (lf 8486511197877514797142) (lf 6644359235) (lf 6644359235)) (node (lf 15369543845) (lf 7969822184643240591382) (lf 15369543845) (lf 15369543845)) (lf 3449251)) (node (node (lf 129204361732267) (lf 1008905280094470196) (lf 129204361732267) (lf 129204361732267)) (node (lf 1679437) (lf 107756703088648) (lf 1679437) (lf 1679437)) (node (lf 131407344877742) (lf 7305793449980110340134) (lf 131407344877742) (lf 131407344877742)) (lf 1026920779927552054)))) (node (node (node (node (lf 1204359) (lf 1026926277485690944) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 837769593765707830) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886822541) (lf 891797393312530440) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 7453313364872084783152) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 123153758814219) (lf 1302663) (lf 1302663)) (node (lf 1482805) (lf 7896161328929044070458) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 1071971067906097160) (lf 119311441748119) (lf 119311441748119)) (lf 3195163)) (node (node (lf 102814874558611) (lf 954848890426392604) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576050203) (lf 128650377510984) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 936845484885409812) (lf 1826911) (lf 1826911)) (lf 3244369)) (node (node (lf 6778429477) (lf 9150638997438796218412) (lf 6778429477) (lf 6778429477)) (node (lf 125908377182403) (lf 1035951068054077536) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 7674737332057157451802) (lf 16711999717) (lf 16711999717)) (lf 963856091224653852))) (node (node (node (lf 4630683653) (lf 128652189450312) (lf 4630683653) (lf 4630683653)) (node (lf 7449485359) (lf 100063074910262) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 882796790993436680) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 7969876246530466807864) (lf 16712130775) (lf 16712130775))) (node (node (lf 14027202705) (lf 1117021359777448042) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 963875879145504832) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 999876089398591500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326251)) (node (node (lf 1302559) (lf 810742495758942252) (lf 1302559) (lf 1302559)) (node (lf 69823216705591) (lf 1035940071998275660) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 999913472794427412) (lf 15101321433) (lf 15101321433)) (lf 3514795)) (node (node (lf 100617059360931) (lf 8412580087702768582708) (lf 100617059360931) (lf 100617059360931)) (node (lf 98531217821735768159698950) (lf 134702522892296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411765419) (lf 8191183121224739258404) (lf 131407411765419) (lf 131407411765419)) (lf 94566456066059))) (node (node (node (lf 106507) (lf 112158642372619) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 8412679167994082541622) (lf 16040583343) (lf 16040583343)) (node (lf 15034097808) (lf 909823886718533640) (lf 15034097808) (lf 15034097808)) (node (lf 1040481) (lf 8781623061066245931070) (lf 1040481) (lf 1040481))) (node (node (lf 5838725143) (lf 774704905331245084) (lf 5838725143) (lf 5838725143)) (node (lf 105015642742935) (lf 1035933475868033088) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120967257) (lf 7969786150348663422988) (lf 8120967257) (lf 8120967257)) (lf 3359035)) (node (node (lf 14966841503) (lf 7896044227642150830124) (lf 14966841503) (lf 14966841503)) (node (lf 860289795624386718) (lf 1008922873220038740) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442787) (lf 7969741119849947774998) (lf 15772442787) (lf 15772442787)) (lf 3539307)) (node (node (lf 3288637449) (lf 918833288486420532) (lf 3288637449) (lf 3288637449)) (node (lf 12101460473106039095364) (lf 882782497342062600) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574827) (lf 8781442903887011250214) (lf 69826572574827) (lf 69826572574827)) (lf 98965375549492))) (node (node (node (lf 112710479093893) (lf 1053959969877868630) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 100064014762038) (lf 105564995960976) (lf 105564995960976)) (node (lf 1531272257522401300) (lf 1071961172301299720) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3260685)) (node (node (lf 3825377289) (lf 819740901605031964) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 116556688949320) (lf 4362543157) (lf 4362543157)) (node (lf 14161633435) (lf 765702099425329172) (lf 14161633435) (lf 14161633435)) (lf 3293511)) (node (node (lf 2886000675) (lf 8265096202707324796972) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1008923972731666518) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8781505945485701529622) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 129205167055019) (lf 9150611980239078457396) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535388872717) (lf 118753161543688) (lf 44535388872717) (lf 44535388872717)) (node (lf 7583965233) (lf 7674737338654227218470) (lf 7583965233) (lf 7583965233)) (lf 100064887177270))))) (node (node (node (node (node (lf 286731) (lf 918836587893719098) (lf 286731) (lf 286731)) (node (lf 8633913990596238000266) (lf 1053941277307781172) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 130306155323595) (lf 747680004065902600) (lf 130306155323595) (lf 130306155323595)) (node (lf 811059) (lf 7969786166841337839658) (lf 811059) (lf 811059))) (node (node (lf 7527046286980976582794) (lf 117657073336406) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 7896071256936496496698) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 999906875724562440) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687)) (node (node (lf 1261056277933637652) (lf 7822284264148849655836) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 8120705081) (lf 1026943867054456904) (lf 8120705081) (lf 8120705081)) (node (lf 122059885199514) (lf 972867685371379732) (lf 122059885199514) (lf 122059885199514)) (lf 3195211)) (node (node (lf 12013838499) (lf 8412679162496524402732) (lf 12013838499) (lf 12013838499)) (node (lf 15235375299) (lf 1035945569556414550) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 7674737329858134196246) (lf 15504007335) (lf 15504007335)) (lf 123154362793995))) (node (node (node (lf 1597579) (lf 105561572507659) (lf 1597579) (lf 1597579)) (node (lf 130304007577741) (lf 8265006136212335362102) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 792723697592205320) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007253) (lf 8781505959779352690736) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 125352782102539) (lf 1140957193) (lf 1140957193)) (node (lf 1387139475112755220) (lf 963872583295090746) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311441649815) (lf 738667307118788620) (lf 119311441649815) (lf 119311441649815)) (lf 3490077)) (node (node (lf 6862900449933387776138) (lf 8486466129995403804700) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105015911276699) (lf 7896161338824648720460) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658228184424395685918) (lf 972878680487821332) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391829)) (node (node (lf 99517413499013) (lf 7527091336166825705524) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 1117015861346893920) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2031846) (lf 7969741127546529169444) (lf 2031846) (lf 2031846)) (lf 837764098019508268))) (node (node (node (lf 1105927) (lf 9060728904) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 8265060179407863906358) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418185) (lf 1071947978161569800) (lf 62127843418185) (lf 62127843418185)) (node (lf 2039929) (lf 8191246182614638837816) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 136348770959472) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091763) (lf 918839885556187200) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288983) (lf 6493929530858903093260) (lf 6510288983) (lf 6510288983)) (lf 3522861)) (node (node (lf 6375596055) (lf 9150395803058917769260) (lf 6375596055) (lf 6375596055)) (node (lf 106115691405487) (lf 8265105231896812109908) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976714764496) (lf 6272631657866327261206) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3506533)) (node (node (lf 1035923583015338118) (lf 954862082686779444) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035945575395639430) (lf 1103489670912180246) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1062978719843958954) (lf 7674728330355460833316) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 864790093830291508))) (node (node (node (lf 1269899) (lf 1026937272333533268) (lf 1269899) (lf 1269899)) (node (lf 4362477613) (lf 8412724203990356328502) (lf 4362477613) (lf 4362477613)) (node (lf 14295916739) (lf 882806686598234120) (lf 14295916739) (lf 14295916739)) (node (lf 925793) (lf 7969930296323065118788) (lf 925793) (lf 925793))) (node (node (lf 819742003734659206) (lf 7896017197248293535772) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 1116998269160849472) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136904298930389) (lf 693636807732150292) (lf 136904298930389) (lf 136904298930389)) (lf 3211583)) (node (node (lf 15100780689) (lf 7896071249239915102252) (lf 15100780689) (lf 15100780689)) (node (lf 12953526449) (lf 1035944470984310868) (lf 12953526449) (lf 12953526449)) (node (lf 1603336999258325028) (lf 6789194535126662774806) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342703)) (node (node (lf 1333096279248764936) (lf 9150539922645040398388) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 99740291179273090748661770) (lf 82464848642056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 110621361578709332299202606) (lf 7674674288259443916838) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100064618414134)))) (node (node (node (node (lf 548899) (lf 1035930178205564986) (lf 548899) (lf 548899)) (node (lf 26941055131661) (lf 837769591081353270) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 855766396733407240) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 7674728333653995716650) (lf 2007267) (lf 2007267))) (node (node (lf 81605370723245044590002182) (lf 1053965465221333003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 8633941019886220738618) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 972886377069330440) (lf 52232775720983) (lf 52232775720983)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 1116978477548503068) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 1117015860944044104) (lf 136901614297269) (lf 136901614297269)) (node (lf 1810589) (lf 891803990382395412) (lf 1810589) (lf 1810589)) (lf 3375437)) (node (node (lf 15235080355) (lf 8412724198492798189612) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 117656200806486) (lf 55530505183301) (lf 55530505183301)) (node (lf 16577781959) (lf 7969930271034297679894) (lf 16577781959) (lf 16577781959)) (lf 837755301926486044))) (node (node (node (lf 7158066364012550996100) (lf 116557292929096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 864791191529979958) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6376005711) (lf 891802890870751240) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 7674737344151785357360) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1117019160485757030) (lf 5435957257) (lf 5435957257)) (node (lf 134152566751396) (lf 1026922977138868282) (lf 134152566751396) (lf 134152566751396)) (node (lf 135804653068487) (lf 828739301008375820) (lf 135804653068487) (lf 135804653068487)) (lf 3309863)) (node (node (lf 156132597514260) (lf 1035913684658733084) (lf 156132597514260) (lf 156132597514260)) (node (lf 104466155454618) (lf 8486466156383682871372) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843297) (lf 909834881834975252) (lf 1843297) (lf 1843297)) (lf 3539285)) (node (node (lf 810742502000967812) (lf 8412535051706494795828) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1026937276964839556) (lf 126452293828710) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098570) (lf 7231916400593078714404) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 963864887317676076))) (node (node (node (lf 581639) (lf 1008918473160097803) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 918834387998048310) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 891806189405683720) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16711884985) (lf 8781623057767711047736) (lf 16711884985) (lf 16711884985))) (node (node (lf 14161240211) (lf 136348502573176) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 963875880890449984) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287332425) (lf 6789140486433576091660) (lf 53332287332425) (lf 53332287332425)) (lf 3424565)) (node (node (lf 1564831) (lf 819749695013699628) (lf 1564831) (lf 1564831)) (node (lf 105015911309487) (lf 9150548947436481200212) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 7674584207470803320854) (lf 15504023779) (lf 15504023779)) (lf 3424615)) (node (node (lf 3288653861) (lf 98963563282484) (lf 3288653861) (lf 3288653861)) (node (lf 48933703852103) (lf 1103500669249847366) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906726061) (lf 6494019617145101828134) (lf 15906726061) (lf 15906726061)) (lf 954862086377865268))) (node (node (node (lf 42334217805837) (lf 1117009264881107028) (lf 42334217805837) (lf 42334217805837)) (node (lf 91882494649641645491191824) (lf 1026920778115612726) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14430134419) (lf 972878680487821320) (lf 14430134419) (lf 14430134419)) (node (lf 3293443) (lf 7969930297422576746566) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 810733702350274588) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653868811560468630) (lf 112157702848584) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136354006221012) (lf 792716001010696212) (lf 136354006221012) (lf 136354006221012)) (lf 3547567)) (node (node (lf 123155906789520) (lf 864785694911365164) (lf 123155906789520) (lf 123155906789520)) (node (lf 5033730115) (lf 116556689178708) (lf 5033730115) (lf 5033730115)) (node (lf 15369789605) (lf 7231952421693516349462) (lf 15369789605) (lf 15369789605)) (lf 3252619)) (node (node (lf 90068884478223274941366282) (lf 963869283820683316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 96760244633608) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 7305766428382346068006) (lf 131407344877742) (lf 131407344877742)) (lf 1008906381149601846)))) (node (node (node (node (lf 1204357) (lf 102263910547514) (lf 1204357) (lf 1204357)) (node (lf 1351106279510458380) (lf 8264979114614571089974) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121510062301325) (lf 972859988789870600) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7010591507102250238000) (lf 2023635) (lf 2023635))) (node (node (lf 1433745) (lf 1117015860944044043) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 102262098165818) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 972888576092618760) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3424537)) (node (node (lf 87421711769747) (lf 8412670146501176623132) (lf 87421711769747) (lf 87421711769747)) (node (lf 136351858475188) (lf 1053968763756265544) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832804045) (lf 972870983906312212) (lf 14832804045) (lf 14832804045)) (lf 3539277)) (node (node (lf 1351717) (lf 1026915281496997932) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9150612004428334268512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 6789149501329412243482) (lf 131407143297191) (lf 131407143297191)) (lf 954848891969896476))) (node (node (node (lf 2483134469) (lf 125353386082376) (lf 2483134469) (lf 2483134469)) (node (lf 3288719403) (lf 1008906378532159542) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 765703198936973320) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 7305793459875714990136) (lf 7986798647) (lf 7986798647))) (node (node (lf 14026940557) (lf 128650377510923) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930775) (lf 102263038017594) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 909804095509004300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522857)) (node (node (lf 10537361549) (lf 6715425585324827770924) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244535) (lf 8486511192379956658252) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025212113) (lf 972886377069330452) (lf 123710025212113) (lf 123710025212113)) (lf 3318163)) (node (node (lf 1026919682631049348) (lf 7822257255745224917044) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98530627489893313900199942) (lf 136347898544240) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407546245291) (lf 7010591500505180471332) (lf 131407546245291) (lf 131407546245291)) (lf 1053936877918584843))) (node (node (node (lf 139273) (lf 112159246647372) (lf 139273) (lf 139273)) (node (lf 16040452267) (lf 954863184077553718) (lf 16040452267) (lf 16040452267)) (node (lf 15034097868) (lf 855780690384781320) (lf 15034097868) (lf 15034097868)) (node (lf 69826438225983) (lf 7674737351848366751806) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5704687637) (lf 7822194192156302082076) (lf 5704687637) (lf 5704687637)) (node (lf 105015642841255) (lf 1026926275673751616) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901717) (lf 6789167508031340363788) (lf 8120901717) (lf 8120901717)) (lf 3359031)) (node (node (lf 14966579355) (lf 819749697698054188) (lf 14966579355) (lf 14966579355)) (node (lf 864796144299327646) (lf 8634085149367948017748) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15772475619) (lf 7231871356900223533078) (lf 15772475619) (lf 15772475619)) (lf 3441003)) (node (node (lf 3288653833) (lf 8412634130898297126964) (lf 3288653833) (lf 3288653833)) (node (lf 44535120437257) (lf 765688905285599240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1067481769849749676) (lf 7305703377987562766374) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 1053941278180196404))) (node (node (node (lf 112710479126669) (lf 1008923973335646294) (lf 112710479126669) (lf 112710479126669)) (node (lf 105564995961004) (lf 1053942375879884854) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531272257522516036) (lf 891817184522125320) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3178765) (lf 8191327260602071187536) (lf 3178765) (lf 3178765))) (node (node (lf 3825393673) (lf 7084369465202851627036) (lf 3825393673) (lf 3825393673)) (node (lf 66524279136309) (lf 1035944469373550664) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967005387) (lf 936831191234035732) (lf 14967005387) (lf 14967005387)) (lf 3162439)) (node (node (lf 1335331) (lf 918828889500385324) (lf 1335331) (lf 1335331)) (node (lf 13356277955) (lf 8634085150467459645526) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 8191183113528157863958) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3539321)) (node (node (lf 129204227498147) (lf 9150593965840568942644) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535388921925) (lf 108856348934152) (lf 44535388921925) (lf 44535388921925)) (node (lf 7584211025) (lf 7674728331454972461094) (lf 7584211025) (lf 7584211025)) (lf 1053942377691824182)))) (node (node (node (node (lf 1335431) (lf 105562176880704) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 864791188845625398) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 936833390257324040) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 7969822198936891752496) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 1053967664244621323) (lf 1433735) (lf 1433735)) (node (lf 1387139475112869924) (lf 8265096210403906191418) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 122610110881991) (lf 999917870841004040) (lf 122610110881991) (lf 122610110881991)) (lf 3277083)) (node (node (lf 10537361555) (lf 9150539909450900865052) (lf 10537361555) (lf 10537361555)) (node (lf 1414164371814629418) (lf 128651317035080) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690001951) (lf 972874282441244692) (lf 53332690001951) (lf 53332690001951)) (lf 3260753)) (node (node (lf 55528894341157) (lf 1116987273641852972) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1053965465624068192) (lf 125908377247941) (lf 125908377247941)) (node (lf 16644882660) (lf 6494001601647080685604) (lf 16644882660) (lf 16644882660)) (lf 1008892084880637963))) (node (node (node (lf 11074117765) (lf 9060614216) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 1116992771199664182) (lf 3154468903) (lf 3154468903)) (node (lf 1712209) (lf 891803990382395400) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 8191237175415384080440) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 128651317035019) (lf 1204243) (lf 1204243)) (node (lf 65424633159703) (lf 105560633049152) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777753) (lf 1071933684510261260) (lf 1777753) (lf 1777753)) (lf 3375405)) (node (node (lf 2080595991) (lf 7822230229749414133804) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672799) (lf 1053954471447314508) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101321425) (lf 999917870841004052) (lf 15101321425) (lf 15101321425)) (lf 3375461)) (node (node (lf 127005338427555) (lf 864790092018352180) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 134703462531080) (lf 127008023044291) (lf 127008023044291)) (node (lf 129207851638955) (lf 8781478931584518651940) (lf 129207851638955) (lf 129207851638955)) (lf 94567329153068))) (node (node (node (lf 221195) (lf 963886877550231636) (lf 221195) (lf 221195)) (node (lf 8781505959783715651750) (lf 8486466144289054965814) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 936845484885409800) (lf 1728595) (lf 1728595)) (node (lf 1040449) (lf 7674737355146901635140) (lf 1040449) (lf 1040449))) (node (node (lf 5838921751) (lf 6715425576528734748700) (lf 5838921751) (lf 5838921751)) (node (lf 135802505322663) (lf 1053947873438023744) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901705) (lf 7231952416195958210572) (lf 8120901705) (lf 8120901705)) (lf 3391803)) (node (node (lf 12953313437) (lf 8412553061706957799468) (lf 12953313437) (lf 12953313437)) (node (lf 1581121) (lf 1026937270790029396) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 8781397859094644441110) (lf 1876069) (lf 1876069)) (lf 3162479)) (node (node (lf 3825508361) (lf 8412670159695316156468) (lf 3825508361) (lf 3825508361)) (node (lf 12101460469257547055112) (lf 891789696731021320) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 69826572574823) (lf 7010591501604692099110) (lf 69826572574823) (lf 69826572574823)) (lf 1116991672963498036))) (node (node (node (lf 112711552966797) (lf 117656804786262) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995944592) (lf 1116992771602710582) (lf 105564995944592) (lf 105564995944592)) (node (lf 119311307530437) (lf 891820483057057800) (lf 119311307530437) (lf 119311307530437)) (lf 3326221)) (node (node (lf 5972860937) (lf 819740902544556060) (lf 5972860937) (lf 5972860937)) (node (lf 466997) (lf 1008923970718318664) (lf 466997) (lf 466997)) (node (lf 122060556353738) (lf 792723697592205332) (lf 122060556353738) (lf 122060556353738)) (lf 3342663)) (node (node (lf 3422871587) (lf 8412670155297269645356) (lf 3422871587) (lf 3422871587)) (node (lf 13624729795) (lf 8486529212276024311894) (lf 13624729795) (lf 13624729795)) (node (lf 13208400242012121219142) (lf 7305793441184017317910) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3383707)) (node (node (lf 129205167022243) (lf 1026919679543509044) (lf 129205167022243) (lf 129205167022243)) (node (lf 12248998395249496195084) (lf 122052099080200) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 974947) (lf 7969885243834116915238) (lf 974947) (lf 974947)) (lf 1116992772475125814))))) (node (node (node (node (node (lf 548875) (lf 954865384912748602) (lf 548875) (lf 548875)) (node (lf 8633913991695749628042) (lf 1116991671688364084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 114912724082829) (lf 765694402843820040) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 7969822195638356869162) (lf 679987) (lf 679987))) (node (node (lf 7527046286980775231620) (lf 1026943867054456843) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 8265006138411358617658) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269653364932) (lf 1071964470836232200) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293455)) (node (node (lf 10330573028832359645192) (lf 864776898818342940) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 8120705081) (lf 1035951066443415624) (lf 8120705081) (lf 8120705081)) (node (lf 1843421) (lf 792724797103849492) (lf 1843421) (lf 1843421)) (lf 3244363)) (node (node (lf 15235063971) (lf 8486466138791496826924) (lf 15235063971) (lf 15235063971)) (node (lf 8338874188302428700867) (lf 1035945570495938646) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16577847527) (lf 7969885235038023893014) (lf 16577847527) (lf 16577847527)) (lf 810733703893778460))) (node (node (node (lf 1335443) (lf 112159246352456) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 8412580088802280210486) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 828752495148040200) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007221) (lf 7305793455477668479024) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 126452897808486) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 8412724206189379584058) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 747674506507747340) (lf 135804250415255) (lf 135804250415255)) (lf 3211559)) (node (node (lf 1286173) (lf 963856089681149980) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 8265096220299510841420) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321431) (lf 972881979022753812) (lf 15101321431) (lf 15101321431)) (lf 3424597)) (node (node (lf 125906229502117) (lf 7822239241346715402292) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 1117018059967430756) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2031844) (lf 6789167521225479897124) (lf 2031844) (lf 2031844)) (lf 864785695783780396))) (node (node (node (lf 73735) (lf 954875280248963148) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 8412634131997808754742) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192781) (lf 792726996127137800) (lf 62128917192781) (lf 62128917192781)) (node (lf 1693419988264353848) (lf 7674755362948341383224) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 12013723795) (lf 9060728944) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 7896161332227578953792) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882121) (lf 7231799293808627335180) (lf 66526426882121) (lf 66526426882121)) (lf 3309873)) (node (node (lf 6375858207) (lf 810742499382820908) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405471) (lf 8412679184486756958292) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 6493992586751244533782) (lf 6913040483) (lf 6913040483)) (lf 3539301)) (node (node (lf 1035927981061849222) (lf 1008905279020531764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535120453701) (lf 1103500666028621846) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071985919098699946) (lf 7674737337554715590692) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 98960878764043))) (node (node (node (lf 1400971) (lf 1053958868151468043) (lf 1400971) (lf 1400971)) (node (lf 7583703085) (lf 1008906379606097974) (lf 7583703085) (lf 7583703085)) (node (lf 14295916691) (lf 891813885987192840) (lf 14295916691) (lf 14295916691)) (node (lf 925761) (lf 8781587035567761784900) (lf 925761) (lf 925761))) (node (node (lf 963857191810515078) (lf 8412526031313100505116) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9076653869361651925142) (lf 954875276826345544) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454570708) (lf 738672804676943892) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277119)) (node (node (lf 15101075613) (lf 8412580083304722071596) (lf 15101075613) (lf 15101075613)) (node (lf 106115624272048) (lf 1053958868554301524) (lf 106115624272048) (lf 106115624272048)) (node (lf 195719848296484) (lf 7674638250666331865110) (lf 195719848296484) (lf 195719848296484)) (lf 3482023)) (node (node (lf 1400875) (lf 954862085505450036) (lf 1400875) (lf 1400875)) (node (lf 12175328513094792527882) (lf 90162369560584) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 110621361574202983892762670) (lf 7969822193439333613606) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 918834388870463542)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053944576715079738) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 7527109351664846848054) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510062301381) (lf 882787994900283400) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 7969876238833885413418) (lf 2007251) (lf 2007251))) (node (node (lf 1187979) (lf 123154362925152) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 864793390553235514) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 999907975236206600) (lf 48934106488855) (lf 48934106488855)) (lf 3293463)) (node (node (lf 10404098780955983101962) (lf 85770363273244) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184567) (lf 123153758814280) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 936839987327189012) (lf 15101305045) (lf 15101305045)) (lf 3440973)) (node (node (lf 12013887651) (lf 1008900882047959084) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1117010363788755030) (lf 55531042054213) (lf 55531042054213)) (node (lf 16577781927) (lf 8191291199919214952470) (lf 16577781927) (lf 16577781927)) (lf 85766739034123))) (node (node (node (lf 872488965) (lf 117656804573256) (lf 872488965) (lf 872488965)) (node (lf 1062944631225090188) (lf 864791192469504054) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747535) (lf 936838887815544840) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 7969885249331675054128) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436219409) (lf 1117019160754192486) (lf 5436219409) (lf 5436219409)) (node (lf 134152768102564) (lf 1026922978078392378) (lf 134152768102564) (lf 134152768102564)) (node (lf 122609976533143) (lf 855760899175251980) (lf 122609976533143) (lf 122609976533143)) (lf 3375401)) (node (node (lf 156132597514252) (lf 1116978477548830748) (lf 156132597514252) (lf 156132597514252)) (node (lf 104466155389082) (lf 8634040108973627719756) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018385) (lf 936856480001851412) (lf 53332690018385) (lf 53332690018385)) (lf 3359063)) (node (node (lf 1026919682631049378) (lf 819754095744565300) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1630279) (lf 1117021358502314090) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 7305703376888051138596) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008900880973791243))) (node (node (node (lf 1237127) (lf 1026932874287022156) (lf 1237127) (lf 1237127)) (node (lf 16040468655) (lf 7896161326730020814902) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 936842186350477320) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1121531563521802424) (lf 7305793463174249873470) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 945853788618670227) (lf 136347898544139) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107859607) (lf 963875881829974080) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510288981) (lf 7010501415318493364236) (lf 6510288981) (lf 6510288981)) (lf 3473717)) (node (node (lf 1826975) (lf 7822239236948668891180) (lf 1826975) (lf 1826975)) (node (lf 105015911309471) (lf 963886876946251860) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 6494001593950499291158) (lf 15772459235) (lf 15772459235)) (lf 3457383)) (node (node (lf 3825524773) (lf 98964502806580) (lf 3825524773) (lf 3825524773)) (node (lf 44535120453641) (lf 76967156219912) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 6789167522324991524902) (lf 15906676941) (lf 15906676941)) (lf 963869285364187188))) (node (node (node (lf 80999653353768227677749252) (lf 1117009265149542484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106114751783085) (lf 1026920779055136822) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728707) (lf 999900278654697480) (lf 1728707) (lf 1728707)) (node (lf 3318163) (lf 8191291226307494019142) (lf 3318163) (lf 3318163))) (node (node (lf 1543675913) (lf 9150395794262824747036) (lf 1543675913) (lf 1543675913)) (node (lf 1515577) (lf 112158642372680) (lf 1515577) (lf 1515577)) (node (lf 136354476007638) (lf 828744798566531092) (lf 136354476007638) (lf 136354476007638)) (lf 3178821)) (node (node (lf 123158188507292) (lf 954857684640268332) (lf 123158188507292) (lf 123158188507292)) (node (lf 5033746499) (lf 1117009264277127252) (lf 5033746499) (lf 5033746499)) (node (lf 15906676933) (lf 7305739397988488773654) (lf 15906676933) (lf 15906676933)) (lf 3375481)) (node (node (lf 90068884532267569981440010) (lf 963869284760207412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772246211) (lf 101158828015624) (lf 15772246211) (lf 15772246211)) (node (lf 16040935598) (lf 7969849215037097885734) (lf 16040935598) (lf 16040935598)) (lf 1008906378532012043)))) (node (node (node (node (lf 1335429) (lf 954868683179196480) (lf 1335429) (lf 1335429)) (node (lf 1351104630041640972) (lf 8412553067204515938358) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130306155323533) (lf 999881586956746760) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7231952435987167510576) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 102263037689914) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 972891874627551240) (lf 122610110882003) (lf 122610110882003)) (lf 3490073)) (node (node (lf 102815008792731) (lf 8486457122796149047324) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 126451354222664) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832803997) (lf 828759092217905172) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 3557138469) (lf 1035922479812231212) (lf 3557138469) (lf 3557138469)) (node (lf 117111747289283) (lf 1026943868799320160) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805189808295) (lf 7305658335394219212826) (lf 135805189808295) (lf 135805189808295)) (lf 954848888546885643))) (node (node (node (lf 4630618117) (lf 126452897726536) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 1026920777310076982) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 792724797103849480) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 7453367412465659838520) (lf 7986667575) (lf 7986667575))) (node (node (lf 1450129) (lf 128652189499498) (lf 1450129) (lf 1450129)) (node (lf 31339772698647) (lf 1116994970625966138) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 936825693675880460) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3195179)) (node (node (lf 14832345229) (lf 6862999537914772619308) (lf 14832345229) (lf 14832345229)) (node (lf 69823350956091) (lf 1008918474234003532) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101321437) (lf 936859778536783892) (lf 15101321437) (lf 15101321437)) (lf 3342687)) (node (node (lf 6912663591) (lf 7896044232040197341236) (lf 6912663591) (lf 6912663591)) (node (lf 98531217785703672605851654) (lf 16441835528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130307900137643) (lf 7305739405685070168100) (lf 130307900137643) (lf 130307900137643)) (lf 94565516541963))) (node (node (node (lf 4899086345) (lf 112157702848523) (lf 4899086345) (lf 4899086345)) (node (lf 12819226791) (lf 954863185017077814) (lf 12819226791) (lf 12819226791)) (node (lf 123159329734800) (lf 882802288551657480) (lf 123159329734800) (lf 123159329734800)) (node (lf 1040505) (lf 7969885257028256448574) (lf 1040505) (lf 1040505))) (node (node (lf 46732801187861) (lf 7895981168451274506268) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 1026926276613275712) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 7969759128750899150860) (lf 66526963769417) (lf 66526963769417)) (lf 3408183)) (node (node (lf 12819095703) (lf 819749698637578284) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299262110) (lf 1008922872280514644) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504007363) (lf 7305658333195195957270) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 3825524745) (lf 918833287546896436) (lf 3825524745) (lf 3825524745)) (node (lf 48933166948361) (lf 792710503452475400) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 7453277330577507614758) (lf 1957999) (lf 1957999)) (lf 98965107114036))) (node (node (node (lf 112711552868493) (lf 1008923970718318603) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318457409680) (lf 1053942376819408950) (lf 97318457409680) (lf 97318457409680)) (node (lf 1531272257522515988) (lf 936853181466918920) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3195149)) (node (node (lf 5972877321) (lf 7822239228152575868956) (lf 5972877321) (lf 5972877321)) (node (lf 466999) (lf 116555749425224) (lf 466999) (lf 466999)) (node (lf 14967005339) (lf 972859988789870612) (lf 14967005339) (lf 14967005339)) (lf 3211591)) (node (node (lf 2617548835) (lf 918828890439909420) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 1008923971792142422) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 8781478923887937257494) (lf 1892455) (lf 1892455)) (lf 3187075)) (node (node (lf 129205167038635) (lf 1008905281033994292) (lf 129205167038635) (lf 129205167038635)) (node (lf 44535388921869) (lf 111055640625160) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584210993) (lf 7969876236634862157862) (lf 7584210993) (lf 7584210993)) (lf 100064618741814)))) (node (node (node (node (lf 1597575) (lf 105560632983563) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 7527136373262611120182) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 972862187813158920) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 8781478938181588418608) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433759) (lf 125351842578443) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869908) (lf 954865383100809274) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 135804653084887) (lf 1071975465952673800) (lf 135804653084887) (lf 135804653084887)) (lf 3293467)) (node (node (lf 12550643867) (lf 954848891365916700) (lf 12550643867) (lf 12550643867)) (node (lf 1414164371814629402) (lf 136347495825480) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701855) (lf 855785088431357972) (lf 69825498701855) (lf 69825498701855)) (lf 3293521)) (node (node (lf 99517413499043) (lf 94566456623148) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 1053965466563592288) (lf 117111747289221) (lf 117111747289221)) (node (lf 16644882660) (lf 6789149506826970382372) (lf 16644882660) (lf 16644882660)) (lf 85769423388683))) (node (node (node (lf 13221601413) (lf 7516782603) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 100064014434358) (lf 4228243499) (lf 4228243499)) (node (lf 53331750412361) (lf 909818389160312840) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577781975) (lf 8781532985775163473976) (lf 16577781975) (lf 16577781975))) (node (node (lf 1543675923) (lf 128652189614186) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855654) (lf 105561572573248) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348821) (lf 6051207673089068548108) (lf 53332287348821) (lf 53332287348821)) (lf 3440941)) (node (node (lf 4228112411) (lf 7896017206044386557996) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 1117004865827897420) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305049) (lf 6125012669280108625942) (lf 15101305049) (lf 15101305049)) (lf 3391845)) (node (node (lf 127005875298467) (lf 9150449850652492824628) (lf 127005875298467) (lf 127005875298467)) (node (lf 117661100425350) (lf 134704670638088) (lf 117661100425350) (lf 117661100425350)) (node (lf 1071986469458690250) (lf 7969849213937586257956) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 819754097288069172))) (node (node (node (lf 352267) (lf 963886877818667092) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 8634040096878999814198) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 972874282441244680) (lf 5839167571) (lf 5839167571)) (node (lf 991345) (lf 7969885260326791331908) (lf 991345) (lf 991345))) (node (node (lf 84023517546408279781031942) (lf 6862999529118679597084) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322647) (lf 1053947874377547840) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509781) (lf 7453313345080875483148) (lf 123709622509781) (lf 123709622509781)) (lf 3440955)) (node (node (lf 15100797085) (lf 837764096207568940) (lf 15100797085) (lf 15100797085)) (node (lf 106115691389105) (lf 1026937271729553492) (lf 106115691389105) (lf 106115691389105)) (node (lf 195719848542276) (lf 6494019608349008805910) (lf 195719848542276) (lf 195719848542276)) (lf 3244399)) (node (node (lf 3825606665) (lf 8486457135990288580660) (lf 3825606665) (lf 3825606665)) (node (lf 12101460473106039078920) (lf 909804095508938760) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 69826438324327) (lf 7231952430489609371686) (lf 69826438324327) (lf 69826438324327)) (lf 98965107228724))) (node (node (node (lf 6346382602072256233604) (lf 1117010364392734806) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 864793387868880954) (lf 1466419) (lf 1466419)) (node (lf 121510599237829) (lf 909834881834975240) (lf 121510599237829) (lf 121510599237829)) (lf 3162383)) (node (node (lf 5973155861) (lf 7084387479601361141788) (lf 5973155861) (lf 5973155861)) (node (lf 8120639541) (lf 117655261069384) (lf 8120639541) (lf 8120639541)) (node (lf 122060556353690) (lf 828752495148040212) (lf 122060556353690) (lf 122060556353690)) (lf 3408201)) (node (node (lf 6644097059) (lf 954857686519414828) (lf 6644097059) (lf 6644097059)) (node (lf 14161600707) (lf 8634103164865969160278) (lf 14161600707) (lf 14161600707)) (node (lf 13208400242012121219110) (lf 7453367393773962166294) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 100064618266635)) (node (node (lf 6862972516324592599178) (lf 1035926877858742324) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1495239061920104460) (lf 130849265844232) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974931) (lf 7969930279830390702118) (lf 974931) (lf 974931)) (lf 100064618856502))))))
set_option maxRecDepth 524288 in
private def p25003 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10ce2198eda8ebb10ac78e474d80b63c82086c05d021901ce02d807283db017c0f6410f80ba043a089c05d02250ede02683b680df016c03743e580c20f921dac04d07690eee02683ba877301341dc411180ba04420dcc04b0371037e02480de87c701841f1407180b601c20f7c05f03dd1d063b9874c8db31dcc36c46958ee61a5239dc7730e8119fe3bb867e8e071ddc3ae46ed8eee1c0a369c6ed0da51b1637686c48d6b1bb435a46998dda1a62395c73b0e551c4e39d87128e031cec38046a58e761a923abc7670ead1d3e3b3874e8e231d9c38847438ece1d0a304c77d0c111d463be87508e931df43a446eb8dd61d9239bc6eb0e6d1c8637587208e6b1cd43b147338ec21cca378c7790de118263b486089ec30c6c09f823f067d3bee0288efa9ebf145c7594ebf8c763afa752c0671d493a9e0338ea69d2302e4748408780c6021a041c06301050ab631382ac838701440e143f180d20fc20e5c0510395071e02881c6838b01440e241c980a20722103c067040d07fe03381fe8403019c1004e7d80ce39f2102c0670409120e312848281cb013c07240eb809e03aa076c04f01d90206031808080ff018c03f408580c60212074c04f01d1039e02780e68aeb188c2ba44898c4a1222242c625090912063128480890f189424342ab8c4e0aaa157c627055d0aa631382a88c9f1884327412580ca04921e1c05307853a6e3138e9a9ebb0df41df4e7780a239da7adc5cb0ca53d6636786c18ece1b027abc4171d113d560d885cf0ca53bde0278ef69ea7174c1154f518a7e194a7a7c14f0a7605b27a6c53b02dd0f1602983c49e9719342774f498a563d1e23485029e8b02e422c46e98e6a1ba262dc1d303ae316a385c6eb0e153ce60288f389e87052c0504e7f80ce39fa342c09f0bdd0236342808c8cd702ec050400f801e19ac33c4f419dc601ca47fc8f3067223fa79fc24f04f53cf61e78f3b8bf2113a79cc58b03893cde29d84b69e6b017c3374edf808e018476f8f1a8edb01443b6476b8ed61d2a1f3c36f07cd3cce1b281709e631bdc382c7790e093cbe033824901413cb605b816c9e57014412580a09e530f542264f25827e01747924f27816e0282792c0c3057619ba791c01d01413c8601780729e3f02e40504f1b8852011c1b78f1a9e3b011c78dc3cf076d3c6638b844e9e2f02c4050476d8b220f0a344c689011919ae3b6866a9e2b19541a04f13841209da3bdc09f04ed0f9e2d583e68cff19fc046476b8ef61dac3044f118a86116a373c7610dcd3c3e049809f04f53c3610482728d731cd435c4f0b809e056425080e68d3f04fc02e869e8de71db43794f09830608b237ec6eb0df93c1e1af827a9e0b093c2f7469f867e043437487350d3d3b8e771808c8d031a040464ed386360234769810c9db3060476c4f038cae2ea20f5c31b03d53b1e0288ec69e0302dc1b289e08dbb1dec36e4eff86ca0b9a77ec0b704f53ba639086eb0cf92786125827a9233196456f422180c602cc1108ee88ce319c439048eb9232278406988ea9233034406a89188cdb1ae400787350cd93bee12581c283c3078477cc6cf0d671d9c3594ef782960392763c24b1d8d280e32c8a029de33bc45d946878d0e0232392c77b0e493bd6141829e9de7199c5d84ef18cbe2ec2777c28305393bb6142831f86760c7a768c25b0bdd080e027815704051ade0f6808d1da21ada775c17b0af606e2354c76d0d5119be024808d0cde037a36dc77d0db519de3bc86769dd300f403f4ee78d4e3b963bc86b69dc719fc3bb86749dc3176c4964edf8dfa19c604686710d111a0e341808c9dbb0dac04683b70d061be63b686f89db70dbc24883ba84db09b404646c780d20282345c76d0d1519be345876d0d0509b6343826d0cde1b1a76cc25700a20b2c0e1469d8ec21a7276bc14d01413b560cd8b708d371de434d46f58eee1bd2769c69b1da31de43404ecf849a1aae1b183568d1b1a343b086aa9d9b05341ab41b580ce06d2356c66f0d591d4e3bd875284070b3407241b584a6080a0d7c1af002e06d2765c09506b53b2602882571d8f06040e14ec580a2095c0c081c49d87006401581ac9d830d544d0865913390d5632b865f133d0d4e1aa809f06a53ac675886da9d7f1894270864e9d7b062c0c6861e9d771dc4365c77b0d953ae6313828705553ade31e8621061e193a75ac26b13213ace310846109c2120a36ac77d0da93ac63be86c88e4f037416046978ee61c9a339c6730d2d3abe02c84c918291cbe391877d0e5d3ab6068829e9d570cb4197829504013aa614f86a30d9b1dcc3664ea784a607fa752c251040110762e5850b07da1072751c4c108be11d2750c32d0662019c0c1825304013a7e25784a9019d0f0602983c11d3b160c2c6861e9d370a241544185830a061c30f44b38c7e12cc74cc05307810efe02983be9d2f193427849999d2e174c2e585650a92266274bc5d313213a56288842282e7052c0b6416f82e6024c0b74e938ba6194a748c53d08b53a3e2d385a10c72193a746c0b706ca09ea745c24f0be112e625c861509653a262a086528a6b14d43294537829e05b429b86529d0f014c1ba83c09d0b11ac236861d0c1e0aa4741c1ab034600b2740c5190ca539fe12a82029cfb06240ff473f8ef61cfa73dc5110ca539e62328467005939de0c482510395) (q (ReplayFast.packedGroup 6 0x33ae19d8e0a91971cac23a44238a32108a397c5f10b8d040e081885f0e5d21be83d86d090bf197c32b88ca900715843f5c7430d9d1fa61408eac8fa30a0414f47cd8a1e41323e1c5e50e6a1a1a3e0c4d50c8d1e660cc908082071e6408147a18a1a194a3ccc06300ca143409c479189c21884230863b078212da081c08f012e05b4809831105de1e2c08187e30f821fa4141829f0da21cac04b808f00d201940b685071f8e140c3f5845d10dd1e2e3c580d301a21f323c5c78b01aa1e62081c10306220bbc7d38097011e01a40338065100e1f34142829f0d921b540b68fc710be18dc06e87d10581040e04c802303861e843c6828505de0c443c5829f0da219cc1b0810300b21e423d0c3110132008c0e182ef0f421f0c140829f0da219cc1b0810300b2200a44bc89701ee0aec688410382062fc415d8be899cb025c047816c912f2fc407b8d268fa333ac18d8ce48e4f18dc39347a1862202641778fa7012e01a403287a120ee1404281851b08ba0d6c14284950fa2221414f833b0da233c45f8872b01ee11da3d0c097011e1e82440c45f10df130c23b472f812e023c44b872f0f43141c0b6472f912e1e843fe806900ca41dc28085031102146c22e846310de125631b80dd0986034c24a872f08ed225e0b38896a10b11dc841c29f1f531b4c3964fa7812e3ea22c0c5810c3d22fe3ab86e0912f3e9c44b47f58fea0cec45f50818a92158283fc099011e09da83ec6270ca541ee3958476a0f3116c211507780d201947a350759dbe0b02839c63b0c9d41c61288189038941be1259066a0db00fc0414191831e064430f506b8c3e0644198506980be08d4343506783020712832c53b0a5509ce1b28272a0c715ec1dc506187e2142c80b505f82a60c9c092505d816e3b5a82dc51120b31024329505786ca09d282ac0b7029e0282829c24920a5383e70782491c55414e10d9051830607fa710c36506c23882572c65f0cae2c82570c66315ca196432e8ae095cb2ed43338ae48cc7197c32b866315c5413e23584ad0702187a81ec04f20793fae2348feaa09b137c7fb504b8a921592427c0411f0920d681880a100ca0cc2413c835104e0e3c427483587220e2c41a503f87ee0fd46585039862e05340b8863b09c60d4c3279039207e0d4c0a6816b023e0cc2824ccb901ee3282823c61f0b060e0474c4c0781e6301a822cc0917da03cc62f504383aa329a820c1d51a2140fe0a69014a07b014c25c503b817202c465b503985120c4a81bc02f07ee01c281ac3d907aa360a819c67500dd40c603382530141030e05f80c3194540be020802ca05b155c815c6410c3d40a604a85ee82f308d40bc820b03d9409e0a880c501d9409631e830d0c9d09f611280b3010509d613e809504e9382e0f485db1c15408e09b8edaa0430d0c147832a856b379c15a8d5aa03f151c2b044bf88be12fc23b501d8e921cf280dc50f0ca540662878480a02f11a427f501584a60d62809c4e5201540461be8e98875b1cec3aa43a5874a00641d6500f807e102c1bb83a6a01b1b4c14e48b18c3615d2454c8b10cb222a2805c5092013118c241500785120cc2802c7250e7e157c3018474a007118c2435001834e0ab27ffc28905593ff608f81389ff70e742434ff988c212127fbc46109053fd61ce85749fe7176c2d84ff18a9e16fa7f7c50b07da13f27f6c50d1fd7047c27f4fe98de21c622a8c5530aa200b27f3c16502be02827f2c0d702613f8e36282169fc307dc2e04fdf83ee0caa190c28306413f760c182009fb7018402d8fda9fb3018402f8fd89fb7111c1ff4fd98a9216ca78bc0631e2d3f5e00a81ac9fab142c2814fd386ea0efa3b5c76b0afd3f4601f808086830c6c1a04fcf8cee1bda717c5550b7d389e7e78e2f07ae389a7e7c3cb07a238aa7e6c0c51ded3f2e0a880c5024910962e984249f9315cc1d44fc788d2141c29384fc9f8b06bc0d8828b05553f0e1ba84af077d3f06054803707f601ca7c1c5c91f053efe09280cd09f93ef60a5836302e13eee28a86250ca53ee603181389f6f145c3294fb585920b4c7d9c38106fe187a769c05f047e3b4a7d8c379074d3ebe12680b706c609ca7d6c28705513eae05d827a9f5300840724fa78cca23127d2c53d02e13e8e0ac80e49f43172c2e24f9f849e09da7a1c04f1e853e7604f816a9f1f0d8c05b8f8e9f3702dc22c4f99849a3c1a7cbc5431d2d3e5618d813f02193e4e0a6816a9f230d8c13d4f8f849a09ea0c3c2230b8a186c0c3854f055606ca335c24d02b619aa7c6c36b07693e2e24580e69f1317341174f8781ce00a41df4f8586f20eaa16bc2df05ae187a7c1c54f0b893e062b6861e9eff0fec0384f7d8a2a120a7bdc64d062d3de601581b29eef0a9c0d94f758ae63dce32685a69ee315dc2d24f6f80560ea27b6c18503613dae31086529ed3124406f4f198cfe3c627b3c25b0be1178e39a85e29ecb0dac1db4f639d1205c27a0c57307553cf61ba83aa9e5317341164f25817205b2790c1370ca50dee78e865286f30dec1bc861e9e3b00f4113841b01053bae0a0867e9dbf1b543644edb844e194a3bec5710ca51de617580e68eef19342d242eb8c860b92171c2e30c2e0baa3b9c05b1e811da60578f3c8ecf10c476f44b3896612d20f5c05f03d51d960568f2887cf01841f3476384863c923b0c04d1dd5) (ReplayFast.packedGroup 6 0x2edc02290af00162ffc13f858086e32ff484787bf105e13bc5fd417f80a22fa404e8091048608dc5f88f0717d905f60bf817d0c110af6416887e80171a0c37c83bb00160dcc1b8866f057a1dba857c57b048a1a0c37c83bb00160dcc1b8866f057a0ae43b7c6470c121dba847c53b0a7a220e5fd83cd17f120b632b88828a6314b42984739916e322a34ac6cf0d66078a298c82d211e136429887390d2a0422856c6190c2612da855c6271d0142a68528652a14f169c2d2854d0ae9429604e80910b4e174413b50a18d960a92416d08f0122014c416845b1a65427e28a8ff6905b423c00f8011003a0f2c1e88bc3116e34bc69c909f08fe42841d490a3105a340a851c05103a2343a850c0511a1e15cc84e509f879622dc69780511a1e3d0484ec1d11a052f0e00f80110c4a188c1d58bc2a1370f2c71c4f41803e00447a048558c46194c2e78854a13315bc3294ffb88c214547fd50978ba601f4213508f88921efc847509586c205c2273c47d09cd424e1b783e2a12306742b3508f8cc223023c0c05b00c21e045ec840b18d1392e6c78c668fdb392c3f64df187aa35f26c7c3cf07aa38d2416cd5d0ca51efe3df8d8f0c42026c0488053009e19344168df102da143432988a7210a35b484683c718ce03c4608508d809e31940788c0e9adb0f540778d6ca10b014c842908b879e0f54695508580a63f3e5fa83c717e5305e33288c6905b1efc3268d8f013613842958df1105a013c1e78c6f182e03c45fe4e739ade03bc6904e4b88921fda6c8c8371aa136267e78070914f007c008856f075520de0778d08905b014c0278e45191e03d46c447e58ba2194a3dfce751d6e1efc739882d1b1e014402787e51b2220dc4538d5b06c2225e0778896906f39d43df882d00a2004400e8d91062206cc41b8da506ca076c6ec483783a207541b28db28fe3035423d47bf9ce620b404d8091193a392c0b883111d6e0144621804f182a004400e8837036630c40e68c5f06be31e415d87bf03361fc2739c82d1b1e422c0298c9d079e39ca48ac63d061a2452416c82d0c963642453c59b106e421422487f7036e229a6a1c48f1a8537560298051187a36866d081db1ba920de2cd88369f8f07340e88c5e905b20bc7e3882c90eb075407e8cfc906330240798bec905f20c443a84d9105d20c626284c910613f1e029804f08c212da416c82d09a6133c418482d90c213644164d8f9b1e3f1c845c09b0a56013c029863b1e2b11a425b4e75813602440b84d8f9f8e39d46c78f14a10b1fb40db888a9e2b014c0278c9d182e123c6474e75809e3f1c02984b91e2939be31e864e9b1f013c02984b90122116c73a8d8f1cde0f44247882e9c97026c8454d918136013c8428d911c9603dc8458d749c97364404d908b1c953646842809b009e03d40808d91211741cc29550858136013c839852b193a31bc07c8c16a06306e434680de9f8f22dc3268fc7009e403463580f11825403607d80ef1ae13f1e0278d2317f203d467a4f159106196c43a4df1908a196c4184ded8d960a7a6edc40f0ca5374632985170a320e9a6cbc0d51dea1b4439588809af70a3c1764d5d8ba606c26a9c1d503a236aa41bc7e5036e20da69fc8b10551339e0d382ae922b0144027828705d122ee2bd8c58916f024422d47cb8f96081a459c36b07920ed2457c6f30e0d22ae2aa85c6910b1644833487b9d7a070a41dc147048e3c5240ac049028a1a1a409c0b1026a01fa1c2c3850c3d204611e81b88b7316e41c283f0901b039c17647cb851e0cb23cac79501a2035448a479591ce034c4ee47878f961e1c06a87948f97034c06887ca90173404682848f19cd200602780e7004202823fec051038a008c05047fb8c86187a2b2c38f08f61ca439687430da6159430282a08feb0e3c3eac5490abd1dae2ff86012109180e0a690308be7066c15086cf0da21d0c39585610c0611da2cfc28d05590be62a4873d0ea216b215ac5d300fa08b20f0cccb0be6078415a865910010ad666585f303c20ad432c88b2856b17cc142810319960be40f086210132008c0e1806900c6009401080670c6a06dc2d08f830ba21f8c15a822f053215cc2b68e990c3e11742cf85d90a961daa2cfc7d510760bc461c8ddf0796378215acccb013217b408185f305f2078401181c31f4e025c01280670c760f141ad86490b3e1fd415a85d91ba1167e6a98df11bda37bc2ec848f10f50ad6032833b06360ad44428d3f091e365a0f0c7fb115606dc2d0806300ce17443f1822d045e1f6c12f819505e2078477742f98132008c0e18ccb020601a4033859f1f061f8c2f687fd0ff622ac46288b705f206dc404cdcf1bc616ac6f547fd8132008c0e1865f115e1ff445d87dd036e17641788dea900f15242b0900d0e8d1f8e03180670ba2069c11745f39022197c40985f30cca202a3c6cd651ba60aec70a472f8b56376a2f9c7e3020601a403281671c161e3440485f309ca201c22f84950a3614fc28045f38206382c4048fc70fc63e9c04c80970c9e18e4397880d0be60d6c40a880f0bbe03746bd8d77056635726b6c0fb1ad91cbe04c806900ce184c31c872ea113034c4405087871e0bdc83dc05918c941360cc85669997040c04c8097011e0d6c13b8366998f413466583f5198d41361fb83f91b013f1e04c8ead8046070a705c4e320e5))) (q (ReplayFast.packedGroup 6 0x5fc0778c39110631ac1bd8c2702ee00ec00f801109ae003c1d383a908fe15bc13444d782fe03bc5dd837b04e6059c32988a7055e1f343cd80d10f9d003e0bf80ef07e61e0405f80db01360244022816d024e1464134841b08122f6463480a900e20dbc00744419bb6115a1bdc011003e15cc1d48f4108fe00746ae826982fe03bc5dd8652807705fc0778bbb012200cc01d803917b23194613826906f510fe139865284d3007c00884190881036e06d817f009e014c13480ef1add09a6134817f01b603bc029804f01fa361a134c26901b6135c7ba843e84d3036c0bf826901de014c0278df11b0909a626b8053013a024400e88831c4e22dc2a0853d091240f42da867108b2173c2e985cb0402112c3d682690f621eac1c784c11cbd09a6029826909822edc671444b82ce1e1c188844a8b6b22dc2a080530ca618947cb8bca8a6303bc6c344d7813a3a32220c47f074d10fe69d80531baa0dce0e88dae81b7014c0bf8c6701b6014c1b98c8d009e304405f85310e7239d4029804f18220d8463a814300a230f41b28c59046e0aec26b80af087e19bc3b1805b183604d45ee443f887e1104447453180a6013c60880bf06e6323426b809d02ce150c29d8c8b191e14c43c185b500a6013c6088145085a014461e809d013608dc057866f05620aec1ac8c748a63014c1b98c8d0a86013c608853b191e0514645842d017e135c0b3851300a230f404e809109be14c460d805d0efe3a3462c80af0ec619bc63a82b120711dfe0298051187a027411b85b59d1a3162298c0531916049c0288c3d177a0274022813517ba194c02d80330152229c63e8f7f1d1a19d462c82370cfd135e0288053187a013c608809b0122006c7a7816b02da323c1b283610a86051462c8c75191608dc05782bb085a1d8c3378c1b0efe1e0c298812486e7014c02782bd81e6304213cc86109ae21b206dc17f00a6013c60880db01e63232139c01f0022143c40c40db80a60dcc64582bd02fe013c60880bf18ce2ef406e80db0a7e14ec647864d0ca62194216805100a630f404e809104e616d411b824318b2388413c45b597c201440298c3d013a011400e808d0d061a7437386a9111631340ff8201063216d464881131076306c1938c7497c30274029801d00be01846268c890b6e0802139c09d0122014c057827318b1222e0bd823d1ee206e21b9c2bd00a6013c608853d0a86323c2468c8c857b014c15e8c6686e3186424342bd8916014c4178f4b191905fe1b9809108b60af40bf837090fb0f1c620485597c20f1c5ed482d98ae0f1c62e4373857a05fc1b9854306e119c6048841708b114960278c0f078e304a1b8d08517f10af61b982bd0a8622dc15ec37107aa0af40298d3288a318fc25d444b812220b2207c21100e50dc615e817f00a634aa15ec3cf079605fc69782bd0a860dca15ec3cf079605fc45b8d2e82ff0dcc207864d02fe0dc46798091009e112c22883cf08b233d424882bc88a3112c0bf8cf306e2013c5f284911096024422c887d088a2fe2225c011003e05fc1b9840f0c9a0e9c23e83710a36014c02784bb0c860c541b8851b00a6013c1b9801f002205fc1d3847d0976185c1d48573055905fe1b9817f089611442a18bf888a30dcc207817f0896340c288864d2152150c2288d1a889705fc20783730896340c45b864d08a2346c852865308fe3a5a228c05103aa343a225c8b717f105fe1b88cf3086e103c1b9804f079e2f942488d01073a05fc2968e9682ff222c2b98be702fe013c5f2814507e60114225845101522f3c20c885488a319c4228444b88961492445c05b00c22f3c2058bf68a4b01445f4817702fe013c5f28145008a1a0c34486a90e6e14945ff81b9039a0aec5f6888b17e12ffe04e85770bba17c45ff4d01881e3dcc1b94cf3881e0dcc0298bf50c9a014468685a70ae60744680488b86be222a649c053009e186430984ba97871cb436982a4881f103c1b988838a8622da207cd23081e0f3c5f7440f80a634821b9c373003e004420785110a1e0e9c5e1805311062fd41eb8d2a91070f441e48bf2881f220c1b983710a3640f40488457081e20bc5e1c05317f634d41e58d30976f0834709437380a6220c1b98bf5176e2fec1e48c9317e50dce441837307960f445e18c931a610dce029804f06e633ca5e6c3651f55220e0298883179a34d41ec8d32979b0f441e78d389107014c4418bf497972f341eb8bca9af706741528d3d8fd6159a5fec09117f9205e749827684d3205c13488689a77097c0ea8dd4903314441d347ad90fa206413487ac9a07007c00886250c460eaa649c0910ca62ff6208845891170274048827a90ff17242d348658ba2169a423cc9307f22f82413c827108e0e34432482d88b21e162e785a68edf188c299c5cf1d0114c63218d7a86e30dc4029805917e90dce07b8d3486e30dc41b988b707962f0c1e883cf1a5e34e400f8011003a428c6818f410ae606c423f8e9307510dce1b883d1079e0dcc69e85431a750dce29e853b1a710dc65fe8371211e1efa1b8c37117fa14c41b9908f09ba224a1b9c48b176e2fec24b849f06e61f34299853917f24214453865286e72fbc44988b717f210ac3b7882d1ee21e141b9888a905b026c04880af1e662fb23b7c04f17ca026c0488143212a2fc21b9cbef02fe01445f4804f17ca) (q (ReplayFast.packedGroup 6 0x18402f86bf11860ffc38687510b66152c2cd88a8880312747e943ff8d7e230c02e806100b610041ff870f0e262244464865d103e3adc0b387f90f3e04be14082f3025e03447544713888620fa387c70f10d60e2c41f470f89ca20fc22188908d7f195c46445f780c2016c2e8889f1fb21d642fac71308020e3441f42158f0617d410a8659117917d62e485cd0f0617d438a86c50cb21c3a2fac7830eb6085435e8fdb0bea059c3c186bd0eb6172402d8061080208547ed85f50bee17341f98169010a1afc3ca839101a21e5a2fbc06100b61af42008389042a3f6c2fa86510bee12223adc6590cce2092387c05b00be1eec452819d042d1afe030805b00be32a42db8cb48bef085435e806100b613942fb85c90d7e17343d48445071a0ffc387873b0eb51ea632f88408eb7159c0ce87b88d7f197c45145f78cbe22e22fac6bd0ca2018402d805f111a17342e487af110e067410b86c30e2610041c483912006218a10ac6bd042a018402f85f51fb23fcc2fb45fb8302070a2fbc7bb0ba222922fac6bd042a1d5439d86590f76174445285b18a921eaa10ac06100b6017c2fa85b10eb61d6436287130bf608522fac05b00be17d42fb82148beb018402d86c30e2617d41ff46bd80c2017c35e85c90ba2173c42988570f521afc7f9885a8d7f016c02f875b0d8a1eb235ec6bf00b6017c42885d30b961ecc44f889d0d7a1eb613382148d7b018402f86bd0ea23fcc45246bf80b6017c35f87ad10ae172c45a87b71fb206747f1875a8f5b174c42b46bf8d7e1ec42e687ac8d7f1afc02d805f033a085c35e87511fb220a42e588388f631ea42e587b08f73197c3dc47cf851e0b923dac0d511011afe35f87b50b9a172c3d447b58d7e1ed23c3c6510f0d1ed63d887ad8ba61eb442947b18f6a1eb67ec85490eaa1cec3d5c19b0ac11afe02d805f033a085c35f86bd0e761d442b38fd9071e197c33287ab0b9622e4433901311191eae424884d202621623cdc4e50c9d1e1e24086150c9d1e0e3c187d88bf717ec1ff47858cca1f623c1c6590fc11dfe12581c88e73009c00a81b28de3005401486718756427c1d4460b858e071a2dac181038d168e30e82e88a4b0d8481c44d785120cb222bc17b1021112e287848281ff03fc5f2443f87262c642ec8b1c872717742ed8b1486f7086c2b9818303610dce23184fe85731564016427986da0fd41f142738b123a62134c1891d4905fe6d081d506e5036e06d88d10336236206dc1970332239a04ec6130c1a186475e809b84960712022c03f00fd00465fd80f519ed003e1e983fb006e02a4215836b001e22cc37b86f90de21c6c1c984cf0899003e1e983fb006e02a426184c507263fa4226400b809e036c005800f00220f441e78d8d116e003c00580db00220f4402783cf1b1a0f2c6c18bfd178e3a22008c04f177230541e683c91826303c5fe843f04f1003e027800b001e036c028809d002230144418e75008a0d946048f75003f073460140118122007c00883cb02fe026c22b87390089026e134809b012214640b642698122116c1e5817f079e013c02880451ab23dd432690a91a9a07346b3409d8a8602720bfc04f1a062f1204ec00b001e036c022864d0b6a036c005804504e6340c3294045809e14941e583cf1b01002e0bf80ef09ae09a400786710a86003c13484d70ce21e0c029804f0a76002c307860b0975002e06d84d704d2003c338853b001632141e38c98801705fc007826909ae1dfc338853f0f061f3432686530016185c31f8643008a1e1c15685710b4501160b38f7a8017036c26b837b001e09a433887830f9a193404e8e8d105a08dc3c2885500b6029c005887f0f35002e06d84d706f605140bf80bf086e003c13486710f06122c33782b90a76324c32684bd00a60144022844b0b3215ec00588ac8f3702742f747858122004404185d1044e209c0e68c2a8eff19c429f864d0efd1e0e32684ed0a1e400a3c0c13501011dfe3c286528ce31934277809b012219342788461090e145c0b644d782fe03bc00782691eea220c26b809d00a231046178e8d0a67073462e44d781b60f3c134800f09ae14cc681809b0122007c0088e7502da19c439cc3a7075211fc84c467186ca340c0288011003a1464329841b0ba62f4c5eb8f55039a2f42299c269001e09cc29945b58ade169a26bc269001e135c23f85339a06194c2b78f7289af01ac681801f00220e9c26b905b1d2d135e453801f00220e9c21e8e951d2d112e64d83c7190d0dee028887d187509a60bf80ef04d109e6417801f002209e480583a684d305fc079826884f3014c02784b9213e146c3df8279099a13444494269977e003c06d817f013602441348c83078e325c1bd817102d6150429e8489207a3274248885d07160e3c425853310f10dee45b85411d1212242254269977e0144621800f0136024400f801104d2325c1bd816d02e20d8463c82bb1ba201440278651114e120c3f684418c2a1874176437b977e09cc329900b114d09a65df8bfd1d122ff40488440801f05fc007826901de03cc6364269801e036c0278c0b07a235ca007c17f01b6013c0078c0b079e220c806400f82fe036c0778269001e122c2488c6f0a761efc277426982fe036c84683c7110631aa007c17f01de2eec0078e7504e6194c453856f007713942d3400f80a2) (ReplayFast.packedGroup 6 0x47c60d81651e4520ee0fc811f02be354a41ac38d2099206628985d51ed51fe628b84828f7f067458a904a8d3f030434f45578c7e187c15cc55705711d56627802c87ff047c196401d803a0ffa3a6c397090d01d601581b0803b047c234874d0a1a0cb460d85030a520d3400e802b07e201d441a43ff823e0ffc3a645b3860626fa1ffc5291aa507e60fc88b503f222ca1c2cee908990d1e1a3881883f307e41c2881903f20e141a3c65b0cca2ea20fcc1f90a2e3acc7aa81f8868b196453341f99e0e1fe40fc85490a3220446c3863b0c42047c3a6846920ee058c74b88b9115a146c2948f4904fe03543df83e101420d1419781e7049216cc1b3875505de20ea0fcc811023e0ffc0b186190c3a34841968ea10662306c1a3826903f13dc60ce8eb09eab118c1ff4f4b82c602827a0c391071e2bb2799c28105e62eba574c391071e2ba2783c621070a14342ea86529de701640f24ddb85020bcc6ed4ed3850203547694ef18a323aca769c4cf0be53ac60cd89469d5f03bc6b445af8a9216ba754c19d042e3a967ac82a49d2f41ac60d43ff823e0ffc7f64e7d85ee268a73ac6cb0d25389e2a586350bb238860db857e9c2713344654a5194a203745a34e119f660f12445c88b0acd37c614080d507162ef26edc0d5053d0e163b783849ae713642628af095fb134c2618afc870b0e1408f850d1bb611a46b985029bb7047c1ffc3ff0a55375626c8af89ba303240744dc38892016464b4da188d6187a6c3c28906220aaa6b9c3f10032020a5e5c281032e2f2a6b3c44708862bda6aec26905960caa6a9c331202a0cb25d7c0d5175d0e1608f850d070a14026a6c7110e51020e09c80b101050e9e00b802b074d352e311854d20550e661cc8574961b133c2698b0c87ff025c1ff4d3b80c601a404790789a570a5c19541f9803a064c0fc80a09a4301940118c1a9a3735cc63680ef1a49340e07382e29a03152c2ec85ae99e70cb41978067052d338e0328067065d327626584dd15f90a5e14a8297005932660328fb8992704e40588170991f0c4c3274bc383ce2f0a406c343051e2032301c19705390ffe04f815b1d55045e31e828f06560cb41348117023620321c2c50d070a180c1ff4c899912323c1ea83c71859323e6a684911b8d32266e184911a950bd606882f4989f19042ac861e989b01640844bff8c3218545ff4c1b86620cb4129820097ff06fc2cc4bfd90060a923a0c7550e8215fa5f0c50908c62f76020848691970e3c3fa88cb0e8919863308b9697970bc414e4bc780820eaa5e2c39120091c361c8870d0e5211d25e1c10b065d2efe058807e977b420c23d4add95ba1d125ddc63d061e0b922afc3910abd2ee63678743203d2ede140829c8c07142c08f838509fe18741968253040201d400e860290df21bc3e8407580ea04e25d8c54910052ebe84187b4974b1cb434c8108974703743eac72d0d320412386c7430fa90e16286870c87070e0c1c247ed85e21fb22d6c54b0bbe16b21ffc3ff1ff92e565d5865b17292e7e147834306592dbe01e808096c30afc76f87d0962b1fac1514add8e5611ea568c37d07e127de31c8598933318fc2cc49199cf2120a473c515073e121a46cc8d90cca197c5ac48d996ae19845b548cd9182196432b8b6a91832db432f8b6e917322e445ec6590cb62d5a45ccb6d0cca2d6a45bc8b3116b22d432c8657174122d64598ba30cbe2e92459c65b0cca19845da47f98ff2196c3328bb0915b22a44f9865913ed22a632d86651411228e1248206913f00640d948938a223daa448c63f0961222e3958744910f186430984b091071dc43658725053e21fe303847690fb02e422d486d90da2d9a43cc34f05cd21b62ee8b6090d7176c2ef8b1690cb037475748638bb6177c5b148618bb6177c4ff485d805a0a5c42cc46d0c3d0eb62a483ad0fe9215e0578f1886430c847588eee875b0eb42d9485590aa2b2c32c8ac890ab19743338b6c90a317645b2484d93ce19644f1457d876615f2408c84d0cce19a4408484d909a196c32c8ad0909b2b8c3328ad290970e3c7514849877e1662420c8410cba3bca1c9c3931635210648c8adc907f0ecc69a42f585ea1f421d0c3a1035306a42ba483b8d9a0a7a41ccef10cb2195c5d7482f905e196432f88cc905f231c32b88c0905b20b432c8667138120b6504865d137920a60a480a0904f195c32f8a08904b1f6432c865f141520665cb8659172520465d1865d15a11fe65cf865917391fb65e1847a8fc3062412882068fb3282432b8a068f77060c0d947b980823f223dbc13f1da51ece2e78998868308fc1a04769885e1da23b3c0ad0ecd103e05b8fbc806b00d420747b183ae354a3d6c43920c51eae0548f7e8f53093482e449588be12523cfc14f20c907ae11f81ea87cf10c41f3476184821d82219c04d0865182e0c5860a86f701041bd4279885209e23cbc519212d1e0e1278e8c8eb3052c073474d8a1a3faa052c0a50e991c56144832a8e2717247f8409d8b0a027235ec2511cf917de2db840d043e0ffa2face111c1a0f2c62743ff8bee1c4c041421587fe08542e4889f0f061af402d806100be17343db819d042e17d4361471380320fc2387c8910cb62322386c11f09fe187419846bf80ba017c19045f7812a080401583f087ff085445a8783042a1af42fb83f30baa)))) (q (q (ReplayFast.packedGroup 6 0x18dc06e9074a23f018c033822d00c6004c03380230ba206cc1145079812e023c0b8851319313d6683c8f5904252f5e77c8eee97ab2f5488f8bd104162f5a88fc20d041e3092803c5070a0530d661a85ab1889308e0338065200d2f565ea8c230422311a88ec69505410dc601580290531029e28a839d06e2029a7eac02908de3f5488dc15509f93e0e03380691f0506a62e883a30351446605980809413188c31085a693e3195c504494193e206644a04f7980823de41d551178336065c4c651158c0a0a726c4c0b508b12d3e0fb90208deb19645a746ef8dea1bba209c4131fa1247605490c107ee3622477c91d01aa23ba889c64105d944462e685550b8107f60fb81fd0361388631a8e208e931d243644fb78c4a3eda887c19b05e20a04403510d8b32441c16a861ea217095c76481c303160aa2884c49d1eb9441e12b887a9b8f30bc1e88dc69edf005c7b7510587aa38aa836c6231e42106c2e8906c9823011c024804d1821440e31285090ca54406328822c915f0db41f288af072925764ae819b126d0c7619d8285063943fe28b8486a073019c12a8f1e9517185481c4a2995b62a2c19d8a28a1fb095410350fb8a2a122287cc0b90a8926b60cb819913f5254e87c89ad032e254a87cc19b033224d2756cead014143de01283a8a1eb195c32f8930a1e706440ff4ebb82a60c9c7df44c7898e18ac17f86471d76180a0c4c1891e7143c60c88ea6a1df161430f50ed835e2f9a874c01521d105560aa8124a1d7056407550e980520ea214bc2970655439e0c48251038543960e4809f01d542c606290b0a1c70df41e250e1a1a206ba7e4c5c91f91437e21d85e6a1bb09640e450db82ae03aa6f6c0d51bd9436606b87d0a1af034c23d50d58c3a185c25a4e338c4e38ca869c5cb1ed51486290808ca1a30c2c75c50cf86163eb266bc04119ad3aae1968611065e019c74085cb0ba63aaa866ce7b02d9432e0a48124a193174c13a4f3b815e3cea863c6b90e111aae0a686aa895b12b42548190a18b164474350c380ce094405050c188620dbc1da4f69828a3da27e4c54f0b810dce28483729deb1c9437f44bf9dea3ea425f4c178aaa3f22447c88f182e196c4474ff58b760fc27f0c61b0c260ba244cc2830c11223e447865911313f262e68fe08b2b16545ac4341827e0d02750c50d1d410e862e983a0814f173c7fa4035814e00d243ac50d1f910a5614a832a830f086c0c3442183a221d220fc4210ca2107a85fc27104de028285ec73f0acd42ee14682aaa173093c82a4d1b8022346a851c231045e09bc103508d8b821af42cc5063a16a09da816ce99096d038607082e89067185430b80ce85f7208417d87dc89b7136c26e88329cd30e8c8314e3f9bba0744631438788d60e1a6d0c6431b4116ce18485b29c7b06ac8464e33850e40b2109c1e9042538161cd8465090d216631f88589b53019403383309b4f39a47294cd59c06369c1088cd499b738cc71e86551c7d335e03490a299a333447028cdb041e36ca668ccd10416084466b4cd199a208346d4494986720cdc4a450b79baa1fea734ce690caa39aa7e4c11d1f911fee23487faa16b092412785c0a16709240ff50b182a2039a3d5c0370f5542be0c18204a1530a2415550a5973e0d8426b83148023004407d80f118293f5e0138fd6a1470ddc016509984a6081a84bc5ab03d90b9617482e502ae039a14bc61d0c360a5a84acc6d1c3a07546f3469f847e1a7a847c25703891a7e18d869e822b04540a580ce97672ecc4d047798ef20b8a716cc5d1c520f2c7164d798a1a11c408e83f10a05046608c84fe9a4f35e4693508da0ca0aaa841c6411baa187a506c33714192a0e1ba90648f632a0c61387b11b3d327626d8c9ca0f3065c777507785d241ae064861e97672ecc0f48ab6893f125c24f8184a0cb0a2c146802ca0c70e6c8254dd58522375282ec2c90c3d416e253903d8936187a541d03d15053756149802c96b309640e245ff89aa136c57944758bfe11d2586cb0d1baa2d62825c59f055a0a2c016503d83b6073461c49198a2e2462211c07d084540e630e82e494270cdc19c8a129af335e40778c789ae7133c6b94a839ba61ec462945b385fa16ca510ca8306762882815c63d200940562898f6aa01b1734329500585260b927f8c14f0a553fb628684fc9fd729ec19a8ab49f2f3e5c4084fe9818e12da7f1c64d1c713ef62218fbc9f9311c427f4fbd87163ee62668e649f2f188c7bfc5cd158f144c3294abb9576134c7bf4abb969e132457d4ab99572134c55d4ab9958e132455c4abb89862aea7bfc4c316052d365a684d309862c024b5cf7f0cba19644b54f7f933e199c4b64f7b90aa134c2618f7595fe3dce32c8b02969b2d342648af89eab34f414e4d7d9b02303c1e78d7c9e9312dc7d184b09e4718a43168a7a9e0f19142d34ea1823e140a74bc09501260d6214bc387052d22d61ba83c48afb1dc4323401d803a15f445a4a0580b230c2501ca031409159606a85648afb07e40b3857c9a4319644e7457d8afa07e2647cb210cba2af22bec28f0512185c30e8fed0a76323a08bc5d90af9007600e8116964726740ce8a06962b2c8c32c8b1e803b07e40b3801c937f059c5704117822e22d657088b382ce07e241dc7050e310d3e79989ce822f07e40b3883b022e0d341a78d2103f2) (q (ReplayFast.packedGroup 6 0x328c046858119560934657824919520c6c16d80bd02271a6c0894581961a329c5e78027018e03245e081df195a0b3c0e3858f21dd0b6e04680c51946006c010813f195e1ea412b8bcf208632aa046c0210036030c050808d195e0b6c6538b0d19562f3c0eb8cad059a0d7c74b408d811a03240638bc10b0217c404641fd8036008406181fc811b006c01080c3011a07f605180a0811b32f40628ca3027e0b6c653804b00ba08dc04685970d061be40fe848b05a632cc3d68aaf80b22f3a169c0291d3107f60628ca300ba08dc09f82db194e012c2cb86870e6a1ab401481fd19760b4c2bd83c519650b4e32a833305b6329c06380c5046e009c06190df0b520b846548457056203aa0fec2db194e165c01483c5196607f465681d7179d07f687582db194e15ec02580c51946017411b813f0d0e1ab419980c9018e00540138bc105620b4c22b81b90c3e32a40bb8b0d0f963294655854f03fa414a2cbc0c7018a10ec21c8435197632cc65a8e9f21c50236061808d0c7e1904075408d997a0314651813f06660b6c653804b00ba03240638237017a009c5e0861f0aaa0b84654831b155e165c0464aaf818e0314014843b087232ec6598e9f077d165e34e811285c30cb410342db8192031c5e082db05c20b3c30f8cad155e2f3a2c9c5930b2e187a79cc02703890b6e01381c2846f08dc1198027038608dc79c8cbd048e32bc16d82cb194232b4898c0f5179d3ce611b8233004e3ce211bc01b0042329c1218237195e1ea4655512f80563a625ffc29117fe313a884ccaf028e32ec05b8caf0286328409f8ca3018a030c1b280e70a4e05c284bc36519593e3612780a0815702ac6538f891e032c3465540ab86d610e41e48577076e1be402684bd1e0232ac05581db194a412476c82cf195e439c2928c0719513e265e780bb01862f0465381d703a232b4652905706ca3d8e1118f629dbb0f1c76e4bcd8482425a09dc6ad08ad030e0618ca702962f3c65080f503aa32b409d8cab0f0632f23b1c0ad179d1b9e1e38f8c8bdb0644103459581562f3a0acc5910389030e061814b1941030e04f85ed05622f3c09d8059197a05640a4814f0302419c0618cbb0b2a15dc6598f69092210dc34886fd077117b604f81c303022f3c09d8cbd02b332940ed85ed195504ee09d814b209104ee0ac8047013e052c0a4814f029a32846518cbb195e03d43738cad194e3e245e682470caa017409d86890ec61bac24584910bca32cc2bb83c282b310ec8848cbb02b24122884c439087610d46598cbb221232d2373c0f5195a03648248049013e1b9c5e6c0ab015a32ac5e68cb68dcf05346578247029e32ec32a843b0292328c02e813b013e023434486e70dd63e242f28577039241c4158834119513e26049809f1d1a32ac2fc8f11196d17b6049809f0b163e7c2f690711f1144b60038ca9077615dc838506b843609da834c2b10385416605b8f42a06310a41b683e495af15dc7c88cb704a232a41258cab04b232f40248233012a41a460387350df240bc2f385ab196a164465983bb06d62b5c22c502f813e195465d853d0a553e461288ca900be092c6558259197a012411980af085e17e434486810dd61a6c2f085e50b56195465a8cbb09f2328c06180098636044a002c14300920aec00186830cde1aa400481b88007000c002903090af17e442b4f37818e41aa78cc0e51941331665080f5195932fe1e783d1196e14e465c4c0780be08fc3414beb885610a42178cb3196a32f42c490e2955f077c04e8caa86f30de4817475f82b2039a0c4c233046a08dc11d8ca9194e062465e475d816e3e42076c0ed19411c0e5868ca7030202bc38187170ebe1be439a8439009a0f3c229875d0aee41c48338ca904ae41a465781431942077c0e382cf19591d761e784390eba3c6c1dc8aaf196a14741b48cba961b07545e74ad7880632c21b4c42b161a1d7c38186f90e2e0edc79d836906d60fcc56b8cb0961b04ec11d85f9085617842d48b0d076e1be438d8f3b07e60fc427c8029194604fc09e8caf19420b6c0724b0d97820da41b583f11962142c82c4ad789f2328c3dc813f027a32946578ca115ae07346534ad785b6149465681df179d2abe1b58cb1000e0da411d85f9015e10ac02686890d0e3c6437586b907e62abc2f085770af6329c3dc8ca502f241c46544ab183b63292557c3f306de32d41b485a907e1149609d8ef7018a03ac651813f195e0d8474b852495133cdc25d45818b0e1602543c5d1214d29be5378c83079e3992537c3c70796325a2ffcb0d09ba17fa514ca2915620cd45394a2794de2b5c19a8aae942f285c513833b1511285e19c8337142d28665148339066e28624b0c4a30932187a4acc9611296256419d896c92c325244ab833512c12896512833b150d24f66038bea91ab2354107820b1989235665f820d1a8d234649e88d501aa234249ec0d101a624f208cc50d023140fe81f8d2e9a6f44b469b83f9196d44b61fd83f51969275606a89d4a2573ba422749178662054c19548e9922e035447448f181aa034c4785129866e0ce450a4acb81960492506c33914192a8652b8aa1066a2b2a552caa514c60cd45675127802e00ac1d547c58a2e3262183c50f20f90c0618083070f89449600980230365448e107820d19f944862e98e80915701a403388aaa0eb) (ReplayFast.packedGroup 6 0x3b66598cb708562f3c1e787630396011c00180c300d23cac653842505ba32a40eb827b1e7e32b41268cbd195e442460386f90d520ee43b0848b05620aec0764425818601a479581fc867f10ac5e78763008e075c656835f195e442415d8c070d52115a18cc24920d50b6e5e08652846f0d8c65741cb8396329c2bb82371e7e32f42bd8cb320220b6c65b8f9b1d0e09d4004842485b708dc16d82dd849209ea16dc2371e7e32f40e58ca70af632cc2bb9011196a2f3c654826d1d0e32c2136c5ab087a10d401883d51a6e22bc2ae85a0846f072c0fecca7179e075c84b41cb8aee092c837907104ee08bc2e885a083733af40e2417d8df23e2c1da417788560f1c7b24159a25e056209ec0b70277030c3fe4123816e32aa08dc08d022716d41679048821b153c2ba40df81ce039424d84a720b9006e00d8cab018602e45e781d500aa329a066c0b91e2102261ba827280ab09642c587fc80372f0405d824f08b2002405d881680131164288845a800f1734118400581763e32001c593196600246518003086e10c465d84f91969000e0028cbd000e329c0018cbb0036008485c8f00800b022406f8cab019a01546508007194e07f411b8593196615ec002875d195d037e003808d961a329a044c0cd000e329c2c98cb300aa328411b8089021a32f42bd8005011a32ba044c0cd000e329c0018cbb0b2632cc02a8ca1017a02243b18595196e32ac335824f0492037c65e8ca90d1e15ec09d410d819a001c6538055194208dc05e825b04aa32bc654814305763cd2066c59319660154650848f1972122c001879f197502361268f00800f000c65d80551942012411b800704a2095c1258259195232bc6558cbd00be050c2ca86890e1600246518593196613e41f38cb4800f002465180cd0052005400d8021004e2f040e181c50b0a420a001c0270006329c046825720d2000c653808d04ae015465081450b2632cc2488009194603340658237017a009c5e08f690d221bf40fe866f00be01840038ca9196a0eec19385770fc2072c2de82dd0c3d02366578593196602f402a8ca1011a3da434886fd0d16000c65381450922012411b810d0cde301c896410d8b2a32ac12581fc811b000c65382db195616541588055194205142c98cb30922146c0048ca3019a009c0e381c308a22b5a001c0551942000c15d8113195d000e5868cab0b2632cc0468cbd0af6043402a8ca1028a124411b80bd03fa000c3374113961a32ac2c98cb3011a32f42bd810d00aa328406182b1056e3e24656410d8b2632cc02a8ca1017a09241268ca9195e0aec2c08f68811b2c346558055194205142c98cb3092200246518237017a030c12781fd011a19bc15882bb195e0d8c05b8351023605aa046c0091946009c02f80611952023465a409b8b7643f2046c5bb0246081a006c42b207500260048ca71e02003465e801b0042030c1278f26801b00246538f01001a164c6598009194e0154650813d017a09241268ca9195e0c6c15d876102261a9a006c1fd0012329c780805519420024653800d056e32b415d8caf011a030c7c4400d8b2632cc21c8055194204f411b805d00921a2437e86870d5a0024653857b0372003455783b6811b164c65984390012329c2bd8055021620cc650813d00ba012411b80bd05620a4c17480cf05de11740fe86870d1219bc35686fd09262c340dc800d02ee05f41db86af1de500260138009011a165404d8caa811b0024086802704da094412b8ca9195e02347a6426d80123ce2086c5931966006c01080c3087210ac65e8cb704b23c7a004c0270012095c0e182cb195a01548988ca0801301540858833004e00243b18595196e32ac77d824b1f560a4c77f4009995e16142c580090b2632cc65e843900aa042c4198ca1027a017411b80bd0052005400d8021004e2f04337848b091e32e40868cab1df60a4c84182e71cf21934276410d80aa32842bb8caf0b1632f400480490b2632cc21c813d046e017434386e9017a19bc245868d091e32e42488cbb0e6a009c7a68ca9021a0c640ff87e1041216a42f38593196610e402a8ca1027a0174024823701860cdc13685f90a5614e465b410d8b2632cc02a8ca100ba04f405e82370cde123c65c84911976012434386e90d021a6c19f8e9f02193d362c98cb300aa328402e813d017a08dc337848f1972124465d80490d0e1ba4340869b1f2a3d8474fc12706ba3d32346c13d04a23e446548cb7205e0d02004c593196632f421c8055194204f402e8049046e02f415882db19561654873868119521a6c004459380aa32842c9868d194e0adc65682bb195e2f3c15880c31d3e2c346558f8986be0d6274fc24d0f5b0754655468d8b220b4a335c0551942006c01080c30cd602ec6578f2b0576329a2c9cbcf0b2632dc346903b1e211a3602a90488b2700a41df859319761a345e745938ec600a474c8577077e11b42458055194208dc05e8bc1028a10b4337805d0006328c65380cb0b251a3602a8597893a41222c0c68d08ad0b6e125802720d1023615881c680ab023402a8cbd04b2329c1278f0080ab0b6c04680c51946017406480c7046e2f042c08cab04961eb402a85971d3a32ca2cbcca7009610e434087631f1232da02ac7ad011a1604655824b194e012c0628ca305b6017411b85970d0201545e747ad818a))) (q (q (ReplayFast.packedGroup 6 0x1a3e286811f0105081e2aa8559040d1a362e285bf04aa17c2345c4dd0996135457846879ae62bf457984c9168919ee28a84808cdf017c35b406b80d62354661466b816e05c22fdc3711f6517960db80dd0585041606e81048b7b072412b832a83730b9c1748257037116b62b785a08b3b172c740410d8b9204322cbc42b089d16560ce873f0d9644542b045939e822bdc1c68b288b03191445b455181a20354482452585063d5227ac0b72199139e2c590dc80a7014c541449399020fdc63f4451998e35fa035c06b11aa35141088d5e887301ac1068cd488670c0c17b8a1c884f3ecc1df4425812a3e72211c8e901a603444ef440781620212201c50b084d0f9e19a833b157d0eee01e8138876f07a468043818b9a3daa1bcc2871c661d521b4c551034e048a1afc64d2151041606882f3020a39d43e8435183362ff218ec1a70633194473488b105590b6e5098a2285b3009c00a81b085a33f8c732426d851e21e212cc19b100d09462e982308483090406980d511d9090648d80d113c507f649780d1140d07be0f78cf51ae203ec60941ef83de2fe407a8d2283df03c40778c6a8397346c00881cb19de03f460541cb81ee03cc5f741898c2a187417341818c461f920adc5ad0a961d020acca6f07aa323209ec5550a9e167204ec6210c7a3adc5dd82e706ce027481e90b08277174c22c41238ba215d208dc1e90639044e1408bae821f056c29540ff8b9a07dc2e240df87da3e82061c1a5055902ae2e984228023004407c810101fd024621681470cfd023612d8ed6800310b405483f7021e1a8434e870b0cf60f8c00080708037101c042400d8b9638ba001c003003602dc0c48caa8007000c055842d19760034659808d179e165c5f5400d801a006a001c113194e000c0468ca1003602545e780c301ea32b41658ed906c20d447ff83128007006c0918003179e076c0ea8091194a06046534091803602545e781d50386329a001ccaf0226329c00d8123000601746518061196a017c6548bcf1782077c8388cad0b0a190416384fb0c3d000e0468ca10286006c0518095179e011c34186f90156046c0018cab1962076c652888520ce32cc2bb8176800702346508bcf0036024404780031782046c65580f5195a0b1c16880df03020de208dc0b70035044e00d8bcf016e1eb2046c01b016e0232055ccb70172006a046ccab011a32ac5e780030186039416781df195901562c483c28037015404680550b2a2f3c02380031782014400d8099046609641288257197a32a4657805f015632dc21785f9023632cc1e781db194a060438181130aee163c2f285e103be19542d58cad197632d407683691dba32c2089cbcf00aa076c65281df195a1ddc089411b815632dc00d82511952096465e8bcf218a1644658901104da32d2055c055179e2f040558cb30b221db474c838101be16d46d0860b05b2331206fcab1179d02ae0558055179e076c0ef8ca5195a1ddc08d40ab8036096465e82511952017c12b8caf0466026402880550b1e16140de80df196a0cfc658836b0155037e65e8ca900be0dbc055c577087216545e780470006030c5e081db03be329465680ed19620f2c05583b719721be406f868302863282076c0410ae63ddc1bc401b80a201542ca8bcf008e030c5e0813b196e1b1c65a806101da32cc218836f03b6077c00d8ca5195a32f48338ed90bf60b3c16382d1047615dc2c28caf1942187c0a186830df20edc1dd843307a20f2c2458cbb197232c465f864d09cd04ee02a8bcf178204f4659842b027615dc2c5858f0b0a32f411d85f903b6077c6528cad0e063b642fd82cf0bca32bc1638ca10caa187c0a18cbb0ece13d465a413d8b220562076c59102750156655805501da329c1258591027903b60768cb71956015402980c3039610bc2148cbd196a093c36341cb85b607f4654823d00be2f3c0eb8cad01da32dc3b18cab00aa014c0e5804701861a0c3548457056207bc65e824f1e7e0284081835f19c507be65581cb03fa32a411e80ed196e1d8c5e7804705b6017c34186a908ae0ac402a80530006030c0f78cb500d202841268caf05763c620f7ccab039607f4654823d01da32dc3b18bcf008e0b6c02f86830d52115c34386b90d121bac0bd82410b5609342f381ef067632ba16dcbcf03ae32b46558f992211090602f86870d723c4c5e641fd979e07446528319195503b665580c300aa07f40768ca683fb092c2c887fc81db01545e08237003632f406180531e5e32a412080091f360fcc0e5817b04ee093416d8caf080a104465a8cb1086a16ac1b683e50e0e1c2435486b90e6a115c0f7833b0bcd0156076805503f908de22c80091d2501560768055003632f4061805104961ff47568f2b1e5e22ac810806500d232a46518cb50b56203c18d823681db03b4228433f88061162076c055179e030c5e081d104ea3d8c65240559966072c0618cb701da32d402a8ca900ce3cbc7958ca705ba013c6508bcf067e1d9c1218236867f050c11b40559966072c5e78cb701da32d478d86fb0d5a109402a8ca7047a115c19f87670562075c65085251959015665981cb179e32dc0768cb51e361bdc38280c300aa0f9c65e442581da32d46598cb7084a11464f08ca6884b072c5e78f1b0dee3b940bd823d0ece075c79f8cad197a44245e6824d1e19) (ReplayFast.packedGroup 6 0x337e1158cdf04592c0e26e8b029a8b197c78142e58ece0b92573ccbf0c3d155e23585568b87170c5734cb1829a3b2c0b648e989be23a258ac52716892b960cc8212896712e425983bd202129fe32d8b0a943b14446584a0d95ca2c524f0c5e901410f9e4f08a1d13c20f9c53f49e193c20cd45068a3e99c332947174cdf807a06ca66ec19104091d460208752820b131408245af8e7a1d442d740cf819e239c0164bdf890e1fdc2338465034a067c01649c9829603aa423c197033227221fcc451092603d41fc884707ee0fd466e48479c6e0fec66f44938926211c1fa83fb17bd0fe66708e4707f238e2695cd651a92076c6054d1f84f608a268dc2a718f9341e1b884269447186430e8a22810b02cc04246c581ba360a005c00b0d892f860058be0910b002c44241198016046218ec00b06390da600583688573002c15c45578016155a18cc00b06310de6005837881db002c0764cd78016335a046c00b011934060058f4a99ef002c841485d8016217267ac00b207133ce0058d2a852f002c14b4cf180163ab2677c00b217d33b600590b89993002c85b4cc7801638f248cc00b1231331600590649987002c8254cbf8016375265ec00b19e532ee00590548f53002c3d44cb980163c5a65bc00b1fcd32d60058e829967002c74240a180160282016c00b00591d4e0058e788e971d4c3a54cb18ba641f200ece930b3a0072652cf5d0b312f6e16690da911f223c5884bc59f7e14022becbc50af92b2e2e98f6a922b155484648a78a32434a447c6651609084e10990808d43174c03e822e8427084c3a34203818e080a2e1cd6715e510761d1848681ff1a8420e40df8a160fb406f8ebb0a01001600585cd159607dc07f85c30c36245c00242dd816e0b72438cf3701cd124e2498bda90d311240f7483d879637d208bc54b022d20be0d38230901b173c288907c8fff390c6f3857b1c991fde65282ac8fbf0ab430e90fe8faf0ab430e84828a6731042998c2e8897112c156404f9a0e2fb40e88cfc8017223c41e800b05de203402787df105e1fdc75b891509ca1f5c43480d50a8614fc0f78f6b114e42123fbc7f70ffd1f7e17b800a843301b410c46058c0a0d423ebc7d70cb21f7a434c8690cb221c2422c64f0c2a1ba2005c00b107b20f432c8844889718742254caf8a12400a656ceaf1a39007e00f8c04995703f407b8cec995307446a74ca797aa334407b806a994b18742434ca380fa09421ffc28907fd328687f88c78c3a0aaa406c80d0cba203433388c68fef19643fb4c8b83a63092411c6390c9d20364068822903b076c621480d8cb220720a8cfcb018a409c0a8880c98fb01047e245c58b7e171412a90f2989f094c2f649ab850a0a0c4d542c39dbe0b0a626c3f70149198632b86609283445c4a048298b56386a362c0651051084e3628212901f082c66646a78d4e035c4074c078cae2c7a377c3fb006e0f1c1b581770dde0e525fec09718460d5a4cfc99f04ca2b8a315c5ab0eed18a63158628975710a41fb844d1dd201ca5d3c50f09111b9619d8a8e8d372eac32c8ba6868304fc1a0831b0dca1a6c0884beb8cae2d0632f8b4097c3187c238846f0059221630c888488a3331c2288cc907f6362a5e7ce19091e35925e0c42f0bf2114a5ddc8b109692e3e0a785448ab7138c2a2423d88323f420f6c17b047a07b20fac5cd0ab607d42e040f1971e318c0788bf0971f03bc07a8d1e81f733c46b580fb18192b2e0fb8f2892070174775415382a60c9456548f58126116a43cc8f510f2240a2b1c5470336158a5a6c1991d612d1623484b4961b196447d4afd926619644974af18cb22e3a42bc42f10ad2b5e8918002956307bc155828d1d723bda557c0bb08b510c62188f3121812a0e77c81e494df07dc7e4455f87222b742af4a2789823a8c77a83da9447109c2cc4a178cca090a4f2c4d9189927865068a9693bf004c87b48d5815223524dacbf101ee33c248fc063045123c6478891f01a2279a458c14b1161246e2f48e2e920f19644de49058336149247fc18904ae168a47ac8ff10f321e4483833b11e923561fb88d491df034406989b491d3118480c48d588521dca458d0f902d522be2c18e86915723bc06980d113c9221606782b890f30cdc19a88fc8373186c0dc425985060962424c2c9096d20ce18182fd1375090e18182fd137908fe121823f1b9d205e1628352901f3ea41514807942e289a2f6c6170c2218742f647e5a236140a314c62d0c52298a37dc59d0df51f0e188907887d30fa47ea47ad829e3e923c0c42f1e7510c621890928eef0fd481846e98a1e1ba2373c42b0dcd1d3628a874c8d570934355405180a2430a209c0b508251d9e14990768ec718e4424430185363dc217dc30105f51a2e3458b4c8ec30a44627475d86ea0dfc243475581623f423a0c0b10f01102e01f837708160ea2385c2550b763f722d1c6150b451c260a386550f8505660ac8a6f07a20f341e48c8082b3056438483d707a6322a384ce5d07b231f20acc1591cbd1c0e7258e408dfb095c0e446fba24207e237bc4f7096d064e0df81928dd3139424146c789ca039c064844a8d6f03742618cf68d5f189480d415982b239b2356c46317c23db2354d0f908b21512353c0d708f51a861d283ab007e3a52294c77901c90466050852902311a460cb819913f1)) (q (ReplayFast.packedGroup 6 0x15c407c80b71f3e09dc04f816d07863d448128eaf1d1203d207cc2ef2152189c1b382e921b629242f58cb11d120f0c07ac159087e03e408080f51b2503e664f80f9183129267a884e89487075c41ec83d07aa0f3c6f9483d907a37ea397cdcd0e5e375a435cc51193e16ac64a443f887e21aa51ecc35187d25e66258c870b5631fa494c0f5125235f24a7cbd1039e2f4a494c3d507963612486c041055d23ce658836691cf0c2c611810291b3143c2b8907c91a719645a147d587360e8c2b9878c8e071c0c6c7909b18d50e5e1cb88e68f1b0c2c6618fff02051cb62e78fba8d0b40a4342816c8e1b3c3458546f59d8e0aba356c66514d51a661888d8b19621ab474d42e98622433c143863d0692419c17443df8c360aaa083c107097a3bd434541178bb6218c2ef84c11709041e46c8117141a236408b84ed020e0f7c18586f515e2219434c46f582c203aa34cc65914f90f7e08388d9022e13b42d38e5f19ce42a41028e070cb22eca083c8d9022e13b44978b8b16d6034c844872d0d320f7c185810687bf2dac49780d31a49041e53c80dd020d045e08b89291ee60c4485490d11252045c1ef831121a23abc49481170dea166c31c872908be0374605878d143a1964577870d16251e3602383110c9e4344296862705561874146816902c214fc2a1853b19ba432c7b58d711aea35846a085d5085a02b40a0805f07e6113438b867f046608d41ad827710f61e32394c65915f51bd608b89290622434475785eb087e35dc1ef80dd1ee50f7e32c8a3e822f0c448548116876f14fc83e41178622045c31c864f05561874146853f0a76432c27f411792520edc18890d11d5e17ac2d08e5f19ce071c8548205101a045c1ef8728822f1bd406e811711e6234c7708e088deb1f547708d76876f0c448688eaf076e166c4868a1d05560a2437a490d874a31245288b2520f51bd675786f515362d1c4bc826715c91bd662480dd0cb2295a1dbc5a1121a339c85486f501ba0eda486c5eb121a21446bb47d5a112034c3ea472991f2289c52143df80b20f7c61c81b712490f7e02c83df187206dc5964117a1121ca43a78117144e29223a5c0d30fe90ede5298a11129e045c3a583b69253434451e890b14762bfc4948af6947b43445348a3d124e034c02c8aa30fea2e02551c3111cbe339c854898b040a3b7c55147f5871e2b743fa4a3da1a20c447578af9147a23ea57cd0d1174a29a65a583111d5e295451ec0dd189124362f588631aed236678b830b062223643438b01121a2be451e8929a112034c5d148d986222c7c34388d916f20c441858665125229a484480d31c092de63328b78963f1a1c58f892f17162dac5d2c05901a62e948444f17916e13a4710486b90d62c82534c0dd14d13b862ec8ee09e2719947864f118cb22c3a6c7cd8f078e3192786c65b16413c0e32d8ba89e033b448864eff80c601a420f484b871e222c4254ef99612199458d4d9b8796366a77ac3111c410f7e22283de9de715c42d04e218c9e185c155439387262c72702c72d0d32041e02c810698d3187427f4c4980b2302a513c44500b20f7e1c580d307be3bd423d43a187160ecc5134399834e174c15683a10c360e621d0c1a70fc60ab4661861b0741152e2a585df1c411fde70287f70746330a18ecc6918e216ac62440c3863a1f8c0d380c3200238141d18cc491cf239c1554eeb83f22a7255fcabd0cb22afa5dbc19b176d3ba6132898a9dbf07a46244edd877a13c47a4496584ce259276cc4f11cd91a8665182dd0d41274e4e3844513a53b5e65087c50736331a451c22f114608c2765cec921ce1c5263ec1d51c2917b61578c7d194108ae2f6822a9273066c0cc893892e711244b94ebd8c2e39b275dc0d301aa238a6bcc425197119ee1ff8a9e8b3f117433d436981d203ac06381148187167c1b481230c36030a5e0c37f0901239e30e88e6803b146400e4b95815e2f02330c66117291f7e3e287de88cf1f1423347e985e61fa2627c50d1ff91f5e28b87d687d3142c1f447ad81721eb23a6c0291af10c8e1918c4e88cb11943a6409d861e027217fc2ff06a1056e2ef815a86f3189c1bc48578476215a14bcce3052d046623481188d5b1894356443984be10e2000c14100013ac6058906c863b1f8c18e43698fc60da2679cce319e5045e3198116998f331c1574eafa17603a2756c61514452c961c7838d148203745924e858c7e186c7428cc49d47399471585f91cd53a7e30d86170bde166274ac38f1481046e08d8a5497fb02645fe4e85877a166273ac029077a39d2473c8e7198926de19d89b69cbf068c734411b96ce2db44bf811b153d1f7e3ef90ff0356397a741c11f1aa53a0626a8a5494533fa430f4a19943228a273cc4d516bd2b160a982aa95332b1419a8a989ceb11ac7a44e6d8c3a0a347a44709998a0aaa21dc43b0e1139a614582ac9c6738cc1154e5f83461d4a233c5171c0a1f5c241846719691f9628387e49cbb0e2c59c4e4d81920b9a723c39b1c8d392e32288cc9c1307a4704482f8ba220ba723c54d074633da71ed07116b2170271bc095010138ce5b7822c9c37039c1734dd58a0e194a6d0c02b003206c26c5d0e1219d353e143830b05cd0ba66a782e89aff024c2954d738c4a187a6b2c62508c6187a67bc6250ea633da6afd0b109ad353e14382cd0555) (ReplayFast.packedGroup 6 0x187c2c18f48918f39641ea8e52905f160c4b04075808201d234cc82f0d320f2c1ea8e54905f394463983cf1c9d03d607a82a711ce0c4401d86270bfe204e0d581a30ada16942abc8590aae00b23ead08b1a5e0f2c69943b79f9e2fe2115cd37207e34b207ac5ff01ea239c188830b0076189c3ea84df1cd2169431f854d055a3ffc30e828d076e08ac102836102d2058477b8a890fef16242c8878c8faf2f9c0e68be8876f17241db47d581ea0c44185803b0b4a18fc156828d1dee2c523e2c3d51b351e3612e80a08f0f00a41d540f58622239c07a84f10bfe1bd618c87f68bff0c442d340f5855a0a2c188830b0dea17fc07a881c8deb0ab430e88e70622120c18c85a6890312043288574807700ec0b3803b0dea0c443c384e9194211f4324851706220aac83e8ca1121a1f14029861b1dae0abc31385ed0b420e041118f0106cd1e1e77a86f48ea7363481a8c148ea3070c1d289df1ede1f5c3a884828deb00ec1efc167116d070e28b8519074903d658081c2807700ec07a831107be068c2d343df807603d401580170f1903d601d80f507be0c443ea85a687bf00ec18880f511ce169c1ef90a70ca21fda34ccc75078e31da1efc03b11ce0c4407a85a7035623643a984ef09090c1e85882e280770abc868803b01ea0c1c2b985a70b42208c34c847f07010c1e07a803b07be169c2e4830709de204a377d0e709ce3f221efc03b01ea43441ef86990b421724881469988321554411859b215213946d0876319620d9c2c3c0b71f3d0f7e07a803b0b9a440a01dc03b055d0e5e31386f5220e0d9a116c587187100ee07a803b045a0f7c020850f21a20aac3428cc5072e41f41cd85d48d0b308c665443f9d8a41bc1b343df81ea08b428788c6845b0abc116839301e9078661181e0872715c4881422d845a16821bccac5147d08b611683790ae620ba1bcc22d102603d2116c03b01ea13bc31c859b045a1a641b341d385d2074c5218c591c5a0f1c62b422d95e200ee157803b034e16820cfc43f072500ee0d380f5033e00ec417419f834e20bc3778787045a174c07a81a5034e43a40cf89df0ea60de420c83a906ea0f7c277868513ed08b607a8627203608b23c3c6ef034e03d448a865106ce053448d8a490f0e169a524c03b01e9231e4638486923705b40478bde922b03d4313901b0dde08b60cf822c905f208c2d3422d86ce2c040a68cb9045a42a484c4813918e1212377c0f50446440a345cc8317c60fec64b4399987a0f2461d40f981f231041eb8df481f30f641e98c3a81eb1bbc34584ed01f203d42d385a50b92043452482af1ffe0d941568617073224542c5881c87330e643aa882e8ddf03e418882ae8b8327dc8868efb06cd161e6f083cf1bc9072e2f885c081f303e407a86270b0e15740d381ab0ae615b42b8891b06160c4476585a509da1a2c2bb8a47149242940e5814910262dac5d18c83192e32343778be294933d742c48712948f2f6c6af491ba15203e22c3c0f91b0e169a129ce95148d072e05b9062827b09540ff40f981ea03e42d385a5027a068c0d385730ae213b40e582a720fa094c0ff8095123600247ae8b7884a706ac0d18f830c4e3f242c38be08397072c07ccaf901ea189c1888367029a03e475b864f0c2618e41ad8e8f1ece094c2b885c081f3189c07c8571149103e657c831106ce03d42d084e90a7e05a41c080f895f303d41b280b720a62ecc2d385a10c722be45e8864e9767069c5d94bd186c602dc31384e90c9214fc6a7865307023b1c2e48f9f0b4215544fb8f5d0b8d2ece7cf8fc8903b20747e38c3103aa36ca40ecdd9103a36925d2cc311b960f3c6e44ba3974607546564ba39a2203bc6ad4b6b9d123c92592c00b08060fc42824b1fa20a38c2551cc431bee0f546ff48298ae601d218ecd9f19a6083c6e741018202074c0ea831c8203040470188291c3d04060eb810094d3425453481d303ae317a534cc4303be376241ecb6b18850ace15b82b303ae3032174c83d05d103d607a88391dea13b418882af09d2189c53485711ea129a6276831115461924868841909d20aac2d0861b051606c400c8a6906ce05a47cf876294d3186c30e84ed0c4e3b445344aa3954613b418884e90c4e0d9c29f82230ca52a8e2768311154520360cc8c2a80eb01d41d544199d8e3b241b3422b82461744115865281eb2e8c7ff80f50c8a2c7c7838b25101a2e8c2d2854d1cbe106410286450d1613b41b2840719a20d5220cc1230ba21d54851422ba14600fc20c823d22323ec404a822a974703d47838571164a141c83e4b7982b228325b5cdf7079637f2592c58101e92c0604a8b00963f03d432281cb89da2be40e54b01813e05b257cceb91d5d2bc605b877b8ef605b2083c58d084d03d607a810705de13b48688eaf03952b960ef81dd03ae367256ecc2d18662f446108c2f185615ec37740f581ea041c17782ae958b196451d42e985d23102534d1070ec503e66c582ab0c360a2407c40f5820e0bbc07a863914d20d9c3278aa389d214ec29f82ab158a31a2534c10701ea3c1411082ef0c72193c274859b016e150c29f907d044609dc15585d50496186c68d8ca5083d294e3868a518cb2199458742f985f24202174cc3b078e30f2080cc5b18c216ac62340f99d923f146658019011a1d8a07ac10705de189c2d08573034e))))) (q (q (q (ReplayFast.packedGroup 6 0xabe157886310d90b465558ad3066a29aa15bc0950be10ace55282db0676284c54242af96da21445b44117822e21b42608b830bba2e2213fc27f079a0f64648427f99360f4473842739542288419b8339142104f62e58fa1027a16fa029c05316c9094e333865d1641088e72c8c79079e395a0f4c8c718f1078663c83cb1cad03d61f787e4811b14ac27f40538cb62d4a01dcfb3096d0096868802502ce03d40298ce700a60094046806700c600ec8808c98807703d401d85a7004a014c313912108aa3d7c1d2808d1f4e07a40478097013233c40319073097a0d8c0f08195072e094c1d782d10fe6222445084490445094e0478097013233c40348063074a1c0c17489290566124c3f341e980d2018c1fc882a83c30e94129408d804a00ec2d380530c4e03d431d811b005600a400c846b0b420ae41de85c102ba058c0468cef06cd046e15781a50e11014e0128053023603d41578571036314347b541878892292a08dc685004a03d40298cc7007632cc76b85a5005218fc76e405381ea0aac0f0828b0512186c30b827f0c3a06c4342802501ea00ec31385a70b4241cc1b384bd02ba058c2ff90f12216116c0468e850b8224341d782af032a00f415b8a5300a609cc33281870ace1cf43a286db0e021cac1ed811b07b9061e1c78b67153e25fc52a805905ee3b7a029c05309e626345c88b9700b2099c2ed8c6080a7061c029841f07c207a417c838f09750be65aa82f916b507a65ab8b9d131e07a41d642b7832a229c28683bb02160c7c15b835b0bda2baa1adc6dd0cca164a168c3870975014e02984ba84e721a427941e1804a00ec7af88b6836303d415589151d8e009407a803b0c3a186c1ad827303622834839849d1fd906c61688aaf1a360a2c0d8803d083e3b1c30d835b075e065407a803b0b4e41cc25e84a5072e0fac37f873f0ace078433284f284e72454763861b05120b445578d1b06b60f841d78da120a609fc0ca825f004a03d401d85a704e641cc25e849d094a14347b5901706c6042c20c867b114e14142c3872f0dba28dc588844704451b762b3873d0db6199436e472f961e28d417b8cda8dbb28ec5908eed152919ee4478f1316122c2c58782f98bb60be2282c5050b0e0e4458285ed9622111c0f74587952228c4577833b05ee03c46b545058b8607ba278cae915e5106618f85cb083212ec27984f108922ac2279cf03172512ee2b387450e020faa08dc11b1ada11ea20cc419097621a4278ca65154e2e444c68ceb172d12ee781826e88330e3c20c886916ce19ec109897e88333bac4bd821316a90c7e1cb83eb0dfe1cfc36e8567063e19945d48a6d1dda2ab218fca65154e0c7c5cb43eb80b20f721cbc387072e199472e8b5c872f2d441c58b32870f164c434805286b700942d385a113ee058c7cf42d1804a03d42f642b79e222c2a137cb93071e2d5a111cdf51b020adc16841e1883e0fe45994053871a0e3c5934025a1a2009407a803b1c1624544098915004a03d401d8e0b0d0a07841b381690556106404680531c16169a0f0c68501ea0aac48a802500763b1c70580b704ee093c2d3805383563a142d24025a1a203d401d80531d7e09bc6738025121a20a4157402581ea014c137803b19ce00940f08cb30446173c31d86271a7e15b41ad861e84df1684012c0f50556088c02980f5070e00940d28914830f2a4c50a8aa7210e2a72012c03b0c7618741cb83870ba6166c75f8187004a0eac11041878512331474281871da217bc1378366830f0abc1f5818711e50e1e155835b85122bc4479422180c6088469d4053a1a2014a110c069011e002420f410182021cbc40481df1479014e2d2822300a6088425d80f500760ef415782ab051a13ca110c06700c6308c665910106b5014e25d8387044603d455784f1055e0aac110828d00a6107c1be84f3996a169a278c01300c601a46118ccb083e1f8c79e44bb8b4a0e1c07a82ab007618fc76c435b98460d6c6654387844600ec7fd85a686b7174c69d4223a1a203d401d862709e218ec839835b0932127448a82230b4240442b6861f21520a348658504844700ec839849d09323afc22a86270b3620bc1de8589074a0a245808cb106ce08848298af1016e44441118b2484a7115412980591892318c61c82bb070d094e25d805905ee253c1298c3b039e30aa25dc8e703ba075c6d1438798ca2f64635825387f6094a1adc4f101ea24541c3836716020534854835a870f106401d863b20e6189c1c38ce704de09c411181a50b4211a42798537097513ce2348fcd1f4e12841558505198a0fbc74f4387807618ec313907f0b0e16840d58cb30ada15c42b9861f1ed60a34662838709e63bdc25d4587883218ec155861b0b0e166248ac0f5055d239e61781cf188113c62d280f505560abc473828d0516187430b84f083a7074c38144f181ea00ec2788f490b4e0ef467381ab0d0a00b2473c0f5055e0e4c2d34813834e169a029c90d00a503e607c8aa28bff42ec072430b861617fc1eb83d91c5117fe62e83d318ad0c2e58f8c5e81eb0d9407a85ff061614342b7907c861703d40b385ff11ce0c4401d862706160a9c409430b8bfe03d43ef831109e2239c185803b0c4e04347ff82ad0b4a187430b828d05162a1c7368cdd0b220ef4139802d00860d8412e815d197103d61b280f491b3) (q (ReplayFast.packedGroup 6 0xbbc31e864f0a0e139425e8e0b01be0e0456581670dba0bf450180ff11ca158447140ff8a92034c3a5855f1385037e17786db0c7a193c04e84e51c16059c36e855d01be036c17e88e51096238a06fc6dd05de0bf406f8387139a212c4f640df81a612f42ae80ff01be280c3fa86ff1276084c4d940ff9a42289c2df40df87d2037c29c80fe8dff066c0cc893a8dbb1b7417e89e28dbb196417e89e68487090c32c86ca8db70bbc75c86008d970bf418189c08cc30bf44f946478336280a1c3c199070d18fe50b862986060bf44dc46258b0a3f821a5c15d0c5107167d7862c81c72efc65c8017038a038a0efc00315ae084468941dd99fa077c5f340e38696038c17141d983b207745f644c7898e161a308c6110c4918b61b38f2b0b0d18a631483630b0d18a60b18f2a8c4b2b946458c208c2307640e781dd186d180617e88ac8bff2adc32c8ab28bfb273c32c89cc8b7f275c32c89da8b5f22b42cac0d51171038614980e085cf1f541db40df87da142c7f785010c2a186430e90b101be0b9a04ec28f068602745cf4587a056340a046d0b1011915fe2728eb685cb186430e82e48afb134c3f8439f92320e7c24444859efa0ea4242456188be13044654525851e3f7a282c4491f7113764308a0289b723c432c824089ab184489044d185de3ae225dc2870042025c5fe8e1a83130d5c0c4448186861f3a23ac067123d03fe1f685cb01fd1196015889e88a3191446684d509250cd60fb8c170bd20cd221dc6a502610d561c88478836b1914570830903690c1e1788bb685ff0a1c75e41938ab2064a067c465019d072e123843a82b718bc0ad41b58b02059c1aa8657036a1204322865f107224c42a480d105fd06d62c081b50cae0d540e58301060e12ec5f58645033614941c888cc860f197c0e58b4f060206d43228306836b021432286610cae02140e585cd06aa1abc0da4355804a209a183cf230a090c0631285cd2035072e32288b7060e433c240865708ea134418083550b2a1dc432f84510e8e1b4c14e86010c8e1f340e544518ace15841c485fd11d2114432344d1860e433c413447597d61344180864508ea136c3a386d3053a1804282447593020e4423a856689b741341c88e4a89a3279c4a389db0722413423ac7450e5613541c884750af906d65af8e79036912060428d44860f0c1c2c043878336250a183c025060e195c1c383550f9a18a40e586470ee216544ed873f0b2a20d44e743878cae0214322831502ce1202183c0850cae0c1c1c384d10ee21cfc826857f07222d02268c5af09a10e1e4ab8977130213541c344d18c8e197c79144cb87220e3457d448193fa265449580d1032e33fa183c65f17510bd626888cc84e31ef43d283370f4d09a60548baa8397132c5814085810a198a0dfc17f07f230b20dcc1bf05d906a630c81b882a3190c18340858352054425e80850c8a072c26d8c9d08c216942a682f50901072e0a881a90f9a17fa0d4c5bf02a3191445b8167039602142c3854d02a209c40918fd109ba174411780670a9a048c32081a9073609a226ec3dd0612124a263c14b05c5072e2e081ca85eb0e8c1cd86410a9a09a665f8d648397161c2a681510ba208c43aa812282a3191445b8623010a13742c3854d02a2072c1ee818f04d223a432286570cbe20941aa8a0d171a2ad414184c684d302142a6819310be391a0e5c3dd0c8a0c2441388cd036b035417a41938522064a0c7c641036a09a41028e7f19ba063c5ff91130956288a0a8c641051e0d0c8108b9f04d21fec0a89112837706ec0e544dd8b0218b42df84dd0c5b1724311901a89bb0c242e48623158e0f74249c6450cbe2094466824105e902162c085ed0612021217ac76b1106191a042c08507ba197c17a8a55135e23ec06b8f231d02191c3b886cb0e4a18fa17ac0851c960f7432f89f10cbe0bd431690d90da61dd43e042f58cae24c2042c5810a1e0604184865f07ba191436d80851e460c5417a86d30eea137432342f585ea124c0cb8bcb054a034447d449391da275c4e6806d09251b6e36d83dd0cbe191418a868509bb1f3426e46db87ba197c2c38f230a1e198c3118645097a137c32383150ee21b2c17a865306ce15bc86d81690a863d3c36d87b11796065c2c88a3b14c232246dd46db935e27b406e8d2a8d0b36e463681db1c3919ee2e882308c7f1f4414f887f14a917fe32f84dd89ba132c57f45f185660f9c1d98a1885eb250c46d82f512a917b60b386628b8319141ef45bf8cae16be26e84d515f5161e32285a48aff197c5b645058cae233426a85048a8f141c27f452b9c7e36d2282c65f16da15f45f544f3804a2b8225dc65f1569124e02c8bd888a3132c5c644478b0642b220cc06700c6023c04c8d1e83db3b9c0f643f982fe30f40e68c5887d7155467043bb8b5e4202041c3bb01050f76012866287b7186c44243bd96020722109c26704250ebe15685cb0c4e187430b861b07da17121d6c0ef1392360a196cad719f50c1e183832c872f151c2bf43878c5a15f2168c2d1225228921adc3370672286a0abcfcd1aa6055c19643599fba0cd6195891706b108ae115849301de114217cc06b01de2f5216dcb8f02d5078617c82db03c10c7e272884485f3393c63983d11ca50b6e1eb83c918e903ee07d833b06722a0207dca0f066e287a078c0f101f5) (ReplayFast.packedGroup 6 0xcd413f8e971da2109c2cc82b907b604840b5427f8c4e1c5410e8dd4840f009418b80070b3603d415381950c72189c1a9820705b236840748bc70706109c0f082b3100e212c1394207804a0c5c003859b01ea0a9c31c8627034a28747c2827f01d60d246e8809f0126194430f8efd040e38ca13fc02506a6189c1a582299e8a0c6207ac02502de0ab430e8025062e001c31c862701ea109443d40f5804a0c5c156844b1ffe08a414680e90516186c30e80070b3618e4313881704fe09d41a580f519ba0ba432885d505b6105c17d42db85b640a41f4876285d3009413a828d01d23ffc31386530a22101c17d40f581d20ba42e58407074a010c07a802c85d3194c2e283eb0a223d742dd83a505d236240ac427f88960a34074859b1ffe00943138a1d074a0d2c1c98e890ca209fa1c9c61d02b23d743f242fb86a6068c17d81aa87070d4c1a5c3e703550d2687588b08633109c0ac430587ce0d4c7118dbf03b631e216bc275017604ea13fc7ad0d5109ee012822f84a62afa04bc099011e09ea003c007004a0c5c3e18007012e0094047816a8453023c04b816a84470e0c1f841a386a6068c26482b28357349c0d1c9b501fa03cc606419f9626132c5774007800e1682091cf0f0cd5045e873877f0451030e00a8786800f009418b864d000e009408b8f970185045e00381230186069c2e890011ffe0a2c75888a28187001c091802504ea119c01283170b5a15cc80a82ad0d0e182c40e4007804a0c5c3268123004a030c2a785c90346069c37a8117000e0b741174117a01e1a32061c123116a00940d19001034e17440618e690512228c2098117033d068e0918573004a402c13a81a3103a009421281c8834700947bd411786a6045c1118879143209cc15980d3107d045e2f5827f022e2aea0cfc3530bd6067c1a44123804a0c5c3268025062e189c091854f021a192c0d581a3054e2f82091c2d7004a0c5c18281230ede11542b8901482470a9c2f58025062e189c18c819f0356048c012876f0d1e0d4c1a4c3e71cb634a407e8c7a860b0094091827505ae1f7c7ff82ad06a60a3407483050786078450c827305660ecc2698c8d0a6234d216bc025062e193416b431982b2192c70842d785ae009415381a303560c5c313864b0ada2f8216bc123004a04347ff82d706a609d41e1830503c221e450c827305660ecc06984d31a690c162f58353033e0f9c7128dc103b631ea17dccd112b10ba61a981e1194e2562172c5cf1cf50b5e18c8488824740040d3861b02450a1e1fc8dae848709ac7744221836e037467441dd8eba0f120ebc1d7088611144c741d792e625d20d6c61505c905c687a8afc81bf378421b8de88047090447885dd0845004600881ad011e025c06f802303ae077414382ef0c8212ec2a686231a96308c0c4905b044205c47d684ab0ae615c47448159060a210a110c309104107760eb859b01bd075e14380110132025c047802105de1ff45fe8778835b008c00880df05f6166c011801105f6025c04782ef03ba382c0b840238022037c011859b004a06b2011d0d10022008c0d6c3090ac1008e0ee8011011e025c04c87fd00ca2e7c06f8f830c46018c01182ef1d6e382c0d685d12146447c2b685730442090c09383631516075c17e86650fb5090e6728010835b023c04c80970ffa004c01181ac83bb00440478013012e02643fe802305de200417181ad1f1e447a0d6c277035a1842080c53d02d9037e00880df0606206c86880df00220bf43e940e384ca3ad2008c4d101be0bbc30080111c16040407181d38c4617446ea40118486074c071860103ba13b406f81010c46153432085b302c221c400841dd81be040431185d12035074e06f859b03ba19640e942438b4a0bbc300863d0c9e168407185d10c463d4210dc5111595075e17482ef08aa090c0eb82d703dd075e1ae82ef05620b8c1b384a504361a642fa834903ae1a7c52183b6869334bc34f8d9885d30bf44e3424385fa274c33041dd85fa27e20ebc7c5183906862e88553034215d20e9c2fd13f904061848100839f142c565418991fe0622070c64301c10716726861e81c70c2412180e3039e196410940e381c6059c0718eb703a615fc1778e0b0c4605840b4853f038a1df426d81d883a7038c06f82ef03a6382c08041d383a6037c08080e302ce038c06f857f035e1e5404e82ef02c205a431686ab03b1074e06f883282b718f43cd40ff91a62cfa071c30901c603fc332815a839f0bf4505415b81c6084a080c2fd13f5038e31f80e30b3614e2071c15b035e15c431087a102b606bc75b82ef039e13a421f85730ae23b0c04e81dd16022bc48288f6710fa038c74c8fc908060fc408041cf872606ba080c1d302023be20adc2ef07360d2c29c83a30bd63adc274815d0c42037c0b18349155e3ebc7958a8b05c61284252850d0f4213f427f856f07c204d417e8a03039e0ba44e7815b1395073e0e781d715b90d261a4839a874718842e487a086970bbc1cd8eb709c20d2c1a4c2ef02ba0d9c1a48d0087372bc41cd83a303b10e6e2d0839b195d0776578836683b307640ee43a391e2196c32c866087373adc2b5863d0c420e8c23e839b15cd14e61a380df81be14e48688ae08ac30bf43ee455f9e5a0d9a29cc0df05fa2092109c2fd140d03fe17e89f481bf0bbc75c82430db6))) (q (q (ReplayFast.packedGroup 6 0xc8c1be823b046a37ac6e78ff507e6098405240318172379421683330e361c643798705064608ec11a8c391bd60be405c8de50112377c01883f506da1ddc1ca81db07750cce17c80b91bca028c22683f707ea334c6ef80b31ba608ec199432d80920c7a187c2f9017237945ca8deb0b120ada024c0b91bca37a421682f90146016c1878d510092051433f86890e2e1cdc22683fb1bbe148c2458fd2861f02e46f28de9085a028c04a808f20b230e46e98047061e240c1968d94866702246f5432d987242c425283199bce0c5e07e8d08861f0be405c8de501461c5c2268b9507f637ac0448dde860b30e401780471ba6016c05c8de5085a0be4051809507ee09a42268209041a1c5c1158dcf120602448288d95064e377217cc0b91bca0be46f383d918710be618280b9061e162417c430f860a2f2418783171bbe3a1c1ba8fd3115e15dc417858d094a12646a88319064702dc6e9431986320c7e0588cd2863302e46f28deb0bf208ec12f8de9009210bc0518bc900b620540e587351bba17842d4832310124184143822a862f02e41858de4861f02e46f283050802377c185c3d518710c1605c822c85f71c2c6e7407380e601c4106812720be373a17ccc391bca08b41ea8e871bbd0bce1d381a085d732fc17542e98c464482172c6230c3d0b6e25884b908da3bda161cdff1c62075464b42c18582238c06989c485833aec0688908857f15cc1d2401980322072151c47d0755077e17c81df065905461a1828f02a212020fdd02103f60a3c6d48b9f05460524050425384a626b40cd8944854702740b488b684a726b44c941f983f2009400882fd1cf907e6008843281b32c846038b2114fe094c55e8025139a0a8c51d81f9057e0a04161890b0fd21b2436a87271eea0b6c31d8b210c620b0406c8b1485b7094c55e8025139a0a8c51d828109ca138c57b8f75057e2eba161c167191d0a8e16d809d152907e60898b210c420b0c51d833b152a0b9417482a303f2007440c42a385d22c6c0898b1116420b0c51d8339157a00944e682e512e20674140863112160bcc7868b0b05f62bdc27280d10a92067415187bf0d920e242cf860885f7035c5d882a285d32c8417482f321a6144453f42f392160b944b88b21058628ec19c8abd004a273419d8a950666044c5888aed00da0bcc068812f17863aa2174cb21058628ec19c8abd0cb6059c58542e59642196c58582e50a0e0e02172cb21058628ec19c8abd004a27340898b11221e2c6a161c2db05f62a52089c11305ca2732089cb21057e044c53f42bf80220bcc51d411385862a541748af7057e382c7ba811314760bee04e8c8e85d30afc18f42c3857e2c84141870d05b6382c51d8f7505e60cec39386d71bda0c7c57b42bf857e0c3c64742bf857e0ba44b842bf85ca27341778a3b05f63dd418286c90daa1b3c3a786b30b362c5c5908631050206dc0cb82c3057e0ccc18584e314fd0c2e58b8a3b036e2c842a581e316361bbc44b43058fd2376c4858f5f15ed0bee2cd8b17164228ec31882e5139a0bbc06e82e912e20b0e14081b705862f2a174c5d11642188432d8dd516150b960128c8e85b72c840088a0d04a6196c55e8b0b004a0c3c2bf8e0b139a2bdc6cb8f748573099c0cb8f5881c7038c15c42d9974a371c1ec83cd185906e630e861503710af61e682bd17e90ae656a826712cd0a9e2648a048517039c66480e4850f187c0c280cb19ad09fe5778a3106762a4213cc0b116dd090e49c89bb032e259a115c6110f6108a64be819713b907a625483c083c3341c1df41c38c460b920ddce270e921f420bfc17f107609e2076c9df21d23dbc07641a3a0e206ec71e417f88520fd43b2414d878e165a041cedb0105006600c814d02fe07341fc848f180905fe616848f180505360bf81db03aa350a08ac0fd084203dc67440f581ea09ac133896281eb25fc1328ac880330a1c2478d4719523022003c025062e001c2cd8025062e0064326900a8033009418b80070c72189c00c82a7109e009418b864d000e006415380f5022a00941ff814d1d05059658886591625045631c816501d203ac6e8811482cb00941a986270706109c0f0401981ea0ab414680e90c3a3ffc0128317000e18e4313864d0032070c3a8865309aa3d6c864841b19ba0bec1f388170355006601283170c9a001c156828d01d20a2c30d8fff04523d742c8858900321a1c121816510fa205c07c875303d20aec1688807056609cc22f8e13071e141453a41659c5e171c2e690b31039006601280f51ffe0ab414680e9000e0c5c3269015070608a42c485910516186c30e87c30c72189c40b801909aa0ebc8648cdd04ba32da00cc27f1e8a144c7ae8b8f02ca0efc050900700321d040d1822b04922072115c1ab0456068c02c80fb10d62cf213fcf5d0b9a171c13a81ff012a116418580f9103a07340ea8ab9157630a4132894884870f9c18288171b7e31e477d81d11bdd08a601283170c9a0ab414680e91ffe0e0c40b81e183c2201c13981a3071e320c1d68d3081eb009418b864d004a03d40b7420781d2374400a8029090903d680580f4834b345462880ef1ac504861218965159903d60128317000e166c07a82a70c72081c52381211b422f1c0128627034a14447ad842506b106960128627045208ba090cecb1b5218e40128627034a) (ReplayFast.packedGroup 6 0x3dd46f3806f09da13bc287853b1bd200040a08de300d237ac03982df1bba012432a824905c2243c2db8fb680e740141b1813902d501be0a580e70052005407586490b0e1d9c207856b0d8e0eaa032c0331a12334c8588d950252052c07380bd006a377c7e18f5d1bd200046f140339a1200cc2528de701fa30e2019ccd30296019468480331f9a3654094802f01ca008403b848b015210f46f0804d00de378c116891c80df052c68480331f9a365409480e5017a00a400a802700e6377409f87b71b9e092465e806e80e7052c07280210f5101a61278f4280cb334c01a8ddf005e01940938d090066122c054805b087a30e402380fd1bce129424d84a11bc208b46f480df123a378c034837700e63e3c6ee82eb028e08fc020867f063a40ca039c12719a634240198643179209240c8807301120d8c1938ecc811337743e7814700dd01ce124812719a634240198d9502720504289840f1bba1f3c03740659a120384158814b00622f24796816b1c161f341ae836302a243444558ddd0a52432c1488d9502521a7c6e7824906f61f2c85981b50b9a13d2017cc39063200d46ef843d179205146a8814b005e08b41ba8073094a0f1407581ad1d3900be115808b006a377c0178de300d20ddc02085731f8a0ea408d87bb056900be045812719a600d46ef8c39005e374c05483f7085240dc03286790bf21be46f58573011216846f085771e35022e01a8ddf1872374c21e808b0bf237ac044822d020e3644018814b02da05ac0128d090582137c36380eb0eb2169c2d280270042391a045cc3900e3016406c4065815244ac03840358616334c1fd8389087a00d40458f8f00c9022e03b8c3907f6022c1048fc10cfa1c843b2852d02460244796809b82963642048c15d19dd022e7c78ddd00ee30e402380a900b600c404581270f5619d4376809081173e3c6ee80771872011c1fd80a900b600c404587190e2e1c14048c27704660924127867f0122373c6f5813f1bd218ac6ca84f91bc5022e3b2852d0ef501966ee806500ce01a46718d951b9e107c18d8804806b30e46698dd3006a1bcc61c8dd319a6022c01ac3fb0cf21c1c38d80a5006a1e04104820d1b3e37ac6e781830e1609541008de30b5240c2045cc3907f600dc37c822b1a122f2407e80ef1bce35440458de100e612943ac802901923a741e2408b82960dac3738395091615743ac80eb1d721ce203bc42f085a37ac6768de88093373c11f804880df016c0ff809b041237ac03782471dc5012618d805d02220d0434e8520806301240188d950162334c0948d0880630c7c19180310092049c0658093024a0ca46e781531bba08fc0678de9028e097c1068c39017237940678de9085a00c430d86170c3a028c5e48047005e23543b9822b1bc60fec1438dde809302e46f280cf1bd200c4024852f00ee379c6f0814d00e7031c2528758809302dc0588cd3019e37a40bb808b00920c146f080731bc505de05180b91bca0be40678de9085a02c46698c39016e374c0c281771bbe00c4291848b02f235440638758830b00bc39887330cee1c74037826708a505e60678de9091612447e98de082ef0fec1c287aa819f033c018861b0c2e024c5e48c3910e236420a6cd51028b20dc61c40cf819e041e6f383171871033e61c84a11b2100c661c83190162334c0838de100620be404a808f179230e465d8145045605346ef80cf1bc61e7c2458430829b065404780951976374c05c8de5005e0be41b5814d0cf219f437c86f30e421b9c0bb83950f0218cc1cb901d203d053604780951976374c05c8de501460294133814d0e361be43cf848b0dcd033e1bb80410ae62f1c15183a90f3e13e4250849f019d05160478031012a02c465d8cd3017237941f983f707f605e46f1410780622f2424e8107078500c605c8de5179237a4018852f1bce01dc6f0814500aa0f0c7568e9c828b128c24c904680ef024c04a80b91bca37a465c8cd3016e01dc6f1814507e60fec0bccddf06ee1ee4115414580ee378c04980950172379465c8cd300b630e402380b71ba610b417c8145041208441068d9f1b9e1c2c7ee8deb0b5208ec2fc88570ed2147c2f1871e828b024c04a80b91bca32e46698c39005e011c05b8dd3085a0be405180a50cf219f437c87210456113c13187730a3a1b9c1dc8ddf0aee03162b985a080ef02e46f280b71ba6024c04a8cb919a630e4216836f07ee01dc62686750dda0f8a03bc0b91bca0fdc17c80a3012a0824108820d1b3e373c7ee85a907ca1bb438b8267089d00c605c8de51bd20be40188de10162334c05b8c391ba600bc0398de3060a09841344073987202dc6e980730172379421682f9014601dc2268719045619dc0528209041a0bea03bc0b71ba6016c02680b91bca10b40518093011e2f241f983fb00ee16e46ef8dcf06ee08d41f885a9028a3b9435c8681102a08ac0a08d5100823654062828a828b0ddc0bc87b91b3d01de1f983fb1fea0ddc6ef40739bd60c8c02d804d0172379421682f90146024c5e4825f04762e5438c87170cee19fc0488903045605146ee8d9518720c146a8802f1bc6031403983fb01ca42c46ef82df08d2061466b40319bd20cb40188de306fa0c3c66980b31ba608ec11a8deb1b9e3fd403b870b04550c3e199867d0e420c3c19143339bd20cb461c80311bc6)) (q (ReplayFast.packedGroup 6 0x8ec22a859b1ebe036426c822d16ba2ca46b381b0845b036426c83a51f7a08b459c423b972622e40c1822d833615920a2c145006601a401882ef1d6e08b47af823b01b229c45b18b3b09a637c211dc14500663d7c116806902ce199401882ef166a2c1c22a88b9088a03540c1813080a7014c3038136845b1dbc2d04211a24206bc1c38c3083af00c418888ac8363166c1f9838d1ebe11541d28e6481230a0409f40339eea00c41888eb70122229c0b381b10ba6173c0d7805903ae136461881ff006627a20ffc19b03fd075e4568a5916ea443c5b8409182ce05140eb859b006211547ba831105de3adc048820d80b208345bb88ad16e22cac1c68445192e304c0798a59050204da106c4d9192e11242218b3083af11547ba8b85165a2dcc02c8445042105162bb81451eea168402c81d7028a3dd42bb8eb70c420ba42e88fb7158e1a1c1798455038e325c62181b7010629620ebc167006215dc2d0876f028a3dd475b806900b20bbc22a820d1306075c108c4d9192d08360cb820d036e1a545e5420d94c2199452c4201832e0a9436786b303c607940db826714c105162bb85a108d21dbc01885770c7616841888eb70c421e842b485c905ca1d347a490111d323a841b8411381fa2f52081cce302050236310912080d300c41888200809300c418880688063388404680311d6e012432c89b0809308344118eb7009102367108031041a208c75b89af0093051401a4031809200c417e8d24806308b4089820d0092193c30a882320e63adc04690190062084453084c314a900c62da877f006102360468a61098a299a108c1b705e20002089c23f045a0834024882320e63adc1088a6d14c2044c45a823a847f0e2410680490ac6066c3a386d305fa0a92116c659045908ee1d984c91a6908b61068eb7104602348398eb714c60de4264820d20e63adc531837907660a6c41180890786390a112c83d07320f5c1e88df284233adc411808d041b0844411820d0449084632786150dd2208c1168b63045a084441190731d6e2e147998a70846b2e1c5398b651632117c26082f110dd08b6108882320e63adc32c8b8714e63ccc5b242119c42084210cc26704310846411822c80a70e4444583548093012432786170556208c108842300a6193c30b82ab0401035e49680d716c9014e10880490c9e185c15588230846059c06a8052845b280432c89fe8423193c30a804910461ba41088225973619945d642118c9e185402488230dd2083632c865b173101a603489ee8093208c75b8145006a0122046c1b705e205140004049841a3adc1128049011a035c586408d8422083475b808c844b08441068167117a035402442118c9e185475b86e9041a196c1a240499d6e193c30b82ab00920836327861705563adc4d8861514f6083447e80d714ae1ba4356420d8c9e185c1558eb7136218543fc80d514ad08060b388ac83ff065c4c241b5858a0c5208ad04519562e8a00fc81d009e04540da80f3003d07666b480ef18bd013e02787d703b6075467c41b5822a20c20d4c2f7060628b20c8c1b71489061e17f82ac81db427c0768ff8830b0a045b0418389a622e20bfc795071a0e3c48880d113a105f664b8d8d01de04c20bcc513030105de3078eac81c3052407041178b6a045a0a9c517073d0536309814c803702d400d40c1818e03020a8cfff075d00ee235803a829b18340d44147808220a20a2c77f0dfa0d9a088c665022105062698b5c827f099c0cb8a830c0504de0cd85670fd60a8201ac1b7006904c6691864d1a7104a63268c52823722e41c7857c82232aac32c8aa8820f0e340cd8d3d060d038609a8d7881bf154447040cf8a223a4a060c2c901d102f670f8dbd03b631c2054cc7d18c5029601e8ffe8147197404dcb4d132a065c4fe408b80da086409886a50d8500be01782f7011500be008802e812337441b4408d8cb22952045c011061229f2044c01105fa26c2041c443030d01de0088303145d01ce455800280df034c06889a680d319644f6402f8cb200ba032c4251df9013653d8a730bb229da024c659135d00d617b80008067066449f403183b233fc68b81db17dd00be17b8a7880430c9c84c400198720c6400080cd1bc9000661c8001005e00c404d816d0a7e0c62000c031005e00cc0b580350a5a00bc0108de10856000421e8161187208b40568049080e2efc68483f3002a00fc077844d1bbe354438d836b02f901265e480011db6194c112822a806b00c4017816d0067052c0a6402f80423784215804d000210f45e48135026e34246ca8c39045a02b407780fd1aa2379c0a5802f009200cc6ef836b006a01941da848b01d606b4263848709d5019602e86f90d0608cc65c4035826e00d40a58653081e0194253849b045600f42b88edb1ed9019643a80e6806b052c01a4049829605046f480359e161284064808c80672f24329803f006200ca017c001026e00c45e48653005e377c01f80339e3a106c13e822a805f30e4296802f02fe378a017c001026e2f243298c39015a342409a8d950182049c0108de10856013420685f70106373c11587b71f1e3772010cd09187203bc07e8d511bce052c2528f868003053401780351bbe334c054843d00622f240a5803301d6039c8588d090562009c01080bd018e365409480651bc2013461c822d01fa) (ReplayFast.packedGroup 6 0x1884037900d1eea00c418882ef00fe1524887810306a101fe52f8107165d01be0028f750b3600cc018831105de3adc03f806f048202d45a5407f840e01fa037c031000a19440248f750b3600cc18882ef1d6e02fc037891301aa028205fc0d117f6196455d4081809200147ba859b0066248c02c80d1010102d62698bfa8103166c7ba8bfb09a6402c5a3407f9eea143c28a8455041901be472892111f2244c7698922807b0d9400f4039809e39dc0e381c9022e3d4c00b8e36806f3f3437b84b8802b39dc30585bc800b00cc01883111d6e188401c863b006e02fc00a803d018a3fe4211878b058201a40db80f9044a404474c85fb1d8600144758241046e176415b8e01188a0f5c6fc403d802a00c4188803d00de15cc232867080df00c418880151de602fc75b8ff908460b0403481b701f202d45b784151ed501a603788f701aa237200ac031062201a400a80b309b63acc11e8ff8802b040403480e51d6e02c477b8173002a01fc040821f1125040605f801e81cb01a405f8eb70232007c5df80151ded01a6018836500d101ae16c82c080d301a433d85a080d302fc00f8eb71dee188475b8031062218ec05f806b00d23f340338027002a00a40638c1b10ba153c2d0406982023bdc013802908da01a410288d10582207474c861f037e153c1e883c90f2a1bc4406406b817e18ec01883111d6e01ac7e680e502023bdc31d881d00d2044c468406988da00a400a80691ff1040630e80c706e23a647a440e58662080c197406b8c7600c418880e511a23344079806a81cb11847fc8e87096d02fe01883111d6e39dc30581c70b6a07243bf8017004e00ac04a809f00fe039408b879103be234201bc0390c763adc01b81c70392009c015809f01ca3a6478a408d926a24dc19d894680ff01fc7a98080806f00e431d803300620c4475b8621011a00dc08080bf1de604ec7a484b7018e042209dc46d1d6e3bdc31084b9016214da05fc0bf006104060188365020104661b28030822b11b451441019d6e00c4188863b0c42013c0808ef30c763adc310853705b504260848f488203013c049810101ca11b406381099f021ce2080c04f000612dc30e846101ee045405c81d517e62fd45fd800f17f103de2b9884e806f00dc75b82d31ded00de0198e87011a012c01883110c420d841b281ab009e045411c81d517ca050c01b803d177e073c13c4037a0222fdc5f98003006e03dc7618e9881ef082446a8bf9017208da05fc365009d023601c808d00623adc5f48d1101ee33a41b28ef7009e15cc378408d807218ec0198eb7011a2fa468880bf01ee33a40a582db0172040205fc63b00620c4475b86211a162fa46888d0f1a1a03dc0078ce900060d9416d8ef70162013c29b85710e71023674c802917d2344407b8ef719d101a66b9856b090900e67ba8069006600c41888eb700b2023408181b71eea00c475b8361021239dc30581c70b6a07243bf83c30656009c0ba8095013e049407481ab18222c042838f6b0232323460a81d9034a30c460f83b1017e017c10580390cda07aa08ccf7501e624f441882bd1802300c1058c13063604ec4ad4109988603cc4e48c04820726a406888f8811b3dd403480331d6e023402c8bfb09b229640db83bd17d10236034803106223adc04689a9036e3dd402c836117d22fc473b860b13de0cac4db408d9eea0164034803300620bbc75b808d11f206dc140911d0336065c49188d70ba202865fd84d30d5e244a046cf7500b201a401882ef1d6e02345fd84d3149e18d40db8361030a2fa473b860b15760cac19d8a9a811b3dd402c806900620bbc75b808d014208044a840a18a1e00c41778eb70702297c08182a50d9e1d0c84080a08207143c75b819b0143060452d408d8062143c7ba805900d20bbc0db82810fd24474367819b0e9e02341c0818116fe389c5c0408d85023dd402c81b7223a065c28781ff13163dac0dd85c9131101a67ba803300620c441778eb7124a27ac52e87e901a20164368867300d227945b9850f1eea00c418889eb0066249475b8a5d011a2cb40838b7d05de016403480d10c420774241848917f6374426c82bd0ade2dcc7448bf8811b00c4177831100663adc52e8f7500b201a44f589250fd21b3c3a1851500620c444f590fb07120e745658b7d2122261a034c9eb124a1fa4368867301a23dd45a484d3021100ce018803300d205141b08eb7006218ec73a8119114e060c2cd8311011a040c1b2815d02c6059c45980a1004e00542368153040a0eac3fb88911d22056452840a18c76166c73a862101ca028400b829908d22362050c02d035e02840de801e83e3196404d41198b363d7c1d2803106223adc310836502ce115408c8ef7023a1ce42c18585103a0564027816501aa03f40cd85c3185d046622380311d6e0d84081816302ba0d9408c863b0b360c443108469096e187c3d0874d0b12164456885d501421e3475081f1053108466198c2f0bf230920d8c1af003d04663108eb70062155408e83610206058c0ae83650622046208ecef7018e216208cc9e10aaa18ec310811d0a1a1e842348f47023204e425b85f70b22097208ec13508d2313c5a2811d096e187c14c84f9095a171a0c1c1670b3600c418881b10c423bc406c80590306084489081af1322065c61841b181b2166c01882ef1ebe)))) (q (q (ReplayFast.packedGroup 6 0x22b402e805b0d7e1b8c3528fe50cb21e8a021c00f0092010c456889b11721fbc4d586bf09c20cec36f88770db200fc39340498e1e0124027878500220174030805f0d7e0c8437081950e221d5c7ed806b1fe63f6442d8873014e2292035c19510ce214c05386471139013e030805f115a226c44686bf117e3fca024c01100ba017c02188ad11720c84284819707021eba021c6650e1d0106467865b112900fe17b82fd002226bc32c8088807b3acc01cc7cd116d00c65cc81b714cd00667848230802f0c34279401583a23712007c0150c7200e42c285911d6e00c427390e70082003c22a859b20160e94002848b0d0e0bbc310815901b20594040817d06c20d942e181ab1d4600641c88017005633cc13f4019874a3bec00c8ea28073005402080310b360c443108043035e00e411387a104f100e6018800509163adc18880150b36010c39c80e90082003c22a900b074a1a1c01c8c150d162fec06e8a4101aa269200ad00b001e0014018831105de3adc456803d11721ed406a87230daa005451a8049160d00f60188311000a003c80588ad007e3adc0028041001e402c22a848b0d0e00f451c8dc314e100f6020900b000a3adc33280d914aa292c04183a0807300c41b28ba28033067c32d84f0801f003c2879008801f059c002848b1d6e2724020800500620c4475b800f0b360e9400c82c100d205fc26486c480333adc0188311000a0104007859b05de006406c816500fe268c35b89c480330054002400f800a122c1e180310622001475b800f084600544e58af51e6628e200ac05909922fea007c00f02d2010422c400f80620c4402080051d6e003c00a815905820d9413c8039080d00561d38fd1038e02cc15f8018801f010475b800f074e071c0188041057e00f2007c0310622001475b800f02b200f41b0836521ce005408b81ab03be013c046400f80620c440028eb70b6a0564007822106ca28cc261806e809f25bc799894c801f01a421181b701ba356c6ab8d551982003c6ac404380623adc002848b139200f2020c06b038600c418880431d6e0014245806b13920d9402780710142010415389a28083037443280411a8d02864a98865108e24ea048c8d103321e52035c0310622010c456404f80620c44021821b1159010e0278511159602d4050804f00e23adc0188005091614444e4862100d60244329836106ca05847ab8411080a00648738043052e2f12048ce9100d702d40508091009e01c475b8031000a122c28889c90622151428d9013017601ac40540bb8336036c4a98495045102d601880050916013c0388eb713921db401e40a182ce013a048c1c3009d01c60188311038606ba027c1cf009e402c002848b00620c4475b868700e2046404880a11a0a108c16083b307863722050c19711a234740ed8bfa8123166c04880db12a6041488b40919a0a36cc4688267048101c60188311035e173c1b28005091600c41888ec3035e166c1e28eb70b6a3f5c0748621028e01c2040cdd10182187a038c68700de056447a8b6a80df0b045d18bfa809f073c018831120161dbc17780050c421bec2ca81af0916013c3438d04809f065c0cd911712ba12fc4be4049850218dc2f2403f9e6622e2019c0dd12a500160198049000a00fa020c0d904ce24ea01fc1d70f9a00c418884db00620c4401f805903ae1f345fd84d3109900fe01883110bf900160248005006600fc02780410c72118425b85910b3600c431080ed00790106020859b02ca01645fd814109a619645af404f8082166c01883111d6e188403780710102144456581af06ca04742c2804e81033adc01883110c7201042cd862106ca3bdc580846d0e7221ec02740718b3605941d286390b361884038811d0b060b6a038c4af1f460454173873908b2161405d804e80df166c7fb850f068d010631c859b1d6e00c473a83110c421e5484f8ff908c20ea48748f490082024201fc005009200cc03786390b363adc0188e75062201c404080a105de01a401f8bc70e72066c1b08ef7016a42f46398c0f0d620aec0f140b580620c4431c859b1d6e01c404080a105de01a4140813f11a20b040bf838f00623adc31c80710102166c05085d3112622e201fc0310622066c1778eb700d20a0409f88d1058218846188365007e30ac1e980b5017230ba01fc3a5075600fc12840b587a608dc617406f806600140248031033601c4188859b17ce06bc0e7807100623adc31c859b0102028473a819b17ce2f1c5f98bfb00de0f4c7a28bf88143066c17784611cea427c7fc87cd090a0e2487484550082159c7a48c2f0e8e162435a8c330bf20792040c0710b36402c0188311048202042c983a517e50206040803105de03641888241033642843498eb70c420e3c52a89e5221e09bc5b38511201a43b2040c03101b20c44120803105de35ec0cd8621054a1b3c36887430e561ecc73d811a80e301c475b80310c72166c31080590102118484f8ff901da43a47a480918b22160c08e803c810300c418882ef1d6e1884160807f0c0a1ca40cd82ef05421b3c3a185b10be6133c32c8b0f163a14447ad407f833601bc2b381370e8a181c140872b08f228ca037c659033d01267ba805900920204002859b006600c418882ef1d6e01bc0d7819b17ce034408189270122235a037c06f15963adc01980490102) (q (ReplayFast.packedGroup 6 0x7bc0658263184d032e4a0823f0d2206b205bc005001e11fc2cd806f004a193423e8093027242c47b781b303de42c401f859b115a02dc6058c67184e032c2488ff118dd032e76a8225047e2cc205bc0bf1ce5024e20581350a05023e007806f0c9a02dc0498095011e047c2af40b7804a003c326803f00de00146bf80b700723d741df837f04c102de065800f0c9a01bc31c859b004a11fc23e8125021e0c940848559036602dc1154125837a0b5409740cb804a01bc01f800f0c9a166c0ce847d0126049439c81bb021e032c79681bd045506ee04a808f023d04960498095011e043c08f8124821f00140878372833b001401c83bf0a121d7201cc039013b027463280bf1c69027604e80c118cd00b6237802c832b152411a4143828605760c085a682872b8400188b6826704cc102403d9b6208ec61240399c7231ac1298e40800b00f401c850f09c20014408410b85060a7419086cf02161b042318509042e140c03683ed041904ce32d8202825b118c08a86410aaa14242e4841d02860fbc67b41278952125c0ac411f82ba340206dc9bf116d01ce08f850d0a01013e02780728113209419d8659050a3b0410990751795013e13481708007000c0b381708007000c41c80d103f6141c08085c9004a00bc0444003805e034400190d1173e042c027808b104a065c760408b81b6083c0f487d904ce022a06dc2a50da209a421d404fa042079c06881c3010a06542a485a9077607940ce80da800700bc06880030386013c044c315035e022467f404f800642a40e1808501a24294085812d0d461cec3cc8ec0800709a40998825024e03440278002826700bc06881ff0fa21b443528269026506760ce8803037509a6760806d01fd07fe0f6865903fd098e05f8db681a30344012816709b507f60118e8b00b231c20f9c46909f907ae02c8c2681a3059c012806f03fa19640f980d103d5098628484fc84b319740d441559d2e116a09ec3ed0a1604f428184fd004e055204ec3c7013909561e6809c84a70f2c04e425187a2027202bc0570139093e1eb809c848f134c04e423f8892027211ec3c9013908ee1ec809c8473132404e4237876602720c2c4cd0139044e0898184846b01dc1a8422f80ee0962116c077057100162458004815301dc05440bd80ee02f20bfc29302fd08a603b8684844f01dc2954195832a433c044422588860272111c20103e6014c4604085810a1a6a109c085042501ce042807281ff021407f4221810a17fa10dc085164507f604281fc843302144624215810a2e2a107c08513b108360428b3e841702144974207810a2672102c0851741080e0428bb4840302145a141ff810a29f20fcc085156507ce0428a0a83db021453c41eb810a24ca0f4c08512890796042899d1336176c4d040db810a282c06d87d883c70a3c08441638a22058a0f0d0e7038e1bf414a41dd83ba265c135896883bb09941338ad883b3099451641d792aa09ac4a540f98b9a15540f990b50bd20972042c5810bda0c2404e83dd010a03e20d9cbdd036507468928418839f0ac407d8a9883970e2c04e41c58a2204020dec5850b1e042202cc059013906ee0ce82a4835b26444a1890512bd05660ac809c83532b3432c8ace823b282408e40f7941203da0cfca092045063e50483c0830b28240f44183941207820bfca09038905f650481ac82eb282411141739412063a0b4ca091efd00ee504803a82cb282474e416394123d6a0b0ca0920b5054e5048556828b28244384143941217120a0ca090b3904fe5048e92827728247da41379412109a097ca09220d04ae504912082532824790411b94121d9a08cca09158d04565048760822728248274111941214d2084ca090c3d041e477890101aa237a082c00f1021040e50486fa8203282432940a79412190c424861e810b021478385811412143c3be40858cc617047838085014e0c241ee845081f3191417a849281db00fc04e80590626302a072c3c5116a2f0206dc5db1405036626c809c803b282400e4007802e001a06bc4450139033e1c7809c818f282406740c587a60272060c3d5013902fe1e7809c8113022412940bb81aa1fb204ec0d914a22834117800f04f6036432c81f909c613947ba80bb013a2a5c4e78d9715f502ee506822f001e138c7ba84e504f6036432c8afb069e0de205acea70d7a1102030ccd500c2203c66c40b395be28ac19d8a8c814b07b422b40a180ee2f5c0f1408d81ae08d2044c6570135010602081ca810f267c133826b12d9005e00b8eb880a70e440cd805300ef0bdc03b40838dca2b8a017c309005d01de01f802500ee004432c81a88103051c50e82be80ef00fc012807680ff065c10c40718c9a3232037c4e5001d01ae0948c5e80c3335421c820f1b55017e0a58cf480bb0b2402dc0c71ded013e052808680930b1c6ae40418082195c32f88c880830124020875b1191012632e8041103e01043ad4043a15e39a410240418082010c0128621042a3752021c8cf0cb2230a020c0410086009404e800f097a188402e805b007e012410a8f6b0f42142c027805f01a604ac35186cd0d2e435c23b8607053e1f1c1c587c880bf018402d87890f1e1e4c06a8443071611ec6a683fc809f017402d88ad0fde04bc3ce4049804a22e410a91028087009438781110e1e188402182150f42) (ReplayFast.packedGroup 6 0x3fe0b8813481d317ac86e80ff16b102fe0e780bf116a03a472141cf839e031411d8c64839f38ec0608c6c817f095405f8c6c837f06fc633824f1c6906fe11e825118c906f6062823b04aa31947438c6681f708940e780fb1499061610281e5030a207200ac81d002a031411d8c2b18ae073461d401581ca01bc2398014812706f4049881c837b0b0c0df82510a6504de16381bc824f1874093813682d7079406781ee80a7014c0374015990200546fa4053819e072c0b5400f801e014a042c00f01090226007808881bf003c06f41d7801e075a0e8c00f03a1077600781dc839f003c0e740ed801e03b2059c00f016501ae00785f0800701ac001407180e2000a041c00f0105085e0078f928243003c0904097801e025a10ac00f0c51021e007808681c3003c0704123801e048a109c00f05ad03d600780f4841f003c7874189801e06220adc15b0005083673780028417003c1384207801e1a82102c00f05a1080e00782b281f7003c07d4201801e3b320ffc00f05b907ee2ad800283f3003c45841ef801e201a0f6c00f143107a6007895883cf003c12141e5801e09ca0edc7c3000507660078e9683a7003c36541c3801e25aa0ddc00f108106d6815800283671d8c00141a993ee000a0cec00f1df906667058002832b41cc001418f801e3eaa0c6c4e300050606324800282ef18f400141718c72000a0b7c00f035105b60078ac082d7003c5614167801e0d5a0b1c00f06a505760078ad482af003c0b54155801e26f20a5c00f138105260078a2c8287003c13a413f801e0c4a09ec64d000504d632780028267003c5174131801e2b6a097c4e5000504b60078a8e81cb000c04582ef02620394699825117f1047e2b98f7881cb000c08f808b0c9a03941778131024b091c037411f823e04940028fd2824b000c2c88d0f0b36047c5fc8375178e427208fc00301160bbc0988d2f049e2fe2071c003001e166c0714065801e0192087c003021e022a088c00f120d043e3268c96821700d401f40ff831a068a064c41b0251022e04581ee8137091c45c408b800600d401f809b1c160014045409b801e000c01a803f029631ac85880e71a46032407e8e49013613940b785171925026e274853b0a7e13fa01ec00f035e026c0438275007a03fa003c00700690416001800f08c61ba440840ff801e06bc04d808704ea36ca07bc8b9019e22e445685af048e2ef2077c24718f103a611d8c6681cb013c00280e481b308e406c8b7a81b7003c40840d1801e20b2065c00f04b102ee007816e812709540df408f8006003c271863b0a0e11a42938bba80df003c42a40258336033c05d400f8006003c326802500ab01dc0374025804a015406885ae811716bc691406f80b22fba02ac003001e01bc02a847f0b5a0402037c00300aa003c3268025000a00fc03783c3007101be001805500de168439684548103009401b8352809b06dc0264035804a00d203fc59b0005014e517826b14f500d6408800300a6009400b807f1c1600dc15980770472016463684e504e600d440380cf0102319201ac00300a6005c012803700b201dc03f81a70b3609d44ac85b51432314c01a808584ce0762029c025002e014c854835280a7005c0018e0b00a60aaa03fc0031d36009400b80850c72166c32784e500fe09cc403807700b2033c6138c6503320e9450e8958811301dc113803b0b22092c77d8fab224e00e2042c003002e009474d8e0b00fe17c403b80590786319a03fc003004a005c74d83531c160aa4029c28d01d203c201dc07718c636d40ed8e14806f000c1af8289004a005c0ab8fff00060a2485480070c96001407b8053006e0564234803b02ca40b201bc0030ca20a2485480070c9600ec012801700fe14440aa84d7006e11a40c7407f88aa04445a24053800642a414480070c9604042b885a1088e11a4084404f8a1e0414001402fa026000e570804f116e143c0ae88b70006013c23185a5004a00bc029883900fe045410c87d9010a391c65740538b4a1554017808f009e118c45b80d1004a01fc00886410212081c10c87d903f20f7c096813d080e082c0cb81af00a6022c0858ccd063606d4667407f805e0094047804f000a080c10a81f9011207b2017c025104a169404988390aaa023c0278463116e03441ef813d005e3b040b8807f01fd024e012808f0b523b040498220811f013c45b850f01a2009441283010302023a042c085045e07e2036cc6d1c76094c7214053840e0834036820a809f13cc41288b7009e196457080d100a608040e18163011f02140ca883880a700bc02780531d82036c0b88ae101a201fe0cb8ea500fd014e027865915c2034414d80c70446074c042404f8266013c0e1804f09e6144457088cd00a6023c0fc813f0005023e10a87d90426365a029cae102ce13cc3ec88cd0a22050c0fc8283010a082c29380c7019e023c10d84bd0d4d013e570802500a622dc0e98ae1116e059c203804e80a72b8445b820d01a202144668053004a1f62049c839045a2092047c46909fe13f47e584b280ab01bc43e8509004a003c047864d007e00e42c8800500aa05dc243408f811e003c037847f08fa024c0b68f4f029213fa049c0051fa6024a05bcc271a9203bc67f4093800a003c23f859b00de009401f864d08fa024c09c90b1071202dc5658103035e))) (q (q (ReplayFast.packedGroup 6 0x840d7814302ee1874005803d003e06ac17681b90b1616440088389005a02d46538059035a0844019895c805b00040a08048803f0004010801700fe06bc0a1801e80170004010801700fe06bc0a1800b003f0b2c00f400b804e21f40af80b90036005c03f8021035e050c0bb81ab05da07040288cb700163aac653820a8053000409b80210286005c03f81b0803701fc00b8021004e06bc0a1802d003604a420b8028803702c407080bb02ae14440a78b8f00361402016c0b101920112013c021004e00b423187f8805b01fc1d28021002e06bc0a18f45005300442c8801e804f01fc0a180bb1e8a00bc01340218052008405d802f00fe00a40108f4500ca009e1d280110b2201bc1d28017048e0164013803f190500a609585d3038a02ea010c00101b600bc2898169041201fc2bb8177074a00a402d8035051e046409b811505da05d4092802d0042087c09c402d85620164016403581b600bc03f83a500b600a40b48209007200ec01a858300a9016e2c480559e8a004201dc137000100d60d48ad1006900e60ff87e10232087400f403580b215dc1588125005b069443580a5188500a606d8513005204e427b86a88053036c08c807f002e07440cf8079043e064c238802c804f2fec8208d1c804b04f400040238386006610484db0032050c132805917d9006605d84db0032065c03b82a50da21cac037808f110205ba00cc11102950046000813d02b1003e20481008003006406d80230b4200440078625000100460cc8758801f008c02a80db004e027c107805b00c6080401280230002036c0ad800f002200d403080db0046009401c803b040e00a2031c00102b6004401a81af016e057c048405b800205dc1364027804a036c000802300aa056c0088035004e018c01c80c7016e007404840398002056c0078011074a016a013c02501b6000401185a102ee0624084802703820b54031819d0071018e007800102b6004401a80619ef2016a01cc001002200ec01c806700c611d4030820a8073036c65b802980aa000406d815b006a23c4083833700d5009e00081a905c6096c0b3402581b6000401185a1033205dc01a85910b06162401281e303661194115820f1d9e0514171402381b6066403f83c301b601fc000801100aa056c01a80290ae615bc0138179004607f411580e90179009e00080db005215bc2b98019004e01fc02a815b002200d40a1822b01d2068c05e82af01aa016426e808718a500a6000801100b6003a013c07f0002066430c814d21621d7c2a3401981b606640078029007201fc1e28027003203340454027804e00040bb811b211e05fa01cc00100220a4c0ad80350b421ce40618069004a08ac0da8165049a063c01c40698002056c00780c30b4200442c8805b819a00e201fc0cf03962752019c33703cd0096000800f02fa126c2d140018002003c01a8025000a1294019803f00b600e40618ef680b7003c012818d10f900ce012800f031a21f4000800f004a129401a803f007215ac02d8160804b27240004019806a00fc2d0856b01390006000807f0066048c034808b006600d401288ad042a01b4039801900b2302c629816d01ae299c5c980dd05022ddc00280f680e700d410a81af128207aa00cc5d300fa02ac3cb8ca300321ce466b4069806621f2015c1af1ef21e5a012c669004a00aa018c26703ad009601a802500de00140b7803f01ba0164605402580d2000400784bd006201fc012815c806300cc11f887d011500ae3328148800300cc015810b08aa022c01880010dfa1dfc2da81e1007603ec102402b80da00cc081806d0a3200cc085816300e639dc3bf81c90b6a071c15a8095007600ac22d8e9903d200e4030841b020101ce085812b0002058c00784bd006a050c054822b03da07a42d08ec30ae606dc74c8085000638641298e16806300c4039823f03222cd2039cb3b036e292a018c22501ae00c2036c033017501a601a88a8806701540078035025e00cc034803301e2076410b406991e201a419c806b81be034c0374033806601ac08c800f025e15bc00e83a480d700cc0078035007e066403680391eba14ec0394033801e150c0b1800f006a00fc0978199011a047c035807f01120e94101820701da00cc05b406b82c6066445a805918ce01ac631408d801e022c01a803f013a06640c0818280db150c007c0db011a14f4036814301fe02fc065800f046e0772065c10b022e3872007c00f032a032a05fc06d0286042c07f8195078602fc0908e18817f042c04680ff032a0f0c7228e43026a1854106848d1ade150481384fe811b03fc0458077011901b601a803f01fe023404580db00da031c7cd406d81fe02340458195078601b406d85a102f2104c2b985ad046102360ca80be80db06fc036400f832a00d40e980d9001e036c106813502e21dfc0a18e8b0b420f0c0bc87ff1402041404640d9801e0364098808b1f36084c0e24131832a03fc01a81d3017d03660ca80d8801f03fc007411784a2314a007c00f0262199c5d6400f801e073c12b820d022e00d40e98e151c3a071c0c5802b20e2065419583c521ca2f3c1014117841a071c2da8087022e00d40e985a101b606840bc8229037a104c04541cf839e003e534803503a600040db800f18a603f468b400f841a003a0e7c20d039105b659b826b02d9) (ReplayFast.packedGroup 5 0x56000813d08ca04fc12083bf058a144c08986a880270044004823b01fa0392008c001001a04f4004807f00160e940ac8591190637dc00881d51c550046000800b00fe0e9402d800d027a39ac00481590b2237dc1228e65190602b4023842f0aee097c0a18e8d012e1ea4707820901f2394c0bd8ad11cc62f342d586bb014a19bc375833d0bcd0036000813d001201fc00583a502b2164402d8013001a00440608c5f1886327c0a18e8d012e1ea4124820901f23144568817b192a18ac8638bcc802300340048059021d003600480c501ca11cc037400b80160034003808f0175003e09f8000801b00040058105027a019400c800d018e002c05d400d91a20042005c0010016003401b813e801b0004082807f002a030c0058ef70256051c0a1813d027e003404081db02a2010c2c8858904ba32dc0c281aa801b000409f8187000d002e0008105002a04ac0a38143001204f4006800b059e024a006c015020a04ac06481470a3200242c48375077e003c006801b02060a3c08981fa8037050c0b9801b03e5003e28c800f0029006e257801a802b00040958143020a002403f813d02b2164400e80170056005200ec001027a00240ac801d0b063bfc0958143023a04fc01b80812156172c00f80210162010c3fb815f01b5008628c8138803f000409e800902e2038420f84fb09f212d200ec001000e04fc000813d001205641df813b001500260008009027a21f45d380011e8a002409e804f005100260048f448027014c13585931672072c5ae400990fa002450e812b00410026000905700fe04f401180090026005c01b808102d6388c1278c54802706bc0098db3049e3092009c0a303cd0026000802320ae01fc01381af002600240f386670d222642004c0b9001200a46d64013800201fc0118027035e415c00e80131b5900760f883868027000403f801f1e7a004c2c480b9067e003482b887d027a04fc010815f003a05cc3fb82cd0015009e0009057003e3a442c1807f027a005c003811d21aa0ab403a8d1918ae03f4715402380023a4400f858900fe04f4071806f010e033c01181af00ea005c04082471b4d008e00090570b22000409e82471039007e0008e9100fe04f40b8802305b612e44438017059e0b2400f8021133204ac3c1805f0bde06bc0c9809902a601ec013402988220402013c06f048e33440e140238002001c43e802102be04fc748813d10ea039c0054021800221f4288813f1d2204f40fc800a803f0504000813d0172002443e8e9103f2002c09f401b83be070a005c0170042402c0058022802301645fd8bed048e03d2005c02900ee006c013801700fe)) (q (ReplayFast.packedGroup 4 0x16847e4871320e2404402c82470472003403780050241003645d8c368017005401285770bae168402c8fc90e2641c48088c430af60032000c059002e03442eb80150bba009431785770cba002c0cd815d0e26153c808801b02de11a4000401b846e08e4646400b8bae006c09680250aee002c05086c90af215ec44c845d003a0574389854f20220004646823902dd00765dc800a803707d42e680170a4a29bc1a681f7033a337a00ac5df0375003e2ee865d001e001c002806f0562020401b808300270164123802518f1003e32e800f0bba0552008c05901dd003e14d82b1001d00060538000800701dc001400d80e20002005c0771ddd00262d08001027a402c000800b001201fc09e8577074a016c0ac85910b06003400880150026006c0a18e8d012e1ea4124820f041208cc07c8ad1003a31cc6258979014a0ac415d8c0f023a03aa00ec04b0476399c7288e0d1cc205ec5e685ab086a1aec05286eb00ae179c19e866e8037315c11d8e28802b37d411d8c3a80270034004807f00160e9402d80131902321c05785f9039a30ac5f9801b002a31ca00dc00100fe002c1d28009001a016c643804b002204f40ac81710aee0104642812702ca01740798c0e802b000403f800b074a00345f98009002204f40ac8019002a026a00cc0170101) (ReplayFast.packedGroup 3 0x3c00b8037000a00940058015048e0164004807f002207b4135800d0006050c3bf8001034e001c0268c428023003c0028017006e002c02c8015048e009403f81ed00221bbc62181b702660004001825f0062069c40e4011801e005c005803703da001402c8015048e00942f580b30bb2327a005c00f00320094008800a800b002c0078019006e005c0028012802b04140f2400f801e0414092400f804a034402c8bfb01aa002a001c24700b2000c7458c9e800f001c012810d1d0e0bfc8004005800a0d6c7f5400d80b2000a005c10500dd001604181488003000400785dd0cba0522000c0150002002c2bb85d70286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25003 : (runProg 6 (evenMask 217) (s25003,get4 s25003 0) p25003).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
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
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h20 h64 h68 h74 h76 h80 h84 h94 h100 h103 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s25003 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4368 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1072,(R Z5411 u127 127),Z1072,Z1072⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6748 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z7629,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z295,Z4616,Z295,Z295⟩,⟨(R u57 Z1239 57),Z5510,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2183,(R Z6858 u68 68),Z2183,Z2183⟩,Z3384⟩,⟨⟨(R u12 Z566 12),Z4969,(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u12 Z1410 12),(R Z5678 u100 100),(R u12 Z1410 12),(R u12 Z1410 12)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z7088 u74 74),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3658⟩,⟨⟨(R u65 Z840 65),(R Z5276 u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1701 65),(R Z5804 u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2640 116),Z7267,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4464,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z5433,Z1114,Z1114⟩,⟨Z1973,(R Z6793 u68 68),Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7698,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4684 u120 120),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1312 u58 58),(R Z5550 u127 127),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2222,(R Z6884 u74 74),Z2222,Z2222⟩,Z3449⟩,⟨⟨Z637,Z5022,Z637,Z637⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5706 u100 100) u120 120) u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2418,(R Z7130 u74 74),Z2418,Z2418⟩,Z3696⟩,⟨⟨Z897,(R Z5312 u127 127),Z897,Z897⟩,⟨Z1757,(R Z5850 u120 120),Z1757,Z1757⟩,⟨(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),Z7494,(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2715 u84 84) u100 100) 116) u120 120)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4507 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2036,(R Z6813 u68 68),Z2036,Z2036⟩,⟨(R u121 Z3059 121),Z7749,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4722 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1364,Z5601,Z1364,Z1364⟩,⟨Z2244,Z6904,Z2244,Z2244⟩,Z3531⟩,⟨⟨(R u7 Z720 7),Z5201,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1579,(R (R Z5751 u120 120) u127 127),Z1579,Z1579⟩,⟨(R u80 Z2495 80),Z7178,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3778⟩,⟨⟨Z961,(R Z5351 u127 127),Z961,Z961⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6030 u74 74),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2767 u125 125),Z7538,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4562,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1183 20),(R Z5478 u120 120),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u121 Z2112 121),(R Z6838 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7803,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z535,Z4939,Z535,Z535⟩,⟨Z1387,(R Z5650 u120 120),Z1387,Z1387⟩,⟨Z2271,Z6996,Z2271,Z2271⟩,Z3594⟩,⟨⟨(R u80 Z794 80),(R Z5234 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1638 80),Z5779,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7228,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R (R u20 Z992 20) u52 52),Z5378,(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1871,(R Z6726 u68 68),Z1871,Z1871⟩,⟨Z2848,Z7590,Z2848,Z2848⟩,(R Z4311 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4388,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,(R (R Z5416 u120 120) u127 127),Z1076,Z1076⟩,⟨Z1956,(R Z6753 u68 68),Z1956,Z1956⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7651,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4652,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1268 121),Z5515,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2188 u74 74),(R Z6863 u68 68),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3390⟩,⟨⟨(R (R u12 Z572 12) u16 16),(R Z4992 u100 100),(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R Z5689 u100 100),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z7097 u74 74),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3668⟩,⟨⟨(R u65 Z849 65),Z5281,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5811 u120 120),Z1712,Z1712⟩,⟨(R u116 Z2645 116),Z7275,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4471 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1123 u94 94),Z5438,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1981 7),(R Z6797 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7707,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4699 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1336 u94 94),(R Z5569 u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2226,(R Z6889 u74 74),Z2226,Z2226⟩,Z3501⟩,⟨⟨Z657,Z5040,Z657,Z657⟩,⟨Z1490,(R Z5714 u120 120),Z1490,Z1490⟩,⟨(R u109 Z2440 109),(R Z7144 u74 74),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3712⟩,⟨⟨Z909,Z5318,Z909,Z909⟩,⟨(R Z1761 u100 100),(R (R Z5861 u120 120) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2719,Z7508,Z2719,Z2719⟩,Z4211⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4515,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),Z5459,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2047,(R Z6819 u68 68),Z2047,Z2047⟩,⟨(R u116 Z3105 116),Z7759,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4727 u120 120) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,(R Z5614 u120 120),Z1370,Z1370⟩,⟨(R u12 Z2251 12),Z6911,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3563⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z5208,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1584,Z5756,Z1584,Z1584⟩,⟨(R u57 Z2512 57),Z7205,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3784⟩,⟨⟨(R Z968 u84 84),(R Z5357 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1820,Z6410,Z1820,Z1820⟩,⟨(R u126 Z2803 126),Z7548,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4271⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4578 u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,Z5492,Z1197,Z1197⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z6842 u68 68),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u64 (R u62 Z3280 62) 64),Z7812,(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨(R Z543 u76 76),Z4947,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1391,(R Z5656 u100 100),Z1391,Z1391⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z7040 u74 74),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3611⟩,⟨⟨(R u80 Z804 80),Z5242,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1659,(R Z5785 u127 127),Z1659,Z1659⟩,⟨(R u116 Z2587 116),Z7244,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3833⟩,⟨⟨Z1032,Z5384,Z1032,Z1032⟩,⟨(R u109 Z1902 109),(R (R Z6735 u68 68) u74 74),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2864,Z7594,Z2864,Z2864⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4412 u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1088,Z5421,Z1088,Z1088⟩,⟨Z1962,(R Z6757 u68 68),Z1962,Z1962⟩,⟨(R u121 Z2953 121),Z7668,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4663 u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z5521 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2207,(R Z6868 u68 68),Z2207,Z2207⟩,Z3430⟩,⟨⟨(R Z623 u45 45),Z5002,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1433,(R (R Z5695 u100 100) u120 120),Z1433,Z1433⟩,⟨(R u126 Z2388 126),(R Z7103 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3675⟩,⟨⟨(R u65 Z856 65),(R Z5300 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5839,Z1729,Z1729⟩,⟨(R u116 Z2649 116),Z7287,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4076 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4486 u100 100),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1128 u94 94),(R Z5443 u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1990 7),(R Z6802 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),Z7723,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4707 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,(R Z5580 u127 127),Z1341,Z1341⟩,⟨Z2236,(R Z6893 u74 74),Z2236,Z2236⟩,Z3509⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5055 u120 120) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5722 u120 120),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2476 u16 16) u46 46),(R Z7148 u74 74),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,Z3752⟩,⟨⟨(R Z913 u84 84),(R Z5326 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1768,(R (R Z5870 u120 120) u127 127),Z1768,Z1768⟩,⟨(R (R Z2743 u54 54) u61 61),Z7517,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4230⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1167 71),Z5467,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2054,(R Z6825 u68 68),Z2054,Z2054⟩,⟨(R u126 Z3207 126),Z7771,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u12 Z452 12),Z4921,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1376,(R Z5635 u120 120),Z1376,Z1376⟩,⟨Z2256,Z6955,Z2256,Z2256⟩,Z3569⟩,⟨⟨(R u71 Z742 71),Z5213,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1600,Z5768,Z1600,Z1600⟩,⟨(R u121 Z2541 121),Z7217,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨(R u20 Z973 20),Z5363,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1827,(R Z6717 u68 68),Z1827,Z1827⟩,⟨(R u126 Z2816 126),Z7577,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4280⟩⟩,⟨⟨⟨Z269,(R Z4586 u127 127),Z269,Z269⟩,⟨Z1222,(R Z5500 u120 120),Z1222,Z1222⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6847 u68 68),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3328,Z7826,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z549 12),(R Z4951 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u20 Z1396 20),(R Z5663 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7044 u74 74),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3633⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5255 u100 100) u120 120),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u1 Z1674 1),Z5796,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2599 116),Z7252,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3859⟩,⟨⟨Z1050,Z5397,Z1050,Z1050⟩,⟨(R Z1920 u103 103),(R (R Z6739 u68 68) u74 74),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R (R Z2876 u103 103) u120 120) u127 127),Z7604,(R (R (R Z2876 u103 103) u120 120) u127 127),(R (R (R Z2876 u103 103) u120 120) u127 127)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5426,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1968,(R Z6763 u68 68),Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z7690,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4670 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1282,(R Z5541 u127 127),Z1282,Z1282⟩,⟨Z2217,(R Z6875 u68 68),Z2217,Z2217⟩,Z3439⟩,⟨⟨(R u109 Z629 109),Z5017,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1447,(R (R Z5701 u100 100) u127 127),Z1447,Z1447⟩,⟨(R u126 Z2394 126),(R Z7120 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3690⟩,⟨⟨(R u20 Z877 20),(R Z5307 u120 120),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1744,(R Z5844 u120 120),Z1744,Z1744⟩,⟨Z2665,Z7372,Z2665,Z2665⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4499 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1137 7),(R Z5449 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z6808 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7743,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4715,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1355,(R Z5588 u100 100),Z1355,Z1355⟩,⟨Z2240,(R Z6897 u74 74),Z2240,Z2240⟩,Z3524⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5195,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1560,(R Z5740 u120 120),Z1560,Z1560⟩,⟨Z2485,(R Z7163 u74 74),Z2485,Z2485⟩,Z3760⟩,⟨⟨Z943,Z5345,Z943,Z943⟩,⟨Z1790,(R Z5962 u68 68),Z1790,Z1790⟩,⟨Z2757,Z7527,Z2757,Z2757⟩,Z4247⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z4547,(R u20 (R u12 Z161 12) 20),(R u20 (R u12 Z161 12) 20)⟩,⟨(R u71 Z1174 71),Z5474,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),(R Z6832 u68 68),(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,⟨(R u64 (R u62 Z3266 62) 64),Z7787,(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z493,Z4931,Z493,Z493⟩,⟨Z1381,(R Z5644 u120 120),Z1381,Z1381⟩,⟨(R u12 Z2260 12),Z6982,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3575⟩,⟨⟨(R u71 Z749 71),Z5222,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1604 u127 127),Z5772,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2548 121),Z7222,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3808⟩,⟨⟨(R u20 Z981 20),Z5371,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1836,(R Z6721 u68 68),Z1836,Z1836⟩,⟨Z2826,Z7584,Z2826,Z2826⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨Z290,Z4598,Z290,Z290⟩,⟨(R Z1232 u120 120),(R Z5506 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6852 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3375⟩,⟨⟨(R u12 Z556 12),Z4957,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u20 Z1403 20),(R Z5670 u100 100),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u109 Z2336 109),(R Z7082 u74 74),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3645⟩,⟨⟨(R u1 Z817 1),Z5268,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1694 65),Z5800,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z7261,Z2626,Z2626⟩,Z3868⟩,⟨⟨Z1060,(R Z5405 u120 120),Z1060,Z1060⟩,⟨Z1931,(R (R Z6743 u68 68) u74 74),Z1931,Z1931⟩,⟨Z2888,Z7611,Z2888,Z2888⟩,(R Z4359 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4376 u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1073,(R Z5412 u120 120),Z1073,Z1073⟩,⟨Z1951,(R Z6750 u68 68),Z1951,Z1951⟩,⟨(R u57 Z2945 57),Z7633,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,(R Z4618 u127 127),Z296,Z296⟩,⟨(R u57 Z1242 57),Z5511,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2185 u74 74),(R Z6859 u68 68),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3385⟩,⟨⟨(R (R u12 Z567 12) u16 16),(R Z4978 u127 127),(R (R u12 Z567 12) u16 16),(R (R u12 Z567 12) u16 16)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R (R Z5679 u100 100) u127 127),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z7090 u74 74),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3661⟩,⟨⟨(R u65 Z843 65),Z5278,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5807,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2642 116),Z7268,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4466 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z5434,Z1115,Z1115⟩,⟨Z1974,(R Z6794 u68 68),Z1974,Z1974⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7701,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5556 u120 120),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2223,(R Z6885 u74 74),Z2223,Z2223⟩,Z3454⟩,⟨⟨(R u109 Z644 109),Z5023,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1484,(R (R Z5707 u100 100) u127 127),Z1484,Z1484⟩,⟨(R Z2423 u45 45),(R Z7132 u74 74),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3707⟩,⟨⟨Z899,(R Z5315 u100 100),Z899,Z899⟩,⟨Z1758,(R (R Z5851 u120 120) u127 127),Z1758,Z1758⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7496,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R Z4508 u100 100),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u7 Z1146 7),Z5455,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2041,(R Z6814 u68 68),Z2041,Z2041⟩,⟨(R u121 Z3060 121),Z7750,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4723 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1365,Z5602,Z1365,Z1365⟩,⟨(R u12 Z2246 12),Z6905,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3533⟩,⟨⟨(R u7 Z722 7),(R Z5205 u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1580,(R Z5752 u127 127),Z1580,Z1580⟩,⟨(R u80 Z2498 80),Z7202,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3780⟩,⟨⟨(R Z964 u84 84),(R Z5352 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z6138 u74 74),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2769 u125 125),Z7539,(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4260⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4563,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z1189 20),(R Z5480 u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6839 u68 68),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7804,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z538,(R Z4940 u100 100),Z538,Z538⟩,⟨Z1388,(R (R Z5651 u120 120) u127 127),Z1388,Z1388⟩,⟨Z2274,Z7018,Z2274,Z2274⟩,Z3595⟩,⟨⟨(R u80 Z798 80),Z5237,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1640 80),(R Z5780 u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7234,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3824⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R Z5379 u120 120),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨(R Z1893 u45 45),(R Z6727 u68 68),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2849,Z7591,Z2849,Z2849⟩,Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4396,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1077,(R Z5417 u127 127),Z1077,Z1077⟩,⟨Z1957,(R Z6754 u68 68),Z1957,Z1957⟩,⟨(R u121 Z2949 121),Z7659,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4654,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1270 121),Z5516,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,(R Z6864 u68 68),Z2189,Z2189⟩,Z3425⟩,⟨⟨Z599,(R (R Z4999 u100 100) u120 120),Z599,Z599⟩,⟨Z1421,(R (R Z5690 u100 100) u120 120),Z1421,Z1421⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z7099 u74 74),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3670⟩,⟨⟨(R u65 Z851 65),(R Z5282 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1723,(R Z5814 u120 120),Z1723,Z1723⟩,⟨(R u116 Z2646 116),Z7278,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4472 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1124 u94 94),Z5439,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1984 7),(R Z6798 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z7708,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4700 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5571 u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2230,(R Z6890 u74 74),Z2230,Z2230⟩,Z3503⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z5046 u127 127),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5718,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z7145 u74 74),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3713⟩,⟨⟨Z910,Z5320,Z910,Z910⟩,⟨(R Z1762 u100 100),(R Z5862 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,Z7512,Z2735,Z2735⟩,Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4518,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5461 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2049,(R Z6821 u68 68),Z2049,Z2049⟩,⟨(R u116 Z3106 116),Z7763,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4728 u120 120) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5616 u127 127),Z1372,Z1372⟩,⟨(R u12 Z2252 12),Z6912,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3564⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5209,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1585,(R Z5758 u120 120),Z1585,Z1585⟩,⟨(R u57 Z2518 57),Z7207,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3786⟩,⟨⟨Z969,(R Z5358 u100 100),Z969,Z969⟩,⟨Z1822,Z6602,Z1822,Z1822⟩,⟨(R u126 Z2806 126),Z7557,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4274⟩⟩,⟨⟨⟨Z247,(R Z4579 u120 120),Z247,Z247⟩,⟨(R u20 Z1200 20),(R Z5493 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u121 Z2123 121),(R Z6843 u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z7814,Z3321,Z3321⟩⟩,⟨⟨(R Z544 u76 76),Z4948,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1392,(R Z5657 u100 100),Z1392,Z1392⟩,⟨(R Z2291 u76 76),(R Z7041 u74 74),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3613⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5244 u120 120),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u1 Z1663 1),(R Z5786 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2589 116),Z7248,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3835⟩,⟨⟨Z1044,Z5385,Z1044,Z1044⟩,⟨Z1903,(R (R Z6736 u68 68) u74 74),Z1903,Z1903⟩,⟨(R (R (R Z2872 u103 103) u120 120) u127 127),Z7596,(R (R (R Z2872 u103 103) u120 120) u127 127),(R (R (R Z2872 u103 103) u120 120) u127 127)⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4416,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5422,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1963,(R Z6759 u68 68),Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7669,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4666,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R Z5525 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2209,(R Z6869 u68 68),Z2209,Z2209⟩,Z3433⟩,⟨⟨(R Z625 u45 45),Z5012,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5697 u100 100) u127 127),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2390 126),(R Z7107 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3677⟩,⟨⟨Z859,Z5301,Z859,Z859⟩,⟨Z1734,(R Z5840 u120 120),Z1734,Z1734⟩,⟨Z2655,Z7289,Z2655,Z2655⟩,Z4079⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4488 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R Z5444 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1992 7),(R Z6805 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7733,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4708 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1346,(R Z5584 u120 120),Z1346,Z1346⟩,⟨Z2237,(R Z6894 u74 74),Z2237,Z2237⟩,Z3512⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5056 u127 127),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1553,Z5732,Z1553,Z1553⟩,⟨Z2481,(R Z7153 u74 74),Z2481,Z2481⟩,Z3754⟩,⟨⟨(R Z914 u84 84),(R Z5328 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1773,(R Z5871 u127 127),Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z7518,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4539,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1169 71),Z5468,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2055,(R Z6829 u68 68),Z2055,Z2055⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7772,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4922,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1377,(R Z5637 u127 127),Z1377,Z1377⟩,⟨(R u12 Z2257 12),Z6961,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3570⟩,⟨⟨(R u71 Z745 71),Z5216,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1601 u127 127),Z5769,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2542 121),Z7218,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨(R u20 Z975 20),Z5366,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1829,(R Z6718 u68 68),Z1829,Z1829⟩,⟨(R u126 Z2818 126),Z7578,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4292⟩⟩,⟨⟨⟨Z270,(R Z4587 u127 127),Z270,Z270⟩,⟨(R Z1229 u84 84),(R Z5502 u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2151,(R Z6848 u68 68),Z2151,Z2151⟩,⟨Z3337,Z7827,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z550 12),Z4952,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u12 Z1397 12),(R Z5665 u100 100),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨(R u109 Z2323 109),(R Z7046 u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3635⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5261,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u1 Z1675 1),Z5797,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 Z2602 116),Z7253,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3861⟩,⟨⟨Z1053,(R Z5400 u120 120),Z1053,Z1053⟩,⟨Z1924,(R (R Z6740 u68 68) u74 74),Z1924,Z1924⟩,⟨(R (R Z2877 u103 103) u127 127),Z7605,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4448,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R Z5428 u120 120),Z1103,Z1103⟩,⟨Z1969,(R Z6772 u68 68),Z1969,Z1969⟩,⟨(R u121 Z2962 121),Z7691,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4671 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1288,Z5542,Z1288,Z1288⟩,⟨Z2219,(R Z6877 u68 68),Z2219,Z2219⟩,Z3443⟩,⟨⟨Z631,(R Z5018 u120 120),Z631,Z631⟩,⟨Z1461,(R (R Z5702 u100 100) u120 120),Z1461,Z1461⟩,⟨Z2401,(R Z7123 u74 74),Z2401,Z2401⟩,Z3691⟩,⟨⟨(R u20 Z879 20),Z5308,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1746,(R Z5846 u127 127),Z1746,Z1746⟩,⟨(R u116 Z2694 116),Z7378,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4500 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1139 7),(R (R Z5451 u100 100) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),(R Z6810 u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),Z7744,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4716,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,(R Z5589 u100 100),Z1358,Z1358⟩,⟨Z2241,(R Z6898 u74 74),Z2241,Z2241⟩,Z3525⟩,⟨⟨Z705,(R Z5196 u100 100),Z705,Z705⟩,⟨Z1566,(R Z5744 u120 120),Z1566,Z1566⟩,⟨(R u80 Z2487 80),(R Z7164 u74 74),(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3763⟩,⟨⟨Z954,Z5346,Z954,Z954⟩,⟨Z1791,(R Z5990 u68 68),Z1791,Z1791⟩,⟨Z2761,Z7528,Z2761,Z2761⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4551 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z5475,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),(R Z6833 u68 68),(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7793,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4934 u120 120),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1384,(R Z5646 u127 127),Z1384,Z1384⟩,⟨(R u12 Z2261 12),Z6988,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3589⟩,⟨⟨(R u71 Z751 71),Z5226,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1605 u127 127),(R Z5773 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2551 121),Z7223,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3809⟩,⟨⟨(R u20 Z982 20),(R Z5372 u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1839 u52 52),(R Z6723 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2827,Z7587,Z2827,Z2827⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨Z291,Z4608,Z291,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5507 u120 120) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6855 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R u12 Z560 12),(R Z4963 u120 120),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u12 Z1406 12),(R (R Z5671 u100 100) u127 127),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u109 Z2339 109),(R Z7083 u74 74),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3649⟩,⟨⟨(R u1 Z823 1),Z5270,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5801 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z7264,Z2632,Z2632⟩,Z3875⟩,⟨⟨Z1064,Z5406,Z1064,Z1064⟩,⟨Z1937,(R (R Z6744 u68 68) u74 74),Z1937,Z1937⟩,⟨(R u64 Z2898 64),Z7613,(R u64 Z2898 64),(R u64 Z2898 64)⟩,(R Z4360 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4380,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1074,(R Z5414 u127 127),Z1074,Z1074⟩,⟨Z1953,(R Z6751 u68 68),Z1953,Z1953⟩,⟨(R u57 Z2946 57),Z7639,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z297,(R Z4620 u127 127),Z297,Z297⟩,⟨(R u57 Z1248 57),Z5512,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2186 u74 74),(R Z6860 u68 68),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3386⟩,⟨⟨(R (R u12 Z569 12) u16 16),Z4981,(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R u20 Z1412 20),(R Z5687 u100 100),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z7091 u74 74),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3663⟩,⟨⟨(R u65 Z845 65),Z5279,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1704 65),(R Z5808 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2643 116),Z7273,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4467 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1118,Z5436,Z1118,Z1118⟩,⟨Z1975,(R Z6795 u68 68),Z1975,Z1975⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7704,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4691 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5558 u127 127),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2224,(R Z6887 u74 74),Z2224,Z2224⟩,Z3456⟩,⟨⟨Z646,Z5024,Z646,Z646⟩,⟨Z1485,Z5708,Z1485,Z1485⟩,⟨Z2426,(R Z7133 u74 74),Z2426,Z2426⟩,Z3708⟩,⟨⟨Z907,Z5316,Z907,Z907⟩,⟨(R Z1759 u100 100),(R Z5852 u127 127),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),Z7497,(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩,Z4200⟩⟩,⟨⟨⟨Z88,(R (R Z4510 u100 100) u127 127),Z88,Z88⟩,⟨(R u7 Z1148 7),Z5457,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2042,(R Z6817 u68 68),Z2042,Z2042⟩,⟨Z3071,Z7751,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),(R Z4724 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1368,(R Z5607 u127 127),Z1368,Z1368⟩,⟨(R u12 Z2249 12),Z6906,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3534⟩,⟨⟨(R u7 Z723 7),Z5206,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1581,Z5754,Z1581,Z1581⟩,⟨(R Z2501 u128 128),Z7203,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3782⟩,⟨⟨(R Z966 u84 84),(R Z5353 u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1817 u103 103),Z6202,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2770 u125 125),Z7541,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4264⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4566,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z1193 20),Z5488,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 Z2117 121),(R Z6840 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z7808,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4943,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1389,(R Z5652 u127 127),Z1389,Z1389⟩,⟨Z2280,(R Z7037 u74 74),Z2280,Z2280⟩,Z3608⟩,⟨⟨(R u80 Z799 80),Z5238,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1649 80),(R Z5782 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7238,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3825⟩,⟨⟨(R (R u20 Z996 20) u52 52),Z5380,(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1894,(R (R Z6731 u68 68) u74 74),Z1894,Z1894⟩,⟨Z2850,Z7592,Z2850,Z2850⟩,(R Z4322 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4404,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1079,(R Z5419 u100 100),Z1079,Z1079⟩,⟨Z1960,(R Z6755 u68 68),Z1960,Z1960⟩,⟨(R u121 Z2951 121),Z7662,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4659,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),Z5517,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6865 u68 68),Z2196,Z2196⟩,Z3427⟩,⟨⟨Z620,(R Z5000 u100 100),Z620,Z620⟩,⟨Z1424,(R Z5691 u100 100),Z1424,Z1424⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7100 u74 74),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3671⟩,⟨⟨(R u65 Z853 65),Z5292,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,(R (R Z5815 u120 120) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2647 116),Z7283,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4474 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R Z5440 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1986 7),(R Z6799 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4702,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5574 u120 120),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2232,(R Z6891 u74 74),Z2232,Z2232⟩,Z3505⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5050 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5720,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2454,(R Z7146 u74 74),Z2454,Z2454⟩,Z3715⟩,⟨⟨(R Z911 u84 84),Z5321,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1764 u100 100),(R (R Z5867 u120 120) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7514,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4527,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5463 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z6822 u68 68),Z2052,Z2052⟩,⟨(R u116 Z3117 116),Z7765,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4730 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R Z5622 u120 120),Z1373,Z1373⟩,⟨Z2253,Z6949,Z2253,Z2253⟩,Z3566⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5210 u100 100),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1590,Z5759,Z1590,Z1590⟩,⟨(R u121 Z2535 121),Z7210,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3787⟩,⟨⟨(R u20 Z971 20),(R (R Z5360 u100 100) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1823,Z6638,Z1823,Z1823⟩,⟨(R u126 Z2807 126),Z7567,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4276⟩⟩,⟨⟨⟨Z267,Z4582,Z267,Z267⟩,⟨Z1206,(R Z5496 u120 120),Z1206,Z1206⟩,⟨(R u121 Z2125 121),(R Z6844 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3325,Z7823,Z3325,Z3325⟩⟩,⟨⟨Z545,(R Z4949 u120 120),Z545,Z545⟩,⟨Z1393,(R (R Z5660 u100 100) u120 120),Z1393,Z1393⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z7042 u74 74),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3620⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5246 u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5787 u120 120) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2590 116),Z7249,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3854⟩,⟨⟨Z1046,(R Z5387 u120 120),Z1046,Z1046⟩,⟨(R u109 Z1905 109),(R (R Z6737 u68 68) u74 74),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2874 u103 103) u120 120),Z7598,(R (R Z2874 u103 103) u120 120),(R (R Z2874 u103 103) u120 120)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4420 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5424,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1965,(R Z6760 u68 68),Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7688,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4667,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R (R Z5529 u100 100) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,(R Z6870 u68 68),Z2212,Z2212⟩,Z3434⟩,⟨⟨Z626,Z5015,Z626,Z626⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5698 u100 100),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2391 126),(R Z7114 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3679⟩,⟨⟨Z864,(R Z5302 u127 127),Z864,Z864⟩,⟨Z1735,Z5841,Z1735,Z1735⟩,⟨Z2658,Z7322,Z2658,Z2658⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4490 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1132 7),(R Z5447 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z6806 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),Z7741,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4711 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1347,(R (R Z5585 u120 120) u127 127),Z1347,Z1347⟩,⟨Z2238,(R Z6895 u74 74),Z2238,Z2238⟩,Z3515⟩,⟨⟨(R u80 Z680 80),Z5193,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1554,Z5733,Z1554,Z1554⟩,⟨Z2482,(R Z7154 u74 74),Z2482,Z2482⟩,Z3756⟩,⟨⟨(R Z916 u84 84),Z5330,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1787,(R (R Z5872 u120 120) u127 127),Z1787,Z1787⟩,⟨Z2749,Z7522,Z2749,Z2749⟩,Z4239⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4542 u120 120),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u71 Z1171 71),(R Z5470 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),(R Z6830 u68 68),(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,⟨Z3231,Z7777,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z456 12),Z4927,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1378,(R Z5640 u120 120),Z1378,Z1378⟩,⟨(R u12 Z2258 12),Z6972,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3572⟩,⟨⟨(R u71 Z746 71),(R Z5219 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1602 u127 127),Z5770,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2544 121),Z7219,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3805⟩,⟨⟨(R u20 Z976 20),Z5367,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1831,(R Z6719 u68 68),Z1831,Z1831⟩,⟨(R Z2821 u120 120),Z7581,(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z4300⟩⟩,⟨⟨⟨Z288,Z4594,Z288,Z288⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5503 u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6849 u68 68),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3372,Z7843,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z554 12),Z4953,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨Z1398,(R Z5667 u100 100),Z1398,Z1398⟩,⟨(R u109 Z2332 109),(R Z7048 u74 74),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3642⟩,⟨⟨Z811,(R Z5265 u120 120),Z811,Z811⟩,⟨(R u65 Z1689 65),Z5798,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,Z7254,Z2611,Z2611⟩,Z3864⟩,⟨⟨Z1056,Z5401,Z1056,Z1056⟩,⟨Z1925,(R (R Z6741 u68 68) u74 74),Z1925,Z1925⟩,⟨(R u64 Z2886 64),Z7607,(R u64 Z2886 64),(R u64 Z2886 64)⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4458 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1109,(R Z5431 u100 100),Z1109,Z1109⟩,⟨Z1971,(R Z6774 u68 68),Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z7693,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4679,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z5544,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2220,(R Z6878 u68 68),Z2220,Z2220⟩,Z3446⟩,⟨⟨(R u109 Z632 109),Z5019,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5704 u100 100) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2408,(R Z7124 u74 74),Z2408,Z2408⟩,Z3692⟩,⟨⟨Z882,(R Z5310 u120 120),Z882,Z882⟩,⟨Z1755,(R Z5847 u120 120),Z1755,Z1755⟩,⟨(R (R u116 (R Z2713 u100 100) 116) u120 120),Z7490,(R (R u116 (R Z2713 u100 100) 116) u120 120),(R (R u116 (R Z2713 u100 100) 116) u120 120)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4502 u100 100) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R Z5452 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2030,(R Z6811 u68 68),Z2030,Z2030⟩,⟨(R u121 Z3048 121),Z7745,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4719 u127 127),Z387,Z387⟩,⟨Z1361,(R (R Z5595 u100 100) u120 120),Z1361,Z1361⟩,⟨Z2242,(R Z6900 u74 74),Z2242,Z2242⟩,Z3527⟩,⟨⟨(R u7 Z716 7),Z5198,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1572,(R Z5749 u127 127),Z1572,Z1572⟩,⟨(R u80 Z2489 80),(R Z7167 u74 74),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3775⟩,⟨⟨Z956,(R Z5349 u120 120),Z956,Z956⟩,⟨Z1805,(R Z6002 u68 68),Z1805,Z1805⟩,⟨Z2764,Z7530,Z2764,Z2764⟩,(R Z4252 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4554,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1177,Z5476,Z1177,Z1177⟩,⟨Z2083,(R Z6834 u68 68),Z2083,Z2083⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7798,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨(R u12 Z503 12),Z4937,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1385,(R Z5647 u120 120),Z1385,Z1385⟩,⟨(R u12 Z2262 12),Z6993,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3591⟩,⟨⟨(R u80 Z787 80),Z5229,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1606,(R Z5776 u120 120),Z1606,Z1606⟩,⟨Z2560,Z7226,Z2560,Z2560⟩,Z3818⟩,⟨⟨(R u20 Z984 20),Z5376,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R Z1842 u52 52),(R Z6724 u68 68),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2830,Z7588,Z2830,Z2830⟩,Z4308⟩⟩,⟨⟨⟨Z293,(R Z4610 u120 120),Z293,Z293⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5508 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2164,(R Z6856 u68 68),Z2164,Z2164⟩,Z3380⟩,⟨⟨(R u12 Z561 12),(R Z4965 u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R Z5673 u100 100),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z7084 u74 74),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3651⟩,⟨⟨(R u1 Z825 1),Z5271,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1698 65),Z5802,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2634 u52 52),Z7265,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3881⟩,⟨⟨Z1067,(R Z5407 u127 127),Z1067,Z1067⟩,⟨(R Z1946 u46 46),(R (R Z6745 u68 68) u74 74),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2939 57),Z7614,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4364⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4384,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1075,(R Z5415 u120 120),Z1075,Z1075⟩,⟨Z1954,(R Z6752 u68 68),Z1954,Z1954⟩,⟨(R u57 Z2947 57),Z7648,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z298,Z4651,Z298,Z298⟩,⟨(R u121 Z1265 121),Z5514,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2187 u74 74),(R Z6862 u68 68),(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3388⟩,⟨⟨(R u12 Z570 12),(R Z4990 u127 127),(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R u12 Z1413 12),(R Z5688 u100 100),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z7096 u74 74),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3665⟩,⟨⟨(R u65 Z847 65),Z5280,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1706,(R Z5810 u127 127),Z1706,Z1706⟩,⟨(R u116 Z2644 116),Z7274,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4470 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1121,Z5437,Z1121,Z1121⟩,⟨Z1976,(R Z6796 u68 68),Z1976,Z1976⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7705,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4698 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1316,Z5566,Z1316,Z1316⟩,⟨Z2225,(R Z6888 u74 74),Z2225,Z2225⟩,Z3500⟩,⟨⟨Z652,(R Z5026 u120 120),Z652,Z652⟩,⟨Z1487,Z5710,Z1487,Z1487⟩,⟨(R u109 Z2428 109),(R Z7141 u74 74),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3710⟩,⟨⟨Z908,Z5317,Z908,Z908⟩,⟨(R Z1760 u100 100),(R Z5860 u120 120),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),Z7502,(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2718 u84 84) u100 100) 116) u120 120)⟩,Z4204⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4514,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z5458,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2044,(R Z6818 u68 68),Z2044,Z2044⟩,⟨(R (R Z3095 u52 52) u58 58),Z7754,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4726 u120 120) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z5608,Z1369,Z1369⟩,⟨Z2250,Z6909,Z2250,Z2250⟩,Z3550⟩,⟨⟨(R u7 Z725 7),(R Z5207 u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1582,Z5755,Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z7204,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3783⟩,⟨⟨(R Z967 u84 84),(R Z5356 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1819,Z6218,Z1819,Z1819⟩,⟨(R Z2771 u125 125),Z7547,(R Z2771 u125 125),(R Z2771 u125 125)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4575,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1195 20),(R Z5491 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 Z2119 121),(R Z6841 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 (R u62 Z3279 62) 64),Z7811,(R u64 (R u62 Z3279 62) 64),(R u64 (R u62 Z3279 62) 64)⟩⟩,⟨⟨(R Z541 u76 76),Z4946,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1390,(R Z5653 u100 100),Z1390,Z1390⟩,⟨(R Z2289 u100 100),(R Z7039 u74 74),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3610⟩,⟨⟨(R u80 Z800 80),Z5241,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5783 u120 120),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7243,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3830⟩,⟨⟨Z1023,(R Z5381 u127 127),Z1023,Z1023⟩,⟨(R Z1897 u45 45),(R (R Z6734 u68 68) u74 74),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2851,Z7593,Z2851,Z2851⟩,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4408,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,Z5420,Z1082,Z1082⟩,⟨Z1961,(R Z6756 u68 68),Z1961,Z1961⟩,⟨(R u121 Z2952 121),Z7663,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4662 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z5518 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,(R Z6866 u68 68),Z2198,Z2198⟩,Z3428⟩,⟨⟨(R Z621 u45 45),(R (R Z5001 u100 100) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1427,(R (R Z5692 u100 100) u127 127),Z1427,Z1427⟩,⟨(R u126 Z2386 126),(R Z7102 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3674⟩,⟨⟨(R u65 Z854 65),(R Z5295 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5816 u127 127),Z1726,Z1726⟩,⟨(R u116 Z2648 116),Z7284,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4478 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1127 u94 94),(R Z5442 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1987 7),(R Z6801 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z7714,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4704,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5576 u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2233,(R Z6892 u74 74),Z2233,Z2233⟩,Z3508⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5054 u120 120),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5721,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2459,(R Z7147 u74 74),Z2459,Z2459⟩,Z3716⟩,⟨⟨(R Z912 u84 84),(R Z5324 u120 120),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1765,(R Z5869 u120 120),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),Z7515,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4227⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1165 71),Z5464,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R Z6824 u68 68),Z2053,Z2053⟩,⟨(R Z3120 u128 128),Z7769,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4731 u127 127),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1375,(R Z5624 u127 127),Z1375,Z1375⟩,⟨(R u12 Z2255 12),Z6950,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3568⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5212,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1591,(R Z5760 u127 127),Z1591,Z1591⟩,⟨(R u121 Z2538 121),Z7216,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3789⟩,⟨⟨(R u20 Z972 20),(R (R Z5362 u100 100) u127 127),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1825,(R (R Z6713 u68 68) u74 74),Z1825,Z1825⟩,⟨(R u126 Z2815 126),Z7568,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4278⟩⟩,⟨⟨⟨Z268,Z4584,Z268,Z268⟩,⟨Z1210,(R Z5498 u127 127),Z1210,Z1210⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6845 u68 68),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3326,Z7824,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z548 12),Z4950,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1394,(R (R Z5662 u100 100) u127 127),Z1394,Z1394⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z7043 u74 74),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3632⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z5248 u100 100),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u1 Z1672 1),(R Z5788 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2598 116),Z7250,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3858⟩,⟨⟨Z1049,(R Z5389 u127 127),Z1049,Z1049⟩,⟨(R u109 Z1914 109),(R (R Z6738 u68 68) u74 74),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R (R Z2875 u103 103) u120 120) u127 127),Z7601,(R (R (R Z2875 u103 103) u120 120) u127 127),(R (R (R Z2875 u103 103) u120 120) u127 127)⟩,Z4343⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4430,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5425,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1966,(R Z6761 u68 68),Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7689,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R (R Z5531 u100 100) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,(R Z6874 u68 68),Z2216,Z2216⟩,Z3437⟩,⟨⟨Z628,Z5016,Z628,Z628⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5699 u100 100) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),(R Z7118 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨(R u20 Z875 20),(R Z5304 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1743,(R Z5842 u127 127),Z1743,Z1743⟩,⟨Z2659,Z7325,Z2659,Z2659⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4494 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R Z5448 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),(R Z6807 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),Z7742,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4712 u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1349,(R Z5586 u127 127),Z1349,Z1349⟩,⟨Z2239,(R Z6896 u74 74),Z2239,Z2239⟩,Z3519⟩,⟨⟨(R u80 Z693 80),Z5194,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1557,(R Z5735 u120 120),Z1557,Z1557⟩,⟨(R u80 Z2484 80),(R Z7158 u74 74),(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3757⟩,⟨⟨(R u20 Z926 20),Z5331,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1788,(R (R Z5958 u68 68) u74 74),Z1788,Z1788⟩,⟨Z2755,Z7524,Z2755,Z2755⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4543 u120 120),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u71 Z1172 71),(R Z5472 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6831 u68 68),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u64 (R u62 Z3265 62) 64),Z7778,(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z459,Z4928,Z459,Z459⟩,⟨Z1379,(R Z5642 u127 127),Z1379,Z1379⟩,⟨Z2259,Z6978,Z2259,Z2259⟩,Z3574⟩,⟨⟨(R u71 Z748 71),(R Z5221 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1603 u127 127),(R Z5771 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2547 121),Z7220,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R u20 Z978 20),(R Z5370 u120 120),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1833,(R Z6720 u68 68),Z1833,Z1833⟩,⟨Z2825,Z7582,Z2825,Z2825⟩,(R Z4302 u120 120)⟩⟩,⟨⟨⟨Z289,Z4595,Z289,Z289⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5505 u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6851 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R u12 Z555 12),Z4956,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R (R Z5669 u100 100) u120 120),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R u109 Z2334 109),(R Z7049 u74 74),(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3644⟩,⟨⟨(R u1 Z814 1),(R Z5267 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),(R Z5799 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z7256,Z2613,Z2613⟩,Z3866⟩,⟨⟨Z1058,(R Z5402 u127 127),Z1058,Z1058⟩,⟨Z1928,(R (R Z6742 u68 68) u74 74),Z1928,Z1928⟩,⟨(R u64 Z2887 64),Z7608,(R u64 Z2887 64),(R u64 Z2887 64)⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4459 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1112,Z5432,Z1112,Z1112⟩,⟨Z1972,(R Z6775 u68 68),Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),Z7696,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4683 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5548 u120 120),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2221,(R Z6880 u68 68),Z2221,Z2221⟩,Z3447⟩,⟨⟨(R u109 Z635 109),(R Z5020 u127 127),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5705 u100 100) u120 120),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2411,(R Z7128 u74 74),Z2411,Z2411⟩,Z3694⟩,⟨⟨Z895,(R (R Z5311 u120 120) u127 127),Z895,Z895⟩,⟨Z1756,(R Z5849 u127 127),Z1756,Z1756⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7491,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4503 u100 100) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R Z5453 u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2035,(R Z6812 u68 68),Z2035,Z2035⟩,⟨(R u121 Z3058 121),Z7747,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4720 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1363,(R (R Z5597 u100 100) u127 127),Z1363,Z1363⟩,⟨Z2243,Z6903,Z2243,Z2243⟩,Z3530⟩,⟨⟨(R u7 Z719 7),Z5199,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,(R Z5750 u120 120),Z1574,Z1574⟩,⟨(R u80 Z2493 80),Z7175,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3776⟩,⟨⟨Z958,Z5350,Z958,Z958⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z6014 u68 68),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2766 u125 125),Z7535,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z4254⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4556,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5477,Z1182,Z1182⟩,⟨(R u57 Z2086 57),(R Z6835 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z7799,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z519,Z4938,Z519,Z519⟩,⟨Z1386,(R Z5649 u127 127),Z1386,Z1386⟩,⟨Z2269,Z6995,Z2269,Z2269⟩,Z3593⟩,⟨⟨(R u80 Z788 80),(R Z5232 u120 120),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1637,(R Z5778 u127 127),Z1637,Z1637⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7227,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3821⟩,⟨⟨(R u20 Z987 20),Z5377,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨(R Z1844 u52 52),(R Z6725 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2836,Z7589,Z2836,Z2836⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨Z294,Z4614,Z294,Z294⟩,⟨Z1235,(R Z5509 u100 100),Z1235,Z1235⟩,⟨Z2173,(R Z6857 u68 68),Z2173,Z2173⟩,Z3382⟩,⟨⟨(R u12 Z562 12),Z4966,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R u20 Z1409 20),(R (R Z5677 u100 100) u120 120),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7085 u74 74),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3653⟩,⟨⟨(R u1 Z827 1),(R Z5274 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1700 65),Z5803,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2635 u52 52),Z7266,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3915⟩,⟨⟨Z1070,(R Z5409 u120 120),Z1070,Z1070⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z6747 u68 68) u74 74),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z7623,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4366 u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25003 ok25003)
