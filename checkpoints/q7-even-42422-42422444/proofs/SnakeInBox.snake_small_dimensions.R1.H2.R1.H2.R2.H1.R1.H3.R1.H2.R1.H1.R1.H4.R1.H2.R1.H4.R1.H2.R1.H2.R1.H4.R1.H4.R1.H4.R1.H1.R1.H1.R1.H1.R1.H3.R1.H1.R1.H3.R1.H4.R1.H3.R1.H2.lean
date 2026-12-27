import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s34242 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864785695783780396) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 9150404810258172526636) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 909828289194442764) (lf 6375989319) (lf 6375989319)) (lf 202317723467824)) (node (node (lf 81000834017446539126980612) (lf 1080949679992307736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 622644) (lf 130303739076749) (lf 130303739076749)) (node (lf 14161600663) (lf 7969930269934786052116) (lf 14161600663) (lf 14161600663)) (lf 17114587327)) (node (node (lf 7748434236364146507923) (lf 774704901304713244) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957911) (lf 8855491097756464660534) (lf 101717107957911) (lf 101717107957911)) (node (lf 17114587343) (lf 7453277329477995986980) (lf 17114587343) (lf 17114587343)) (lf 3309873)) (node (node (lf 86322065875085) (lf 1144008871808172072) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389089) (lf 1080980466318344268) (lf 106115691389089) (lf 106115691389089)) (lf 128108608413863) (lf 3359083))) (node (node (node (lf 1138823) (lf 126452897726516) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 126455380754476) (lf 56628540153895) (lf 56628540153895)) (node (lf 12396716473473078771728) (lf 6125012668180596998164) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 811091)) (node (node (lf 647215) (lf 119852807651352) (lf 647215) (lf 647215)) (node (lf 1450159) (lf 981901273039798324) (lf 1450159) (lf 1450159)) (node (lf 1549304248486494232) (lf 7969786155846221561878) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3326217)) (node (node (lf 1237015) (lf 1053928081825628188) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8634031095177303195712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025179297) (lf 891813892429758502) (lf 123710025179297) (lf 123710025179297)) (lf 3178821)) (node (node (lf 6375612447) (lf 981890277923356712) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 9372026969911710318676) (lf 14161600707) (lf 14161600707)) (lf 136905372803303) (lf 3408249))) (node (node (node (lf 1409392645) (lf 15033491552) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 9371900847131911159852) (lf 2751782949) (lf 2751782949)) (node (lf 1794259) (lf 8191093040436098662420) (lf 1794259) (lf 1794259)) (lf 8523800631)) (node (node (lf 7600842271574581133446) (lf 14227767320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91882494582086001678942224) (lf 1117024657037197364) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 121510733439179) (lf 6493992592248802672672) (lf 121510733439179) (lf 121510733439179)) (lf 3162391)) (node (node (lf 48930482233367) (lf 116558702215196) (lf 48930482233367) (lf 48930482233367)) (node (lf 11946770586) (lf 16107044940) (lf 11946770586) (lf 11946770586)) (node (lf 1859747) (lf 909828291610361904) (lf 1859747) (lf 1859747)) (lf 3211601)) (node (node (lf 14966841503) (lf 131948912148520) (lf 14966841503) (lf 14966841503)) (node (lf 179227241013314) (lf 6124985642184786214924) (lf 179227241013314) (lf 179227241013314)) (lf 16175177963) (lf 85770966892568))) (node (node (node (lf 145137145610244) (lf 1117015862219309152) (lf 145137145610244) (lf 145137145610244)) (node (lf 8633859947400709554314) (lf 12214255668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 121510330671253) (lf 999900282278887444) (lf 121510330671253) (lf 121510330671253)) (lf 206716307046488)) (node (node (lf 14027071633) (lf 1117012562409111576) (lf 14027071633) (lf 14027071633)) (node (lf 1466419) (lf 131953610063926) (lf 1466419) (lf 1466419)) (node (lf 15101304989) (lf 909828290536620064) (lf 15101304989) (lf 15101304989)) (lf 3277089)) (node (node (lf 14698143899) (lf 9150566931048665137180) (lf 14698143899) (lf 14698143899)) (node (lf 17114341567) (lf 126458870415456) (lf 17114341567) (lf 17114341567)) (node (lf 127558517031076) (lf 1044946176573243466) (lf 127558517031076) (lf 127558517031076)) (lf 3490139)) (node (node (lf 123708011454609) (lf 864785690750517292) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173398212746) (lf 6125012663782550487052) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 15772475599) (lf 85771235524636)))) (node (node (node (node (lf 155659) (lf 1008900883859898412) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712335) (lf 7969849200743446724620) (lf 1712335) (lf 1712335)) (lf 16175177937)) (node (node (lf 95118293049477) (lf 327704) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062944631225090188) (lf 15435874356) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568621060294) (lf 6493974572352735019030) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3227907)) (node (node (lf 46732801155093) (lf 7822194192156302082076) (lf 46732801155093) (lf 46732801155093)) (node (lf 101717107859607) (lf 119859653066816) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690018385) (lf 936849888569327652) (lf 53332690018385) (lf 53332690018385)) (lf 3506485)) (node (node (lf 121506840682645) (lf 5100699688) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115624272032) (lf 1080983764853276748) (lf 106115624272032) (lf 106115624272032)) (lf 16577781959) (lf 3506539))) (node (node (node (lf 1204363) (lf 136348770959412) (lf 1204363) (lf 1204363)) (node (lf 10847144907794660253730) (lf 139649520484396) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 123159329751184) (lf 6493974571253223391252) (lf 123159329751184) (lf 123159329751184)) (lf 2023651)) (node (node (lf 1302673) (lf 131948911951896) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 1080980466318344244) (lf 12819226791) (lf 12819226791)) (node (lf 16711950553) (lf 7453367393773962166294) (lf 16711950553) (lf 16711950553)) (lf 3260685)) (node (node (lf 1252017190694215698) (lf 7084369465202851627036) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 136352328261814) (lf 8486484164185122619456) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709890896033) (lf 999900283486847014) (lf 123709890896033) (lf 123709890896033)) (lf 3162439)) (node (node (lf 4228112407) (lf 622632) (lf 4228112407) (lf 4228112407)) (node (lf 8338874188302428700867) (lf 8855473103149164445786) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 199018786078794) (lf 3506553))) (node (node (node (lf 10000375941) (lf 15435874315) (lf 10000375941) (lf 10000375941)) (node (lf 7046766629) (lf 9371927868729675431980) (lf 7046766629) (lf 7046766629)) (node (lf 14698569875) (lf 7010510426915794632724) (lf 14698569875) (lf 14698569875)) (lf 2040055)) (node (node (lf 3288473613) (lf 15704342552) (lf 3288473613) (lf 3288473613)) (node (lf 132503030849709) (lf 7822284278442500816950) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066907) (lf 6494001599448057430048) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 5972893717) (lf 128653330300956) (lf 5972893717) (lf 5972893717)) (node (lf 532509) (lf 123159530176596) (lf 532509) (lf 532509)) (node (lf 15772442819) (lf 7453367408067613327408) (lf 15772442819) (lf 15772442819)) (lf 3375445)) (node (node (lf 53330676293661) (lf 1144030862041055272) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503843527) (lf 7010429357724455305228) (lf 15503843527) (lf 15503843527)) (lf 16175177901) (lf 9060122648))) (node (node (node (lf 106507) (lf 1117024658312331376) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1080963973643681844) (lf 24741897609229) (lf 24741897609229)) (node (lf 990909030104334484) (lf 7453367392674450538516) (lf 990909030104334484) (lf 990909030104334484)) (lf 136904835801273)) (node (node (lf 1543675923) (lf 1117015860944044056) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 1080963973643862070) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 7969849211738563002400) (lf 69825498701915) (lf 69825498701915)) (lf 3162407)) (node (node (lf 18143888236565) (lf 9150638988642703196188) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 139653010145376) (lf 140200686117023) (lf 140200686117023)) (node (lf 57731273252903) (lf 999917876880851032) (lf 57731273252903) (lf 57731273252903)) (lf 3277151)) (node (node (lf 8265006124671624773776) (lf 981879282806980652) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921869) (lf 828750301761896460) (lf 44535388921869) (lf 44535388921869)) (lf 17114652879) (lf 954848891969896476)))) (node (node (node (node (lf 548883) (lf 105562444922932) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 8633941012189639344172) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14966972615) (lf 828744804740546580) (lf 14966972615) (lf 14966972615)) (lf 16174948529)) (node (node (lf 774704907479523466) (lf 864785690750451736) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3288719399) (lf 17046683700) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568620961942) (lf 7969714098252183502870) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3449251)) (node (node (lf 117108525670547) (lf 819740897712701468) (lf 117108525670547) (lf 117108525670547)) (node (lf 100617327796375) (lf 131954281152576) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315920) (lf 8560226089090658467876) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424567)) (node (node (lf 990879889489084564) (lf 131948911951912) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4765294659) (lf 9150566961834990714964) (lf 4765294659) (lf 4765294659)) (lf 9076843046387410583718) (lf 3441009))) (node (node (node (lf 1597587) (lf 1116992772475125814) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 1053936877918847020) (lf 127005875298467) (lf 127005875298467)) (node (lf 131956429430928) (lf 7453205263087864905748) (lf 131956429430928) (lf 131956429430928)) (lf 1859763)) (node (node (lf 1433739) (lf 12214255640) (lf 1433739) (lf 1433739)) (node (lf 26941189365801) (lf 1080983764853276724) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232909840411) (lf 6051252716781923729434) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 100615985488019) (lf 105563585773596) (lf 100615985488019) (lf 100615985488019)) (node (lf 16644571321) (lf 8486511185782886891584) (lf 16644571321) (lf 16644571321)) (node (lf 1013431976714698912) (lf 8560199068592405823526) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293511)) (node (node (lf 10805829783) (lf 15435874344) (lf 10805829783) (lf 10805829783)) (node (lf 1459212463387459588) (lf 9372026973210245202010) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 15906726115) (lf 3359103))) (node (node (node (lf 13221666949) (lf 17046790270) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8855473077860397006892) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1531272257522515988) (lf 7674593213570546450452) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 17114783927)) (node (node (lf 663569) (lf 136347495530520) (lf 663569) (lf 663569)) (node (lf 132503030833297) (lf 8855301946572114755638) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253867162) (lf 7969741125347505913888) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195163)) (node (node (lf 10404098780955983101962) (lf 1116978477548535836) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (node (lf 15638225061) (lf 972881985465417790) (lf 15638225061) (lf 15638225061)) (lf 3490133)) (node (node (lf 87046201075363972919820304) (lf 1080987063388209192) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 7674512144379207122956) (lf 58829979639883) (lf 58829979639883)) (lf 16175161551) (lf 116557292929048))) (node (node (node (lf 1155211) (lf 85765396856856) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 105558217064500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14967054535) (lf 7453376399873705295892) (lf 14967054535) (lf 14967054535)) (lf 136904768684216)) (node (node (lf 10403094675) (lf 85765396955164) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 8855392018564662329398) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424664121374) (lf 6494001601647080685604) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326247)) (node (node (lf 1946378253) (lf 864785690750451752) (lf 1946378253) (lf 1946378253)) (node (lf 17114325167) (lf 131957099724906) (lf 17114325167) (lf 17114325167)) (node (lf 13208400238713586106406) (lf 8191264204709729747014) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3408225)) (node (node (lf 2617548835) (lf 1080958476085526572) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 7969732107153134878732) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 1080992568866095278) (lf 9328558120)))) (node (node (node (node (lf 1138821) (lf 116557292929076) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 11543347244) (lf 94569074278532) (lf 94569074278532)) (node (lf 62128917192783) (lf 7674521155976508391444) (lf 62128917192783) (lf 62128917192783)) (lf 132506789224625)) (node (node (lf 647185) (lf 1035922479140667416) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 126450682921012) (lf 4228243495) (lf 4228243495)) (node (lf 53332287332377) (lf 828753600967917590) (lf 53332287332377) (lf 53332287332377)) (lf 3211529)) (node (node (lf 116558702747794) (lf 954848888547082268) (lf 116558702747794) (lf 116558702747794)) (node (lf 7010591510958326464662) (lf 1080969471202000960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025212121) (lf 7969786164642314584102) (lf 123710025212121) (lf 123710025212121)) (lf 3277119)) (node (node (lf 1302559) (lf 981884780365135912) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 8634112170965712289876) (lf 13624713411) (lf 13624713411)) (lf 66527500754985) (lf 3359091))) (node (node (node (lf 106501) (lf 14228185172) (lf 106501) (lf 106501)) (node (lf 1035927981061849222) (lf 8043735273822407524396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1745107) (lf 6272631656766815633428) (lf 1745107) (lf 1745107)) (lf 8523817079)) (node (node (lf 1695879) (lf 1080969471201902616) (lf 1695879) (lf 1695879)) (node (lf 62126769446957) (lf 1144037459110920244) (lf 62126769446957) (lf 62126769446957)) (node (lf 1558295504352788506) (lf 891813891624452122) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326223)) (node (node (lf 18143619768341) (lf 8633941003393546321948) (lf 18143619768341) (lf 18143619768341)) (node (lf 12013887643) (lf 14630469708) (lf 12013887643) (lf 12013887643)) (node (lf 7181492323) (lf 8560289140584953397286) (lf 7181492323) (lf 7181492323)) (lf 3244363)) (node (node (lf 12819095707) (lf 17046683688) (lf 12819095707) (lf 12819095707)) (node (lf 116561454579844) (lf 5534689831825006821388) (lf 116561454579844) (lf 116561454579844)) (lf 15772442795) (lf 3473791))) (node (node (node (lf 1368199) (lf 1117009265149542484) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 9150666019036560490540) (lf 11611234467) (lf 11611234467)) (node (lf 117112149942421) (lf 6494019607249497178132) (lf 117112149942421) (lf 117112149942421)) (lf 2039929)) (node (node (lf 10805715085) (lf 1080980466318344216) (lf 10805715085) (lf 10805715085)) (node (lf 1080961229026328720) (lf 119858981978166) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 15101305051) (lf 7969786161343779700768) (lf 15101305051) (lf 15101305051)) (lf 3326235)) (node (node (lf 120407194837147) (lf 8634031075386093895708) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732696719070564040734) (lf 128657491050586) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15906709669) (lf 936856486981271620) (lf 15906709669) (lf 15906709669)) (lf 3359067)) (node (node (lf 123708011454623) (lf 1117021358502264872) (lf 123708011454623) (lf 123708011454623)) (node (lf 129207314800843) (lf 6051207673089068548108) (lf 129207314800843) (lf 129207314800843)) (lf 16175128751) (lf 136348770959384))) (node (node (node (lf 1155085) (lf 981870486713761816) (lf 1155085) (lf 1155085)) (node (lf 130303739125901) (lf 1053947873035026484) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564253847) (lf 7674755343157132083220) (lf 14564253847) (lf 14564253847)) (lf 210015244697694)) (node (node (lf 12013723795) (lf 954848888546983964) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503578646) (lf 8634085132875273601078) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321375) (lf 8191102056431446442020) (lf 15101321375) (lf 15101321375)) (lf 3309867)) (node (node (lf 1946329101) (lf 1008900880973791272) (lf 1946329101) (lf 1946329101)) (node (lf 1581121) (lf 139654083887216) (lf 1581121) (lf 1581121)) (lf 16577798375) (lf 3359079)) (node (node (lf 11476967587) (lf 100067101294636) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 7969759128750899150860) (lf 5436465223) (lf 5436465223)) (lf 1974385) (lf 1138728))))) (node (node (node (node (node (lf 155653) (lf 11543830572) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 9371765739143089799212) (lf 15235080355) (lf 15235080355)) (node (lf 14027448523) (lf 936849886958714892) (lf 14027448523) (lf 14027448523)) (lf 1657386792259289136)) (node (node (lf 86321394720901) (lf 1116978477548142616) (lf 86321394720901) (lf 86321394720901)) (node (lf 792728653582860428) (lf 14227767348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16577716423) (lf 8560226080294565445652) (lf 16577716423) (lf 16577716423)) (lf 140204243140798)) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 9372026953419035902006) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587295) (lf 7969786163542802956324) (lf 17114587295) (lf 17114587295)) (lf 3375413)) (node (node (lf 121506572230805) (lf 100059182432296) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691323553) (lf 1117009263874179148) (lf 106115691323553) (lf 106115691323553)) (lf 15504007367) (lf 3391851))) (node (node (node (lf 1204359) (lf 128652189450292) (lf 1204359) (lf 1204359)) (node (lf 56628540137507) (lf 128654404042796) (lf 56628540137507) (lf 56628540137507)) (node (lf 132506252353743) (lf 7453178241490100633620) (lf 132506252353743) (lf 132506252353743)) (lf 811059)) (node (node (lf 9961593105864873607178) (lf 123151745187864) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11745452199) (lf 1008922871206674484) (lf 11745452199) (lf 11745452199)) (node (lf 1549304248956297240) (lf 891813891356016662) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3178765)) (node (node (lf 30238247673875) (lf 1080949679992504348) (lf 30238247673875) (lf 30238247673875)) (node (lf 9076653868811560468630) (lf 8855392024062220468288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025113761) (lf 909828290939273254) (lf 123710025113761) (lf 123710025113761)) (lf 3195205)) (node (node (lf 2080595991) (lf 1008911876090232872) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8486511200076538052698) (lf 15235342531) (lf 15235342531)) (lf 16712081641) (lf 3424633))) (node (node (node (lf 2483134469) (lf 15033171979) (lf 2483134469) (lf 2483134469)) (node (lf 3288670247) (lf 8265123224305089069100) (lf 3288670247) (lf 3288670247)) (node (lf 1728707) (lf 8560027921910960783380) (lf 1728707) (lf 1728707)) (lf 7986798647)) (node (node (lf 1187857) (lf 14630469656) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 1144046255204073524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510733439131) (lf 828752502127362080) (lf 121510733439131) (lf 121510733439131)) (lf 3211543)) (node (node (lf 5972893719) (lf 119857237147676) (lf 5972893719) (lf 5972893719)) (node (lf 104465551409306) (lf 16643981388) (lf 104465551409306) (lf 104465551409306)) (node (lf 15772475619) (lf 972878686393663536) (lf 15772475619) (lf 15772475619)) (lf 3244369)) (node (node (lf 1318945) (lf 136347495530536) (lf 1318945) (lf 1318945)) (node (lf 179227241070663) (lf 6272559594774731063308) (lf 179227241070663) (lf 179227241070663)) (lf 1941739) (lf 85771235328024))) (node (node (node (lf 145138219352068) (lf 1117019160485757030) (lf 145138219352068) (lf 145138219352068)) (node (lf 1417261) (lf 981884780365135924) (lf 1417261) (lf 1417261)) (node (lf 990910679573217476) (lf 1044936278552674324) (lf 990910679573217476) (lf 990910679573217476)) (lf 136905775456473)) (node (node (lf 14027202705) (lf 1035951066443415576) (lf 14027202705) (lf 14027202705)) (node (lf 3691421747) (lf 136351656640566) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 972878685319921696) (lf 14832803997) (lf 14832803997)) (lf 3326241)) (node (node (lf 14698111123) (lf 8634085118581622439964) (lf 14698111123) (lf 14698111123)) (node (lf 106115691372719) (lf 128657893703776) (lf 106115691372719) (lf 106115691372719)) (node (lf 129757540286628) (lf 972891881070067792) (lf 129757540286628) (lf 129757540286628)) (lf 3162463)) (node (node (lf 864779649745649808) (lf 11543150636) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1053962173196812426) (lf 7453178237092054122508) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 15772475567) (lf 864776899422322716)))) (node (node (node (node (lf 286731) (lf 1116987274916986924) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 8043645201829859950636) (lf 1351717) (lf 1351717)) (node (lf 13893198023) (lf 5903633724897170210836) (lf 13893198023) (lf 13893198023)) (lf 16175177905)) (node (node (lf 6346382602072256233604) (lf 131948911853592) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 15704342580) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 999917878626533526) (lf 828750302432985110) (lf 999917878626533526) (lf 999917878626533526)) (lf 3252619)) (node (node (lf 46732801187861) (lf 8043555121041219354652) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802102669479) (lf 123158187999296) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332690018337) (lf 972878685588357156) (lf 53332690018337) (lf 53332690018337)) (lf 3522869)) (node (node (lf 121506840682637) (lf 116553870114856) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115624206496) (lf 1117012562409111628) (lf 106115624206496) (lf 106115624206496)) (lf 16577781927) (lf 3285391))) (node (node (node (lf 1335435) (lf 139647037456436) (lf 1335435) (lf 1335435)) (node (lf 10847144912192706764834) (lf 954857684640301100) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 131955422773392) (lf 828750302298767380) (lf 131955422773392) (lf 131955422773392)) (lf 2023635)) (node (node (lf 1433745) (lf 136347495333912) (lf 1433745) (lf 1433745)) (node (lf 1433767) (lf 1117009263874179124) (lf 1433767) (lf 1433767)) (node (lf 136354476007636) (lf 7674755344256643710998) (lf 136354476007636) (lf 136354476007636)) (lf 3293453)) (node (node (lf 1252030384833749010) (lf 100066027552796) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 136352328261814) (lf 8634058116775067467840) (lf 136352328261814) (lf 136352328261814)) (node (lf 123709622460577) (lf 1044936279760633894) (lf 123709622460577) (lf 123709622460577)) (lf 3211591)) (node (node (lf 6375596055) (lf 14227767336) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 9150621008329054142554) (lf 1613893) (lf 1613893)) (lf 199018786078762) (lf 3187075))) (node (node (node (lf 11074117765) (lf 16107266160) (lf 11074117765) (lf 11074117765)) (node (lf 7046832169) (lf 8855446056262632734764) (lf 7046832169) (lf 7046832169)) (node (lf 1744981) (lf 7231871355800711905300) (lf 1744981) (lf 1744981)) (lf 16712130743)) (node (node (lf 5435957261) (lf 16107044888) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607919) (lf 8043645207327418089526) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245001371) (lf 828753601639006240) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 5972959257) (lf 131951865233436) (lf 5972959257) (lf 5972959257)) (node (lf 434221) (lf 126458065109076) (lf 434221) (lf 434221)) (node (lf 15772442787) (lf 7674755358550294872112) (lf 15772442787) (lf 15772442787)) (lf 3391829)) (node (node (lf 53330676293657) (lf 1080983764853276712) (lf 53330676293657) (lf 53330676293657)) (node (lf 1035941177349128326) (lf 7231790286609372577804) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1941677) (lf 9328558104))) (node (node (node (lf 221195) (lf 1144050653854679160) (lf 221195) (lf 221195)) (node (lf 3020251149) (lf 1116992771199516724) (lf 3020251149) (lf 3020251149)) (node (lf 14967054547) (lf 7674728321559367811092) (lf 14967054547) (lf 14967054547)) (lf 136905708339416)) (node (node (lf 1812111379) (lf 1144040757645852696) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 1116992771199696950) (lf 1466531) (lf 1466531)) (node (lf 69825498701903) (lf 7674755349754201849888) (lf 69825498701903) (lf 69825498701903)) (lf 3227943)) (node (node (lf 18143888236557) (lf 9371999917527620468764) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292335) (lf 131956831289446) (lf 12819292335) (lf 12819292335)) (node (lf 56631493189671) (lf 1044953873154637912) (lf 56631493189671) (lf 56631493189671)) (lf 3318163)) (node (node (lf 1008911880453079184) (lf 1008900880973856812) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 42336231399437) (lf 7453205258689818394636) (lf 42336231399437) (lf 42336231399437)) (lf 17114652847) (lf 954848892238331932)))) (node (node (node (node (lf 548899) (lf 1105972) (lf 548899) (lf 548899)) (node (lf 10773096719422698307588) (lf 8855301941074556616748) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695943) (lf 7010438369321756573716) (lf 1695943) (lf 1695943)) (lf 132507057856721)) (node (node (lf 774704907278172292) (lf 11543085080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228259887) (lf 116553870311476) (lf 4228259887) (lf 4228259887)) (node (lf 1108007568218308758) (lf 8560009908611962896406) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3482023)) (node (node (lf 117108525670533) (lf 864776894657495068) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015642742935) (lf 136352327729216) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315872) (lf 8560289139485441769508) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3473719)) (node (node (lf 990879889489084556) (lf 136347495333928) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5033730115) (lf 8486511196778003169364) (lf 5033730115) (lf 5033730115)) (lf 1908841) (lf 3457393))) (node (node (node (lf 1597603) (lf 12886007872) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 1080958476085723180) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 7969714097152671875092) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 1695883) (lf 1008906378532012056) (lf 1695883) (lf 1695883)) (node (lf 62125695688745) (lf 1117012562409111604) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558297154224275530) (lf 6125039693076896153626) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244303)) (node (node (lf 12282159251) (lf 7822284264148849655836) (lf 12282159251) (lf 12282159251)) (node (lf 12819259563) (lf 9150593972437638709312) (lf 12819259563) (lf 12819259563)) (node (lf 1013431976446263456) (lf 7969930279830390702118) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342663)) (node (node (lf 12819112095) (lf 15704342568) (lf 12819112095) (lf 12819112095)) (node (lf 1459212463857246212) (lf 9150621011627589025888) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 15906726091) (lf 3383707))) (node (node (node (lf 13221798021) (lf 119856096297036) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 9371981911925203976236) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1531270608053633044) (lf 7969741118750436147220) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 2023655)) (node (node (lf 3288604689) (lf 981901273039798296) (lf 3288604689) (lf 3288604689)) (node (lf 132504104607889) (lf 9150449851752004452406) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253801626) (lf 8560036935707285307424) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 8043735265026314502172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956087) (lf 139652204838996) (lf 69823350956087) (lf 69823350956087)) (node (lf 15906660549) (lf 999903583229689918) (lf 15906660549) (lf 15906660549)) (lf 3539285)) (node (node (lf 87046201075363972919787536) (lf 1117015860944044072) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 7969660049559096819724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175161519) (lf 116557561364504))) (node (node (node (lf 1269899) (lf 819740897712504856) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 954868679756480564) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577716441) (lf 7969885233938512265236) (lf 16577716441) (lf 16577716441)) (lf 1941725)) (node (node (lf 12013707411) (lf 819740897712603164) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9371900852629469298742) (lf 1499191) (lf 1499191)) (node (lf 15101321435) (lf 828753601907441700) (lf 15101321435) (lf 15101321435)) (lf 3162411)) (node (node (lf 18143888187405) (lf 11543085096) (lf 18143888187405) (lf 18143888187405)) (node (lf 17114325151) (lf 136355146301546) (lf 17114325151) (lf 17114325151)) (node (lf 15638257891) (lf 8191291228506517274698) (lf 15638257891) (lf 15638257891)) (lf 3440993)) (node (node (lf 2885984291) (lf 1116987273641361452) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 8560027917512914272268) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 1144046262452601006) (lf 100059182333963)))) (node (node (node (node (lf 1204357) (lf 116557561364532) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 116559775957036) (lf 1368103) (lf 1368103)) (node (lf 62128917192781) (lf 7969669061156398088212) (lf 62128917192781) (lf 62128917192781)) (lf 1085497268139327664)) (node (node (lf 385035) (lf 100059182432280) (lf 385035) (lf 385035)) (node (lf 11879702699) (lf 131948912148532) (lf 11879702699) (lf 11879702699)) (node (lf 66526426865689) (lf 7969741119849947774998) (lf 66526426865689) (lf 66526426865689)) (lf 3227913)) (node (node (lf 116558232961156) (lf 981870486713958428) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653869361651925158) (lf 8043735284817523802176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025212113) (lf 8560081975002093977638) (lf 123710025212113) (lf 123710025212113)) (lf 3309887)) (node (node (lf 2214846491) (lf 1008906378532012072) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 8855491114249139077204) (lf 14161584323) (lf 14161584323)) (lf 66528037642281) (lf 3391859))) (node (node (node (lf 172037) (lf 14228217940) (lf 172037) (lf 172037)) (node (lf 1035927981531652230) (lf 8265096202707324796972) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 6493992585651732906004) (lf 14698586323) (lf 14698586323)) (lf 8121147495)) (node (node (lf 1433759) (lf 1116998268757737496) (lf 1433759) (lf 1433759)) (node (lf 62126769446953) (lf 1080990361923141684) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610379350227) (lf 972878684917268506) (lf 122610379350227) (lf 122610379350227)) (lf 3178773)) (node (node (lf 1677910037) (lf 9150449837458353291292) (lf 1677910037) (lf 1677910037)) (node (lf 12752142506) (lf 15033172044) (lf 12752142506) (lf 12752142506)) (node (lf 1892579) (lf 7969786166841337839658) (lf 1892579) (lf 1892579)) (lf 3342667)) (node (node (lf 14966579355) (lf 116553870311464) (lf 14966579355) (lf 14966579355)) (node (lf 1630279) (lf 5682263784414951669772) (lf 1630279) (lf 1630279)) (lf 15772246187) (lf 3506559))) (node (node (node (lf 1630343) (lf 1144030862645379156) (lf 1630343) (lf 1630343)) (node (lf 15772000427) (lf 9372026947921477763116) (lf 15772000427) (lf 15772000427)) (node (lf 121510599237829) (lf 7969786154746709934100) (lf 121510599237829) (lf 121510599237829)) (lf 1693419988264484952)) (node (node (lf 11879456909) (lf 1117009263874179096) (lf 11879456909) (lf 11879456909)) (node (lf 8855301943827497320592) (lf 123157516910646) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14832853205) (lf 855785095008075808) (lf 14832853205) (lf 14832853205)) (lf 3178785)) (node (node (lf 10537361555) (lf 8855392004271011168284) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 131956025983066) (lf 12953575607) (lf 12953575607)) (node (lf 15637979301) (lf 972885284000301124) (lf 15637979301) (lf 15637979301)) (lf 3391835)) (node (node (lf 106113677893777) (lf 1144046255204073512) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314768067) (lf 6272568601973985820684) (lf 129207314768067) (lf 129207314768067)) (lf 17114734799) (lf 139647037456408))) (node (node (node (lf 42334217805837) (lf 1008892084880637976) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 1080969471201902644) (lf 97318390243469) (lf 97318390243469)) (node (lf 16577667223) (lf 7969903248337021779988) (lf 16577667223) (lf 16577667223)) (lf 210015244697662)) (node (node (lf 14161207443) (lf 1008892084880736284) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8855446061760190873654) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967070927) (lf 8560036937906308562980) (lf 14967070927) (lf 14967070927)) (lf 3178801)) (node (node (lf 88521223397525) (lf 1053936877918584872) (lf 88521223397525) (lf 88521223397525)) (node (lf 35738356162593) (lf 139654620758136) (lf 35738356162593) (lf 35738356162593)) (lf 15638257863) (lf 3408231)) (node (node (lf 12013838499) (lf 819749695282135084) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 7969786150348663422988) (lf 6376005711) (lf 6376005711)) (lf 62129454063665) (lf 126452897726504))))) (node (node (node (node (node (lf 286725) (lf 11543863340) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 14027448519) (lf 972878683977744396) (lf 14027448519) (lf 14027448519)) (lf 1657386792259289136)) (node (node (lf 95117487743109) (lf 1144000075715018776) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907620) (lf 14630469684) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966907031) (lf 8191327227616722354196) (lf 14966907031) (lf 14966907031)) (lf 3187075)) (node (node (lf 29139004497941) (lf 7084324429206577840156) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015777091735) (lf 12885524544) (lf 105015777091735) (lf 105015777091735)) (node (lf 9371954918371161129118) (lf 8560081973902582349860) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797)) (node (node (lf 121506572230797) (lf 105557411659816) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115288670369) (lf 1035947767908483148) (lf 106115288670369) (lf 106115288670369)) (lf 15504007335) (lf 3441003))) (node (node (node (lf 1335431) (lf 131950724382772) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 131952938975276) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353681) (lf 6051252713483388846100) (lf 132506252353681) (lf 132506252353681)) (lf 679987)) (node (node (lf 1187979) (lf 126450682724376) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 1035944469373550644) (lf 12819226795) (lf 12819226795)) (node (lf 15101272277) (lf 972878684648833046) (lf 15101272277) (lf 15101272277)) (lf 3195149)) (node (node (lf 30238650343447) (lf 1116978477548339228) (lf 30238650343447) (lf 30238650343447)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709890961617) (lf 936849888703545382) (lf 123709890961617) (lf 123709890961617)) (lf 3227973)) (node (node (lf 4228112411) (lf 1116998268757737512) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8634085152666482901082) (lf 14161633475) (lf 14161633475)) (lf 136355549880550) (lf 3449251))) (node (node (node (lf 4630618117) (lf 15033524320) (lf 4630618117) (lf 4630618117)) (node (lf 7046766631) (lf 8634058105779951190060) (lf 7046766631) (lf 7046766631)) (node (lf 1728659) (lf 6494001592850987663380) (lf 1728659) (lf 1728659)) (lf 17114800375)) (node (node (lf 139277) (lf 15033171992) (lf 139277) (lf 139277)) (node (lf 91882494649641645356941328) (lf 1144050653250650164) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510733373595) (lf 7969732118148251156512) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 2214797333) (lf 123155772080156) (lf 2214797333) (lf 2214797333)) (node (lf 532533) (lf 17046683724) (lf 532533) (lf 532533)) (node (lf 15504007363) (lf 999900284157935664) (lf 15504007363) (lf 15504007363)) (lf 3260753)) (node (node (lf 35736342732825) (lf 1053958868151468072) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468229558850871362) (lf 6493920523659648335884) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 15906726061) (lf 9060024344))) (node (node (node (lf 145138219417604) (lf 1117019160754192486) (lf 145138219417604) (lf 145138219417604)) (node (lf 26941055131685) (lf 1008906378532012084) (lf 26941055131685) (lf 26941055131685)) (node (lf 990910679573217428) (lf 7674701299961603538964) (lf 990910679573217428) (lf 990910679573217428)) (lf 136905775456441)) (node (node (lf 936845490254913676) (lf 1053965465221333016) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 1499315) (lf 139650191573046) (lf 1499315) (lf 1499315)) (node (lf 1008927827197329564) (lf 999900283084193824) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3195173)) (node (node (lf 8043492070650799079562) (lf 9150593952646429409308) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140200686117047) (lf 131956428636256) (lf 140200686117047) (lf 140200686117047)) (node (lf 129757942939812) (lf 999913478834339920) (lf 129757942939812) (lf 129757942939812)) (lf 3211615)) (node (node (lf 1008894837821505680) (lf 94563100688428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8634058124478159274122) (lf 6051252709085342334988) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 17114685647) (lf 10470088732)))) (node (node (node (node (lf 548875) (lf 100064618266676) (lf 548875) (lf 548875)) (node (lf 29139809902627) (lf 8265006130714777223212) (lf 29139809902627) (lf 29139809902627)) (node (lf 14966972619) (lf 6124994653782087483412) (lf 14966972619) (lf 14966972619)) (lf 16175145169)) (node (node (lf 702640716170477700) (lf 139646432772120) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 16107044916) (lf 1433647) (lf 1433647)) (node (lf 1108007568621060246) (lf 7010483406417541988374) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3318163)) (node (node (lf 83417800140907063963435012) (lf 8855211860285916020764) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135802102669463) (lf 126456722931776) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332689952801) (lf 999900283352629284) (lf 53332689952801) (lf 53332689952801)) (lf 3359031)) (node (node (lf 121506572181645) (lf 123151745187880) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115221553312) (lf 1144034160575987788) (lf 106115221553312) (lf 106115221553312)) (lf 15503777959) (lf 3375473))) (node (node (node (lf 1597579) (lf 12214919222) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109426215) (lf 981879282807177260) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1080987069898670224) (lf 7010483405318030360596) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023603)) (node (node (lf 1695889) (lf 139646432870424) (lf 1695889) (lf 1695889)) (node (lf 1564847) (lf 1144030862041055284) (lf 1564847) (lf 1564847)) (node (lf 1794139) (lf 8191264178321450680342) (lf 1794139) (lf 1794139)) (lf 3326221)) (node (node (lf 1252030385236410391) (lf 8633895967397272535068) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16644513974) (lf 8855419045659984740416) (lf 16644513974) (lf 16644513974)) (node (lf 1013431976714764496) (lf 7453367402570055188518) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227975)) (node (node (lf 6375858207) (lf 14630469672) (lf 6375858207) (lf 6375858207)) (node (lf 11953868503918561476612) (lf 8855491117547673960538) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 199018785882154) (lf 3219847))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 9150593961442522431532) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 7305658332095684329492) (lf 48933972254741) (lf 48933972254741)) (lf 17114783975)) (node (node (lf 270353) (lf 16643981336) (lf 270353) (lf 270353)) (node (lf 106114751766673) (lf 8486367065097252634678) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 7453232291282698944544) (lf 120410684874907) (lf 120410684874907)) (lf 3490073)) (node (node (lf 10330573015638421454868) (lf 136349911810076) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 434205) (lf 128657088397396) (lf 434205) (lf 434205)) (node (lf 15906709731) (lf 8191291214212866113584) (lf 15906709731) (lf 15906709731)) (lf 3424597)) (node (node (lf 87045020344130017658339344) (lf 1117012562409111592) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 7305577262904345001996) (lf 1663051) (lf 1663051)) (lf 16175161575) (lf 1105944))) (node (node (node (lf 352267) (lf 1144050654123114616) (lf 352267) (lf 352267)) (node (lf 26941055082509) (lf 1144014369366392884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352199) (lf 7969876226739257507860) (lf 14564352199) (lf 14564352199)) (lf 136905708339384)) (node (node (lf 1812127763) (lf 1117021358502264856) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 1144014369366573110) (lf 1466515) (lf 1466515)) (node (lf 12913153249393756454942) (lf 8191291205416773091360) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260711)) (node (node (lf 15944730714125) (lf 9372062967922403770396) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 136354877866086) (lf 12819292319) (lf 12819292319)) (node (lf 13208400238713586335782) (lf 1044957171689521246) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3342687)) (node (node (lf 1008911880453062800) (lf 1035922479140732972) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 44535388872717) (lf 6125057699778824273932) (lf 44535388872717) (lf 44535388872717)) (lf 1144046262452797646) (lf 1116978478555529244)))) (node (node (node (node (lf 9518817198302440800260) (lf 1138740) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11611185315) (lf 9150449846254446313516) (lf 11611185315) (lf 11611185315)) (node (lf 1827023) (lf 7305586274501646270484) (lf 1827023) (lf 1827023)) (lf 132507057856689)) (node (node (lf 253969) (lf 954857684640038936) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 119852807847988) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 6272631657866327261206) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 85771907383428) (lf 10469408796) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505322647) (lf 139650862661696) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457250336) (lf 828755801064947750) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162431)) (node (node (lf 990878240020267148) (lf 139646432870440) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5033746499) (lf 8855446078252865290324) (lf 5033746499) (lf 5033746499)) (lf 66528037642343) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 1116998270033264704) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 1116987273641558060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6107603027) (lf 8560009907512451268628) (lf 6107603027) (lf 6107603027)) (lf 135255098540210)) (node (node (lf 1302663) (lf 12885426200) (lf 1302663) (lf 1302663)) (node (lf 62126769446959) (lf 1144034160575987764) (lf 62126769446959) (lf 62126769446959)) (node (lf 1558297154224275482) (lf 7453205266386399789082) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3260687)) (node (node (lf 12282224791) (lf 8265006121918684200988) (lf 12282224791) (lf 12282224791)) (node (lf 12819259547) (lf 9372026958916594040896) (lf 12819259547) (lf 12819259547)) (node (lf 1013430876934635680) (lf 8191291208715307974694) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162443)) (node (node (lf 14966595743) (lf 16107044904) (lf 14966595743) (lf 14966595743)) (node (lf 14295802051) (lf 9371981940512506298464) (lf 14295802051) (lf 14295802051)) (lf 130307900137643) (lf 3408255))) (node (node (node (lf 882795696851353733) (lf 136348770959436) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11745468587) (lf 8855491092258906521644) (lf 11745468587) (lf 11745468587)) (node (lf 1531272257522401300) (lf 8191102047635353419796) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 16577781943)) (node (node (lf 5436088337) (lf 1035944469373550616) (lf 5436088337) (lf 5436088337)) (node (lf 864788446912544912) (lf 12214435894) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990912328639266970) (lf 828759099197227040) (lf 990912328639266970) (lf 990912328639266970)) (lf 3277083)) (node (node (lf 10404368998033136959498) (lf 8265096193911231774748) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 123159932829786) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15235326117) (lf 1044939579503476798) (lf 15235326117) (lf 15235326117)) (lf 3178841)) (node (node (lf 106113677910173) (lf 1144040757645852712) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291179273090748661770) (lf 8191020978444014092300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 17114734823) (lf 119856096296984))) (node (node (node (lf 1400971) (lf 10469212184) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 1008911876090232884) (lf 130304007577771) (lf 130304007577771)) (node (lf 14967054487) (lf 8191246162823429537812) (lf 14967054487) (lf 14967054487)) (lf 1933532)) (node (node (lf 14161191059) (lf 864776894657396764) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 8855419040162426601526) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101321423) (lf 7674593222366639472676) (lf 15101321423) (lf 15101321423)) (lf 3195179)) (node (node (lf 2214830101) (lf 94563100622888) (lf 2214830101) (lf 2214830101)) (node (lf 140200551833759) (lf 139653681234026) (lf 140200551833759) (lf 140200551833759)) (lf 128108608643271) (lf 3490145)) (node (node (lf 2886000675) (lf 1144008871808237612) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 828753600296828940) (lf 1695823) (lf 1695823)) (lf 1144046262184165550) (lf 105557411561483)))) (node (node (node (node (lf 1335429) (lf 119855827861556) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 119858310889516) (lf 30239724216359) (lf 30239724216359)) (node (lf 12396644407632502292496) (lf 8559964871516177481748) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974947)) (node (node (lf 385055) (lf 105557411659800) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 136347495530548) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 8560036930209727168534) (lf 66526963769369) (lf 66526963769369)) (lf 3260681)) (node (node (lf 954848892909928580) (lf 1008892084880834588) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025212065) (lf 855785095410728998) (lf 123710025212065) (lf 123710025212065)) (lf 3350935)) (node (node (lf 2214846487) (lf 12885426216) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 9150639019429028773972) (lf 15235326147) (lf 15235326147)) (lf 16175145191) (lf 3252619))) (node (node (node (lf 303109) (lf 14630838362) (lf 303109) (lf 303109)) (node (lf 8486322024707295297670) (lf 8634031084182186917932) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 7010501419716539875348) (lf 14295916739) (lf 14295916739)) (lf 8121147447)) (node (node (lf 1695903) (lf 1144019866924613656) (lf 1695903) (lf 1695903)) (node (lf 62125695639569) (lf 1144040757645852724) (lf 62125695639569) (lf 62125695639569)) (node (lf 122610379350219) (lf 7969849208440028119066) (lf 122610379350219) (lf 122610379350219)) (lf 3195157)) (node (node (lf 48929945346069) (lf 9371810766343270563868) (lf 48929945346069) (lf 48929945346069)) (node (lf 12752142490) (lf 15435874380) (lf 12752142490) (lf 12752142490)) (node (lf 1925347) (lf 936849888971980842) (lf 1925347) (lf 1925347)) (lf 3391821)) (node (node (lf 12819095703) (lf 119852807847976) (lf 12819095703) (lf 12819095703)) (node (lf 179225630400578) (lf 5903624713299868942348) (lf 179225630400578) (lf 179225630400578)) (lf 129207851638955) (lf 9060024331))) (node (node (node (lf 2751668229) (lf 1117012563415990362) (lf 2751668229) (lf 2751668229)) (node (lf 15772016811) (lf 9372062976718496792620) (lf 15772016811) (lf 15772016811)) (node (lf 121510599237781) (lf 891813891221798932) (lf 121510599237781) (lf 121510599237781)) (lf 206716307161192)) (node (node (lf 14026940557) (lf 1144030862041055256) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564880016) (lf 126456051843126) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14832853149) (lf 882806692772347936) (lf 14832853149) (lf 14832853149)) (lf 3211553)) (node (node (lf 120407060603027) (lf 9150539909450900865052) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953575599) (lf 136354072559706) (lf 12953575599) (lf 12953575599)) (node (lf 129757943185604) (lf 936859785516154954) (lf 129757943185604) (lf 129757943185604)) (lf 3440987)) (node (node (lf 123705863938193) (lf 1144050653250650152) (lf 123705863938193) (lf 123705863938193)) (node (lf 981897982089117834) (lf 6493929530858903093260) (lf 981897982089117834) (lf 981897982089117834)) (lf 17114734767) (lf 85771235426332))) (node (node (node (lf 80999653353768227677749252) (lf 1035913683047514136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 1116998268757737524) (lf 130304007577765) (lf 130304007577765)) (node (lf 14967005383) (lf 8191264177221939052564) (lf 14967005383) (lf 14967005383)) (lf 1720444884563509310)) (node (node (lf 12013756563) (lf 1053928081825529884) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091763) (lf 9150593966940080570422) (lf 105015777091763) (lf 105015777091763)) (node (lf 17114587355) (lf 7969759141945038684196) (lf 17114587355) (lf 17114587355)) (lf 3211569)) (node (node (lf 88521223397517) (lf 1080958476085461032) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362477601) (lf 981901273039798348) (lf 4362477601) (lf 4362477601)) (lf 15638257831) (lf 3424615)) (node (node (lf 15235063971) (lf 8633895976193365557292) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 855785093665898508) (lf 5302214727) (lf 5302214727)) (lf 202317723664464) (lf 136348770959400))))) (node (node (node (node (node (lf 548869) (lf 1008900883591462956) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 864785691555921964) (lf 15235113123) (lf 15235113123)) (node (lf 14966989007) (lf 1044936278015803404) (lf 14966989007) (lf 14966989007)) (lf 16175177961)) (node (node (lf 95118293082253) (lf 105557411561496) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 15033172020) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16577716375) (lf 8560262109091584475156) (lf 16577716375) (lf 16577716375)) (lf 3195139)) (node (node (lf 46731190542357) (lf 94568469331996) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802505339063) (lf 116561118134336) (lf 135802505339063) (lf 135802505339063)) (node (lf 1843297) (lf 855785095276511268) (lf 1843297) (lf 1843297)) (lf 3473717)) (node (node (lf 88521223348365) (lf 426024) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272048) (lf 1053962166686400588) (lf 106115624272048) (lf 106115624272048)) (lf 127008828350631) (lf 3457387))) (node (node (node (lf 1597575) (lf 136348502523956) (lf 1597575) (lf 1597575)) (node (lf 10846928735012546469922) (lf 136350985551916) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 131956429430990) (lf 6125039689778361270292) (lf 131956429430990) (lf 131956429430990)) (lf 1666396739890462770)) (node (node (lf 1187975) (lf 128649974415384) (lf 1187975) (lf 1187975)) (node (lf 1433771) (lf 1053958868151468084) (lf 1433771) (lf 1433771)) (node (lf 16711885013) (lf 7969849206241004863510) (lf 16711885013) (lf 16711885013)) (lf 3244301)) (node (node (lf 10256632915856673923090) (lf 1144000075715215388) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 12886417590) (lf 9371900858127027437632) (lf 12886417590) (lf 12886417590)) (node (lf 123709890961569) (lf 972878685722574886) (lf 123709890961569) (lf 123709890961569)) (lf 3342661)) (node (node (lf 6375596059) (lf 1144019866924613672) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 9150593986731289870426) (lf 15235375299) (lf 15235375299)) (lf 1925227) (lf 3473785))) (node (node (node (lf 4630683653) (lf 15436144742) (lf 4630683653) (lf 4630683653)) (node (lf 3288670245) (lf 8855419034664868462636) (lf 3288670245) (lf 3288670245)) (node (lf 14698569923) (lf 828753600833699860) (lf 14698569923) (lf 14698569923)) (lf 16712130791)) (node (node (lf 2214731789) (lf 15435874328) (lf 2214731789) (lf 2214731789)) (node (lf 106114751783085) (lf 105565330604086) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245066955) (lf 8560027928508030550048) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 48930482233365) (lf 126454307012636) (lf 48930482233365) (lf 48930482233365)) (node (lf 532525) (lf 119860995244116) (lf 532525) (lf 532525)) (node (lf 15504007331) (lf 1044936280431722544) (lf 15504007331) (lf 15504007331)) (lf 3342673)) (node (node (lf 53328528777241) (lf 1080980466318344232) (lf 53328528777241) (lf 53328528777241)) (node (lf 15503777987) (lf 828743704692031500) (lf 15503777987) (lf 15503777987)) (lf 1974509) (lf 2684551179))) (node (node (node (lf 145138219417616) (lf 1117021359777448042) (lf 145138219417616) (lf 145138219417616)) (node (lf 26941055131661) (lf 1053942375476805684) (lf 26941055131661) (lf 26941055131661)) (node (lf 972894631594852500) (lf 7969849205141493235732) (lf 972894631594852500) (lf 972894631594852500)) (lf 136905775325369)) (node (node (lf 1204243) (lf 1080987063388209176) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1053942375476985910) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1044936279357980704) (lf 1826911) (lf 1826911)) (lf 3309861)) (node (node (lf 1286173) (lf 8634112140179386712092) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 136354475212896) (lf 140200686117039) (lf 140200686117039)) (node (lf 1892455) (lf 1044949475108126800) (lf 1892455) (lf 1892455)) (lf 3244383)) (node (node (lf 1008911880453079196) (lf 954857684640104492) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 44535388921925) (lf 6125039685380314759180) (lf 44535388921925) (lf 44535388921925)) (lf 17114685615) (lf 10470121500)))) (node (node (node (node (lf 286739) (lf 105562176487476) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 8486367059599694495788) (lf 29140078370853) (lf 29140078370853)) (node (lf 1695947) (lf 6493929535256949604372) (lf 1695947) (lf 1695947)) (lf 16175145137)) (node (node (lf 774698310208405636) (lf 94561490010136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288719403) (lf 16643981364) (lf 3288719403) (lf 3288719403)) (node (lf 1108004269683425430) (lf 7453205264187376533526) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 9371720694350722990108) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015642841239) (lf 128655746220096) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 1044936279626416164) (lf 53332287299617) (lf 53332287299617)) (lf 3408183)) (node (node (lf 720662262378037388) (lf 126450682724392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1597507) (lf 8855419056655101018196) (lf 1597507) (lf 1597507)) (lf 135805189808295) (lf 3408241))) (node (node (node (lf 1335443) (lf 1116992772206690358) (lf 1335443) (lf 1335443)) (node (lf 10847144912193109418018) (lf 1035922479140929580) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1080987069898670224) (lf 7305631310497920057364) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 1859795)) (node (node (lf 1302667) (lf 864791188308672536) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1008926169741606964) (lf 1450033) (lf 1450033)) (node (lf 52232909905995) (lf 8191291199919214952470) (lf 52232909905995) (lf 52232909905995)) (lf 3162383)) (node (node (lf 1252030385236402194) (lf 9150404801462079504412) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 136352328261814) (lf 9371927879724791709760) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764448) (lf 7674755353052736733222) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260743)) (node (node (lf 10805829787) (lf 15033172008) (lf 10805829787) (lf 10805829787)) (node (lf 1459208065340948484) (lf 9150666044325327929434) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 1630361895557480490) (lf 3416479))) (node (node (node (lf 11074183301) (lf 17046757502) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 9371954890327439704108) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531272257522516036) (lf 7453232284685629177876) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 2089207)) (node (node (lf 401425) (lf 17046683672) (lf 401425) (lf 401425)) (node (lf 132504104607917) (lf 8633941017687197483062) (lf 132504104607917) (lf 132504104607917)) (node (lf 999920078253867210) (lf 7674593220167616217120) (lf 999920078253867210) (lf 999920078253867210)) (lf 3162395)) (node (node (lf 1269787) (lf 139648446742556) (lf 1269787) (lf 1269787)) (node (lf 368669) (lf 131955623329876) (lf 368669) (lf 368669)) (node (lf 15638225093) (lf 909831590682116158) (lf 15638225093) (lf 15638225093)) (lf 3473749)) (node (node (lf 87046200935750735069642768) (lf 1144034160575987752) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 7453151215494289850380) (lf 58829979623499) (lf 58829979623499)) (lf 17114734827) (lf 1138712))) (node (node (node (lf 614411) (lf 774704900767711256) (lf 614411) (lf 614411)) (node (lf 3288702989) (lf 12885426228) (lf 3288702989) (lf 3288702989)) (node (lf 14564352151) (lf 8560172037099036901396) (lf 14564352151) (lf 14564352151)) (lf 136905708208312)) (node (node (lf 10134659219) (lf 1117024657037197336) (lf 10134659219) (lf 10134659219)) (node (lf 3557072917) (lf 8634031089679745056822) (lf 3557072917) (lf 3557072917)) (node (lf 12913288357932669026334) (lf 8560262115688654241824) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3309863)) (node (node (lf 1946378261) (lf 94561490010152) (lf 1946378261) (lf 1946378261)) (node (lf 17114325175) (lf 139653412798566) (lf 17114325175) (lf 17114325175)) (node (lf 108203214755541699262988326) (lf 7674755370644922777670) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375457)) (node (node (lf 1335331) (lf 1053936877918650412) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104460) (lf 7453223273088327909388) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 1144046262452797614) (lf 1116978478823964700)))) (node (node (node (node (lf 1106053) (lf 9328754740) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 9371810775139363586092) (lf 11611185285) (lf 11611185285)) (node (lf 1712209) (lf 7453160227091591118868) (lf 1712209) (lf 1712209)) (lf 132507057660081)) (node (node (lf 385041) (lf 1008900880973791256) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 123151745384500) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769429) (lf 6493992586751244533782) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 954848892909928580) (lf 85767007666204) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968320663) (lf 954868679756578880) (lf 135801968320663) (lf 135801968320663)) (node (lf 1585320401054597152) (lf 828759099599880230) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3244351)) (node (node (lf 990879889489035404) (lf 12214255656) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13356277955) (lf 9371954912317672259668) (lf 13356277955) (lf 13356277955)) (lf 62129454243881) (lf 3506545))) (node (node (node (lf 1089541) (lf 1138764) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 1144008871808434220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5704933443) (lf 6125057704176870785044) (lf 5704933443) (lf 5704933443)) (lf 2023543)) (node (node (lf 1433735) (lf 1053947873035026456) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 1117015860944044084) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224209946) (lf 828753601236353050) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3293455)) (node (node (lf 819742003734659206) (lf 8486367050803601473564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12819194011) (lf 14227767372) (lf 12819194011) (lf 12819194011)) (node (lf 1859683) (lf 8560226090190170095654) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 10671579287) (lf 16643981352) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 9150666047623862812768) (lf 14295801989) (lf 14295801989)) (lf 15772442827) (lf 3441023))) (node (node (node (lf 1237127) (lf 1117009264881107028) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 9371999926323713490988) (lf 129204361732267) (lf 129204361732267)) (node (lf 119311307530437) (lf 8560036929110215540756) (lf 119311307530437) (lf 119311307530437)) (lf 2023607)) (node (node (lf 5436219409) (lf 1053958868151468056) (lf 5436219409) (lf 5436219409)) (node (lf 1080969475564880044) (lf 116560447045686) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 999919527894007962) (lf 7674638256163890004000) (lf 999919527894007962) (lf 999919527894007962)) (lf 3293467)) (node (node (lf 10671595675) (lf 8486457122796149047324) (lf 10671595675) (lf 10671595675)) (node (lf 96114251527134608588390430) (lf 126458467762266) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15906709701) (lf 909834889216999492) (lf 15906709701) (lf 15906709701)) (lf 3277145)) (node (node (lf 123705863954589) (lf 1080992560946429992) (lf 123705863954589) (lf 123705863954589)) (node (lf 99740291233317385788735498) (lf 8559955859918876213260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16175128783) (lf 136348502523928))) (node (node (node (lf 1663115) (lf 954848888546885656) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 1035933474257109044) (lf 95119232770189) (lf 95119232770189)) (node (lf 16577667271) (lf 8560181044298291658772) (lf 16577667271) (lf 16577667271)) (lf 2089087)) (node (node (lf 10403111059) (lf 10469310492) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578662) (lf 9150566945342316298294) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114603743) (lf 7969741127546529169444) (lf 17114603743) (lf 17114603743)) (lf 3244331)) (node (node (lf 2214830093) (lf 954857684640038952) (lf 2214830093) (lf 2214830093)) (node (lf 9371810785588483047582) (lf 136355548954736) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 128108608643239) (lf 3514795)) (node (node (lf 11208532131) (lf 7084369473998944649260) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 8560036924712169029644) (lf 5436465227) (lf 5436465227)) (lf 1144042963649282222) (lf 1105960)))) (node (node (node (node (lf 1597573) (lf 119856096297012) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 123156845821996) (lf 56628003282983) (lf 56628003282983)) (node (lf 12396716465226540220432) (lf 6051225691885624573972) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 974931)) (node (node (lf 647199) (lf 426008) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 139646433067060) (lf 12819243183) (lf 12819243183)) (node (lf 1549291054346960920) (lf 6494019608349008805910) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3293449)) (node (node (lf 116558702747780) (lf 1035913683047710748) (lf 116558702747780) (lf 116558702747780)) (node (lf 9076626847213796245654) (lf 8486457142587358347328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025179345) (lf 882806693175001126) (lf 123710025179345) (lf 123710025179345)) (lf 3547567)) (node (node (lf 4228128799) (lf 954868679756480552) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 9150666041026793046100) (lf 13624729795) (lf 13624729795)) (lf 16712016103) (lf 3375481))) (node (node (node (lf 565253) (lf 14630871130) (lf 565253) (lf 565253)) (node (lf 26940786663461) (lf 8855392013067104190508) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916691) (lf 7969732111551181389844) (lf 14295916691) (lf 14295916691)) (lf 8523800679)) (node (node (lf 1695919) (lf 622616) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 1144042956669141044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122610379350171) (lf 6125057710773940551712) (lf 122610379350171) (lf 122610379350171)) (lf 3227925)) (node (node (lf 2214797335) (lf 10469605404) (lf 2214797335) (lf 2214797335)) (node (lf 12752076954) (lf 15704342604) (lf 12752076954) (lf 12752076954)) (node (lf 1859779) (lf 1044936280029069354) (lf 1859779) (lf 1859779)) (lf 3178833)) (node (node (lf 14966579351) (lf 123151745384488) (lf 14966579351) (lf 14966579351)) (node (lf 1468229558850871362) (lf 6051198665889813790732) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 1062978719843958954) (lf 9060122635))) (node (node (node (lf 1188972293469110276) (lf 1117012563684425818) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 15771984035) (lf 864791188308672564) (lf 15771984035) (lf 15771984035)) (node (lf 119311307415701) (lf 972878684514615316) (lf 119311307415701) (lf 119311307415701)) (lf 206716307161176)) (node (node (lf 11879587985) (lf 1080983764853276696) (lf 11879587985) (lf 11879587985)) (node (lf 1080969475564863632) (lf 128655075131446) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101305045) (lf 891813892027105312) (lf 15101305045) (lf 15101305045)) (lf 3244321)) (node (node (lf 14698127515) (lf 9371900838335818137628) (lf 14698127515) (lf 14698127515)) (node (lf 12953575583) (lf 139652607492186) (lf 12953575583) (lf 12953575583)) (node (lf 129757943185572) (lf 972888582535184458) (lf 129757943185572) (lf 129757943185572)) (lf 3473755)) (node (node (lf 123708011454621) (lf 819749693805723692) (lf 123708011454621) (lf 123708011454621)) (node (lf 1053955576127045770) (lf 6051225687487578062860) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17114685671) (lf 85770967089180))) (node (node (node (lf 81000833945388945089052676) (lf 1053928081825431576) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577741) (lf 1144019866924613684) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967005335) (lf 8560199058696801173524) (lf 14967005335) (lf 14967005335)) (lf 17114783935)) (node (node (lf 14161240211) (lf 1116978477548240924) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 9371954895824997842998) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967070879) (lf 828759099465662500) (lf 14967070879) (lf 14967070879)) (lf 3244337)) (node (node (lf 121506840682651) (lf 1116987273641295912) (lf 121506840682651) (lf 121506840682651)) (node (lf 106115691389105) (lf 1008922871206674508) (lf 106115691389105) (lf 106115691389105)) (lf 135805324288199) (lf 3457383)) (node (node (lf 11476983971) (lf 8855256905078282829868) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 882806691430170636) (lf 6375989323) (lf 6375989323)) (lf 202317723664432) (lf 94567328546860))))))
set_option maxRecDepth 524288 in
private def p34242 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15c09b409180e202426bbc0731aed059603981648b43191c2d04d7580b235d2769c2ad1c793b460a581ce9ca3394402f4ecf8362381e02b8e069d9b01ac075816902a13a162878e849d97152401a4ec98b82186a763c0d9011b01c40464ec580ae06c409b4beb97d605ac0b48bce97d72fac0b68c309d870a4c069837b057d391e0d282f51c8d3b06011803107953afe295842e9d7b141422084d49d7717141434eb99c521c6e3b5871a8e771c7439d4eb78d461b3e3d586ce9d6b01a4064826d008601f2759c07303763a9a758c175039d3abe07880349d5b01640d88309026d3aae0d880c08deb1bd412946b5854e17da051c6b501453aa6071840501813a9e0718ea5880e0302347c68f01013a8e1bd81cc9d430f3c4d64e9f80da38d274ec7290d2d3a6e037868d1cf53a66368872a9d2f1e6c3bd48d791ae074a6f9c2951be53a560718e909d271cac39bc7ad0e6d3a4603a829b01810f8603b83e08d5f028c35787ab0d2e018c0028df49d1f0b440604e2181be0792396c0a31c4204a2359c0a30d5e1acc3d5879d0d2e1cb4746c0611d17001c1de4e89894a0ee21f2c07707c93a1e02c829d01813a160338e839c72074a73fc1a500d639fa740c2f50ddd39fe07682f51c6939f601c80809cf70fdc715468b819e10042b4868a9cf3028c3598e778d36018a35cc6b9014539d609f81289b3314346cc4e738d361d0a345c24b0d1539c635780a29beb37d41144e6f8cd20caa3cdc7af0f36189a736c61905b939ae120803d00bd1bfe34d86fe9cd304fc066824305221bba733c03f00c1381628684208ddf38a43b586ef044e003c0028e049c531a7c3648e288e331e2c38c4e658c320b62705c0a31c16074a731c6c50da5383e00a80a31c1e1a1a37cc76b0df1398615085f69cbf02fc21747258f3a1c9272ec60f1b35396e0778df69cb30e2c19847338e3a1cca72bc1871b5d1a3e34780a29cab012c13b8e5383f20862358c6b1014538460518e1102a1366605184211b321aba728ce390399385e0fb8e169c9f19641964e4d81de015c0de81369c97031403e80611c931a6c3534e4781da049a3c9c0590f25391621a844e849f01b412748d78d8a1b7a453c7470e3a1ab2355c6f90ed61aaa045c07101b609ec045487f90fe229c5538107124121fe43f81050212256243fc8d7021621fa721c29d04691a5621a849b0d291e4e14e87929c8318e432e475b8f5e1d6a218c5130862197a3d1c7a50f451ade35b80a28e971ebc3a54e3f83be0e2a3d8c7b30f62378235ec6bd0f5a1a6271ec409018138ee20a85049bef015c0de8df68deb028c70786f48de71eac37946eb8f3a1baa71cc6df0d371e7434d4e37827e073271ac0a31c4204ba719c0e10a5607aa352c7ad0d49022e025808a9c3b1eb437a46e983be0e32347c6af0f561a8a346c73301461a3c35c46858dd21bbc342868d0d2e1cc470e4e318d66028a345c0a30d5e1acc342868b0d2e1cb470ece1d00c538be3ce872c9c5b07d41144e2b872a0f12714c05f0006049a713c6a50f5a1bf2712c07708060302711ce210145387e70f80a28d8b1e743624e218d8a1e743594e1f8d6a15fc09347018d1a1c0270ec007077d1b063d586c09c3700f4066813f1c33017c6f8c0a31be21a5a70bc2a900b20c0c11a46d58f161b52700ce010dd138560d181269c271eac37446d18f5a1b42394c7ab0e5138463688e0f8f5a1ac2706c6db039d382e6f886da9c1302a416a4e0781de04da363c6c70f161bb2702c12700be380e3608e018f561a5a6ffc6dd1bfb1eb435e4dfb8d1a1bba6fcc7b50f071ebc3c14df7860a04da6fac6ef01461a3435b4df383ea089a37dc2bf01461bec6f8c7ab0d5d37be02c82a90f2707dc11a46938d261e4a6f6c6390cf635ee6bd865a9bd7007c6f4c0330431379e246848f0822362a6bfc6391afd3796253866e8407080410186348d2b11443a8865f0d2a1ea26f1c1c70a25378631c867c8e0b1ebc3824ddf81c207a26eec64b064a19ba6edc6390cbd37666d280349baf1d342284dd58c8219f2386c7b30e19374e288874b0f5e1dc26e8c43508a11d363d2874c8d9b1a543664dcf8cd214d23acc7b30eb116862d0866a8d23077c29a42f98d221c4417c4dcd867a0cfc17582609b970e2c6e4c2d3059603026e3c207054e09826e2c2a304c1370e33c85fd1b831ec43d9878c8ee71444218c7a30f4a1dca213c427015a10c26dfc64106a60bda6dec59b12e536ee00d8031077136e60fd81f9068136de19e834100ea07e415282609b6b0d8419e4db381e60452248c39f092136c603b840b073e0f926d7c0ef02291c563d587149b5b02b405e81e49b57016c32983ca9b531cbc2bfc78b0d8d15d61e585750afe18d26d3c0b3017200d26d2c1fb03fa18d26d1c6490cd5368620a80c09b3f18a4317848c8ec706c40f241ed8f561d8a0f3c1ed0152079a6cec6450cdd366e06f838505b936663d5873e9b2f0a842fa449180ee102c1ee448b892218ac2454d958a5219d26c9c51b0ce936460da81e50a3a19d26c7c48d0916194c6c64d8780ee0e646c34d8d880a362e02d8397079536260da8523080e14126c3c40307b936161e785ac9b070f3c25c4d818b1a35d26bfc65d1afb19ec6bdc79f1af31ecc3d84d7781fe059221fc63d0cbd10f621e843f006935d60ff82a30479) (ReplayFast.packedGroup 6 0x2f4c0a18bb8a04307ac254901f864e19ba80ec05b0915406e07080d917a140661fc8f710785405e132824ea02b00e41f4807ea02712c41e946ab84ce1aaa808c04f0235403e351807c8d5701f4355824ea01b068c0768150a01739cc20f50099c9201f2803c52308513bb60238eeca00b01d415280c0a007361c5e746bd889a1af4030500181d203b45dd46bd8d7a043a7ffc05300693ff60f98269049d3fee2a28ff98caa18d27fbc0ad01561a042f94ff5851e07cc13282509c4f0fa413680811c4e0b027eac40b1fa93fce0ce8e239c4604b27f8c61f0cb51de62d58351049a0cea30ec7610f761d7c3bc85a90c3a19e216fc27f01b6023a16bc2df01560b5a7f7c389031219d27f6c35b1fd70b9419d4f0f871a3c3c29a4fe9844234727f3c5130eea1eea7f2c74d0f6d3f8e26f86749fc3137c2314fdf8c96168c3364fdd8882134208cc11f003604627edc2a506ed3f6621d84629faf170433a4fd5873e0f2a7e9c5cb0ce93f462e3861a9f9f171433a4fcd809a3f2e1cc83b89f27168c7c94fc98b8e19d27e3c5a30ab93f1627485129f87136c21d84649f8310ec2344fbf82be06527dec65709253eee32b831c9f7310e42334fb78c5e157c2ae805307360ee27dac43908c93ece27086749f63136433a4faf84b60d027d6c1df07113eae29f855c9f5313a425b4dd79bae1d727d3c7a10cbd3e9626e8fa382be13427d0c5410a7e00d27cfc43b099d3e76037806d0b593a3e1648e8e9f37177406041d783ba075c0604f998b8619d27cbc64f0d053e56167838a9f2714f42af4f9184b60cea7c7c1f904c13e361b0868306760a9c20a85f09f171e8c3c24f89855e070c1c54f878eba3e163d1865e9f07101c21280c09f0310d425c4f7f8e6238bc6fd8e31001608a27bec07101b203027bdc01b04313a5e74b856c9ef301340464f778d4a1caa7bac3951ee70efc7b8ce9d00c53a960da80e11d491e663cc8da9025d3dbe0b9807c9edb0a4c1bd83549ed700fc067824b00c53da6149837b0d6e1c6c1aa4f6789c2065a7b2c03f077e3d8e74e80609cdb0a7c1bf8e6c9ec313640b28f5f803602327aec0f71d893d6e27d8f598882133a264c4c91aed3d5e05680ab1dde150c2f94f0580fa3c140e74f55836e04da728c37b033e39427a9c1a905ea049a7a8c44109b213cc2674ea9852a07d47544f4f819601141f680809e03170c7804f4d85b202fc2154ecb83620e0c0f54d738a4a19d26b8c54b1d9535be6b883fb080235ba6b8cd7307f235c27a5c5830b1218d27a4c13b027e30c27a3c0df030e3d16024808c9e8701c40ca4cad99560fec6564f4189c619d21d0c3a3074218d279fc7330779384603682971c211bd603682970de9391e17a8e470d8e089a79ec39d07713cee20283ca9e7310e42314f3784fe023a108c34d04213c8e06d8f229c0307c47358e01044d39b60718e6c9e6b0fec39a4f3380ae06f40604f318a4607aa797c64f09ee1a0a796c03907da3cae0308f299c9201fa793c6a10e8e1082792c04f1b5d3c8e13d804b011d3c860df81369c1b1b047064f1f8a7a157278ec2a105a93c6e150860f05b13aae02b8eaa8c2f185c33a4f1984fa19d278bc0bf08513c561bb8f1385ca0d02788c5c905110d7e1af80c09e1f0a7c0e08ea69b4307046d04f0d87220ef2785c5d101813c262e282889e0f014c1dc4ed3837a015c7694f058d4a1b7277ec4151df93c0e18a830f0c6936861568da09e0314f42df4eff9ce6107277ec6811ddd3bee36781529df30fb403f4ef78a1e073a77ac4050851184e30986749de70e5c1dc4ef18e6a1ae434b87331d16018a777c2ad0be93bb6226810e9dd736e410c4ee982ce0472773c16702293b960fa86f304a53b8e14086749dc3104c6c54edf87220efa76ec381064d3b6e20980c083fb08640fe85be9db31a0476bc2ad06ed3b563608e149d8f03740474ea980fa1aac1284e9b81c2079273fc18b0ce90e761ce839b0c6939f60258281011d39d60d387349ce3017c7018e149cd31dd42884e4b8236138c0c94e2b81c210a270dc13f1c29381633485a48f6701240c38ec68643195c18d4319863218b4190468f80d21a3a2bac05b0ae91a2e148868a8f5f0ff474d47ad833a386a3d5c0d108391e961fd8e048f3b0a6473f479987fe38aa3cac0691c951e2e02d8ea88f0f067473a4781833a39a23bfc3f9077d1df60348e7c82a301ac0a8408180d20202128c06d04a1054e035815282ab01ac0aa407d80d201f21eac06f07a90f4e03783d280ff01a403f425380da094a1ebc06f07ad1dde3d2877c8e231e94388473d8f5e1cf200ac79d00291afe3ce86be8e6b1eac738471f8f561cd2385c71f0e151dd63bb87748ec31ddc3b047518eee1d423bcc7950f0d1db63ca877e8c4f1ecc313476b8f661e023b4c7b30ef11c7638e876c8e8f1c743a347278e3a1c9a373c76b0dcd1d5e3c587688e471e2c3ab46e18f161b82343c7ad0d0d1b963d687228d131eb437246278f32189a00ac68900291a1e34380149ca303347284e1581da3852766c19b1d99390e02c8e429bcb19246f24dc780ea371a6e2c0751b890f7603b83dc812701c4049408f80e2023a6c0c0591b0108d602c823487bf01dc1ef43e380ee0f8a11ec059047908e602c8238846f016411b423b80b208ea130c07504c10f2e02d83ca826f)) (q (ReplayFast.packedGroup 6 0x6748a8c0e90251453e0d58128a29b077c3f4514b8a5610a28a4c5c70b960b6a8a3c6750c2a0b628a2c0e90d2e1b043c3514382e6031c03f51418cae0c8a89fc4e31f693ade0238eb6a27b18bc234513b80b601643298590a2730bd43c051378ca6124a89ac26d0101435e29590d6a26714ec2ae46b98d7244c638e84eca25f18cc896c62d092544ae0678243052244a639a872d0d2e000c02f51278c3210aa892c1f51be938b614a8e2c9c03090470051238f623902890c5c90ce9447e322866aa23b02dc05382dca2370d6c71f51198cae436288bc4cb217944563978e2f0afe38c40048128a22714ec2af51118c5e18a4247510f8b4a14ec2b1510d85ca4292885c2991d011fb61a687eca2131b0409351078c7219e2882c38103d544061ca83d2a08b068c82250f989b619d2879c45b0ce943ae3d481c30eea144a870c0b5014e07ac8384c8b8b820f7a18cc66521b6198c334805900ae0c64172831e863302d418c80a703d6199486d866900b2015c870882d1996322c67282f51db2336a86dc3190cca1f342538023002e046c05a80a703d6438441c881321b61fda7b9c013000a3dca86dc10921b5434e322866c86330c643e64e0f8b8e1572616c2cf07190c66332805900ae30b43348e0f06b60c62838c05721dd383e33284a7185a44048384123824a048c70750718cca30b4334805900ae008c00b8c990276046c6234f778d2e1ca41de4cd99eee01fa616cc2d19a3192c192866c985b19944168c2d00b2015c01180170c92129c41c8813023604246688c0c985b016402b8023002e1924253866d10721fdc409811b0212334462b824b027e31141c28c2c99a31fdc11090ea8ccb368c3fb8cd91bba43cc02c80570046005c3e6882d20be19948698cd119360e0409d90f920e1440e084845499b33364193905e99b343cc32587f70cd61f3405a80a703d602dc66882430b46438416e8cd8a203434c3fb50ff9cd61a5c1128734a1e719248794f6587223d92869c59f21a543f637f82c0a1f7090c0a48c3aa1eb192487a4cd180b2015c64d813f19a143e687a811aa1e302e405390f0a1ef016402b814302923032879d0f321eb016c02b8439091d43ce3e6883909322102878c5a3085d43be877813f028a3042877cc2b0276322a363c22f0d8e04ba876c023002e046a875d0d1108d439631f90e4a1d319243364e699cd21eea873c64121cb14443b790e39af219e260cc13f028a3062870c8330f9a072c42050df84e20b52855c36107151fa63f490aaa1bb137433a50db80b230d41228c26a1b30b941914cf5848a33d286bc0b9014e10a267fc243048233fa86ac7f721a720b41108846a1a3016c02c90cf8a761642746c69d0e5e3a327b6c19f1ed91a163428228a1770b9419e4eb78196069c0b684b11df23adc85d50cd823604542718462a197107473bce770e85432600f8027005a00cc21e8466a18f369c1e550c588260f2a861c5812099430605e80ad03d542fe05680ab0d0217da85ec39907b942ee075816d02a51b5e10182348d57099c36b81510006003c35546d78dae1b5437c86a9049e001403e50b989620552355c28f0d5542de0d586b6a16b110c1d38634a1670a5411750b1835204ba857c6352103103c2db83a707bd419627b8f2f094a41e483290810a5a3b3c18784390912118c6c685830c6942b60eb90a0a1571f043e8810b0f911fa685587df02121fa2855c107020a2062854c059046e00ac06050a78c76196a852c4392147195c31a50a189c214c284fc65106ca1a0a84ec441099e3f542494df98366401230ec4e90c3a188430f85a91bf219e230ec4e90c3a425284dc6390cb542663398193032201240474fcb8abe15740298fcaa12f195c244509589d212ca849c5390b5142460268092a11f0abc2ff486590ca165c3fe508d88360f3c6ae508b8c86088474b508980ee01cc26e84d2a10f191c3365085805608d2841c4a920bd420621c84f70c9e123283fcd790cf541f608d8194a0f716fc2e085f4a0df01c403a85cb050d41a60388075059e41a25f7c07100e641ba03dc07b079e2fba83cc4df094a3ed283bcc2502d62efa83ac4d903c941ce2cd865ca0df13840ef819290370f3c25947eb893237423e9c07700e6136c83747c38f861fac3e5810b0fa51fae083810510351f0e3e187e102121faa616cc2718160bd41218c2d06fe30a2838d07102860bd462950718286319a3a9c3cf0b5d1c2e38587529c9701c4014801900e6392c0c7506f88761352836c7bb0eea1452835c5a30cd515ce2b98634a0d317241434f7587fa3dd2833c44109fa135a17cc2f90f6d419627b852ea0c713a425a506180720184724877ca0bf1924337505d8162029416c468d8d1a0ef282dc2a303fe08da82cce6720af380c0935055853a4132829c04d011d414631a82070681413e036828f0d6d41360fb8236a0970e6c21c83b8a093038c216504781be0e1416a504581da1cb2821c06f07fe1cd2820c24b1a5540fe14c81ad1c6140ee024903aa07b050c096503b81b609cc04750398c7e19ea81bc0df206b06cc060503381be40c60da80c0a05f301c0208c628f631ec43cf502d886a12d280ec05720393e8e2208fa2a05740140608073068140a61f483e717954086810832ea04f17fc812c6930f4d408632481b320413d8e7b183bca047) (ReplayFast.packedGroup 6 0x2aac1a6895c92c70964938824d079a2484167840f24c60f7c8f28593074e10a4070838b066618d431b865d0f421e0c2d78539154a0d344ab492d8b4649c493182712102157a47ec96d16e625b45458fb104b2437433a9271098a0d344b5896312ce18e424b880f059e487c9319157125a164c0e182e3213623f41c5879f04420d4438682f6a2af103c93191e50b26105c8ab909a92db3ec412c824d21ba0f348f6867509820d349389223059e103c93183df23ca164c1d3842901c20e2c1a883330c6a18dc93687a10f6a197433d896ca4db1e0c2d78539128d488e1a6926d244549c6935803124df103c1ef526d849a0f341a6840f1ee60f7c018926a9ee73dcc8f8c345126d3dce29c863b1ee647c2935c53b0b3a157c2ae82170732369c1ef51ed9f6209341e691ed059e19d420784c107be47941d383990aba164c2ce842901c20e2c1a883330c6a18dc93587a10f6a197433d8ac4a4d71e0c2d78539151149a629d859d0abd47b686e91eca4cf0d8433a8683098a36d63168db4a4cb100c1ef52638c36100c35a52618c8a479c33a8333098242ba92fc36f24bb1944341525b85ca3fea92cc39f08160f7a4c7c98f2072265292bc1651e2949568dc8682a4a7494c0dc81bd225a0d02929c33b067e18b40db8492a4a30b941b6833aa49f0d04926c33b037205928d7d1af0915492e3278634a44b044401a5221a44a4882757c07708c611941cc8eaea493443c2b25247817a04da45ec3451179491624b8b689ee7125c7b9524385c60bc2920c443006948fe0848694964f0d145934f739ee616ba3b5c76b0f1948f632083530cf548ee018801f023548e620b85fca46f0f9491ac3a7073215728efcaa123be2a9a919c639092e3e1c9075231923e0d2453b51f5a3ea1eda917c49716c5429e2ca90a6a45b125c5b2522b8c5e18a42445229863a489e0db80f702c918963128450a3d70d848f55225869a488e1a2893aa44324941a48a7ca43f0d6c85d51dfa3be2ab28dbc639236e1e1290ec7a30cc1485e85a83e4a3f3485c8fc521b86a2053c19e51338b3e44ca90cc63f0cf1477e30e8aa2901f477c4075217869a0d1449e521584420bea909c10b02122212908c3a50062192424990b505ca04da907c4352129483601a82ed2417111431a5209888a04cc7de5207869a24a23b7c5a30c351d663ac876ea40b041c34a5203835e0e2a900c49708a947fe166828a8f631ec432f51fd83f2158a8fdc923069229ea8ecd1d9087d47e6493834914fd47de10b8562a3eb1e8c72051f3835e03028f8c34d068a24d24acc34d12b147be1a28b12a3db24541a48a6e92670a6c16e492192420d341a28932924324641a48a72901f24841a48a788fc71f8c40751eb8d0619348c551e9865a0e228f3c6450d05479630d82a723c716742fb51e1835e07a23f1c34d068a1f8a8efc345069a24e28eec2a70be5476e1a687e4a3b33e2c2d751d7892e126445551d5835e0792407c7df0692203a865c0d121951aae14986aa9e0b031c7824e11834a384237ac1a50de93a160688e84a3a703448bd516f881e45ba746c0d11d193b460668ed0a033034480c479983561e62723c2991c8d1ebe06887aea3a318c419e5075835e41d28b2c5c522c93b2e06f8ecaa26b010c89a50b9834e42e277cc0cb1df140de14f90369ec313847b04e6581c639927b7c0411edd3cb60658f2c849f0a5c12747a581aa1e923cac0390f29471626e91c4a36b136c8da51ab840246aa8b9c3f722e545b60dd916ca39f06ec8ad51438082450a72ec2a11cb9419632790649db3070476c4fa389ba3e8a7aac0f71ea93e4e2e38f929e6f037479b477d818a1df28b0c57722c143d625390f4899306ec2644dc78b72371a8e6c5b504f2472e8df808f2393007400f91c784c202fc1ef51c582be134a8e1c15f238313443198340a37f02ac056826100660f7a8dec41523770a9c0604d018482090c68051b98c5a0cea8dbc7a30cb93e5e1b08f96a36b057c8bc51b383ee08d28d8c2e5063546be84b8ecea35b0a7411d46b38d6600040068f62a3570bfc11c51a983ee08e28d3c3a11e75469639a91a3801a0ef28d0c3dd1e013dce7c5865e84573dcc115519f8c6216428cec53d0b86157a8cdc13f2215466630290250cc1465e0678684a32b18cc18f51939c060182810c381204146461c291689ca3051401d8e50a31f0e441e0518d81ba0242761c2651d85462e20782a70b7617c2342cf730d09462620a81c10d021412859c1f52165461e27e8fdca30b013c08e5183869a0d3c4f9518181c6037c29949b1a30216542cd89b0a30326dc2cb8b6ca2ff0d041388db6a2fb195c242831ea01300e4804517b8a1e10828bcc43b09a145de31a839d22eb151c01a4d7b8c7235ec33c517387260f9c1e951718af643128b7c5bb07bd37160ff8dc4a0130314804805ea2db10342658504a2d703dc6fb507582fe41d40b2516981be078c0f582d505ba459e2709120a19b007c1cc90cc8bdf06f41bb45ed8bda02fc2f7516584b60a128b1c67b0f6e1c443bb82f70c4615b28b0c6290c5e080c14e82369cc7398c0aa515f87da011406583f907223c343958e2f0dca1d0c1d684990839457605c80b70c0e17ca8abd1570f51456e2658164a2ab06748aa51598432158a827c24f0df2413a8abc7750a2d4556069872ca2a7))) (q (q (ReplayFast.packedGroup 6 0x12da950c80709c64b8c21d91b502be118c23484e7092a044c953847325764a4431892e70b264a82973ca8f1af62a42972c4e3254d4b8e40392e195162a1c5488a8125622a1296fc985068e25ba96ec9f1068e29ea96dd2910322065400e81db011d4ace959833d0366064296cc0db05b1439e546859b130d201e40383b7076a439c27184390c9e4aec96c908d00e64b3c1b092d6a5b3193c7e480b90cea155c86852d7867a0cfc03a8f42a5ab139c96552d380e601d419f50d1816e43442f852d181b6414a967c0a5015e07ac725508d9e8600d40ad92909e870bac1768034940f01cc7a14807a1ce201c27e91b4900f201c27190e71f9248948468439254e140423483e1084e4b341a28a06a59b0d848f4817b1011281e1958a0690130cfc03a8808a59302fc05682d8a11b138c21c8463094e138c8738fc9087211a40889225100e4b24965832b0c9e109c1a292cd140f0d2c49b8a0b140e423450952cd9b620f849238492a59736d48ac52c989c610e423481130222439c912807302ae04dc32784932576016c01a83a1066a1a0a963c36107114b0e1b091e8a56706440ca80d903d54896172836f067648941308541221948961b782e51421283614d8260900f439c40387d302be2834404c3611b9a0a9c19f480789c6439c21c864f08c611a495d811102264acc280847107c20d2c4038809244a0ea401a52b3a1ce193c95952bd85ca0dbc328929306454ae619d8dc70c694ace8ac8a0c9bff043c6ff81cea2b30d8434150e7a5724acc21d84e302be13548da840d258a11a4089846308e64aec948863122b20b9424a92a709ce4b0c963834b257a2964500841b21cd4b1e948863122b20d2c50c8a251cd3106c73451598b8e4562961c4e3256646d421d815f09aa103496292a725854b161cc83dea587139c2318495149a4b0631c92bf8cbe1e7c6bc9106a57b0d2c51a52bb85d6150431a4a4d86962932959d2b325730d2c51452b788362d6a95ac41b16e14ace94f9297255e0d2c50c92b1879e18723bcc5390ef240e2957c34b143939a67349106a55b076c1c5522589c618bc2a0853f244a11a2955c55d23861592954d0271c814a9e21c84a708c516562ca85fca54b138c7e452a3817607046e652a18432158294fc34b143d28361a5834514194a76172836f06794a6e172836f06754a661d3855c925313744948962a2ef00d41759176a43313a490c52978696288a8f5d1eb24a54a262c9855ca4eb4a249334937868a24da53ed27514f94a5632a85470c6947b68f689ec93eb27d41a78926a527371419d529186820cf41528260a51f0d2c5024a0f8696283a946c0bd02c93ce624a8f38a51718c419d52898982136c7e451b7a36e424a943c5c70a7616742ae52858ca618d2941cd791ba94a0632a91768f0b1e143bb856ca4ff136c21d8053009e11a290dd21b1bc123f62e388fca3fb0b9432586349f8f47f413049ef85ca0d0a4b6c2ed067524d67e389ee920b241449a896c920b0d141a68904a4fb29dc1a389eca4f7042422851fd8a8247f293cc345160949de20183e0942b0d1450a490b8696242a53ac24d068127ae4f58a74898313049334fa785c61e6c7d34a158696285293ac34713e527ae1a389ea942f49cc1a2834b142d49ce4fa834714fd228e24d88a2a4e300bc130526d8c9218d2935c1071159499e20783e0a4af059492b833e9233279c1a789188983171c2605263868e29f2930c1370925494e1b09254a4470b947f6835b0c960c946e2831aa42b0d3c4884a71868e29c28f6c34f123d479632583250635478e3b4879ea3b30b8c3218626a38f0a8430d4e619cc2186a8e1c6311b6d41ae324906aa373110484b5157899a18d283ec10910e93f1e1a38a789ee70d1c4f14a11854e0cea482c34b120925b648083471225258e26e91c28983130493788fd8066007c47e4935869224d2494c9292392472c4b1496b869624224b3c345069628224b1c15f20f924de1a58a10926b0d3c4f04929805e00c48e348fd874e0e648ac480f8772158a3b7c04b0119130603b90dd0982455c4078675098a0cfc1a0863105ca23f449485db07be009c74780c1050e03743b74929a2ae3dcc1bb48fd817a0f7c1cc8fc6901f203c86e88fd24ce248247ec80f21ba13047b98920901f437447e92671252203a496c2af050924a686e88fd1f62499c2ea83cd125224b449d8935126e125c29c863b0cbe1e843c185a8925b43744948345122924a647e926712c523f649490dd09823dcc47e8fb1125924f684b893c91fb3ec41a4892921ba13047b988fc927b494c2448377237124a626090dd1ee6455c4b6925912c625ac49e893b122623d431c84970cbe1e7c6bc870d12ce24a4171925306ee0cec31682eb05da124c9358121242a24da8abc0ab017e0b241ef8287003e02327b9c2cf081e0a14143804b011a02ac06e91e30c3525b631984cd0681259e49d863912cd25ae4b58345124925ae24b8345124e18e432f879f1af2259c91e891092cf0b9419d83510cf5258e1a48959869a29ba496c935068a247247ec34d14e9130686e8fb1098249849338921101e48842ea925f049a0f344968f731222247447e891e925b0d3492f85d5049a0f341a4923114ea297c47ec539092e4762260cfb104b2437449688fd0cea13044b18959154d258e12c892d12c6) (ReplayFast.packedGroup 6 0x10727d3c4351f4d41b638f86a2a09f0a3c8274fa78c7a3e9a831c5dd1b92414695680c0a05b09342d74fe7a0fe1e327edc2e5252646c27c4c32721a53dce0a781908cfb3f9c33e4ca18276328276dc34525b929ee76d8a7a9dd741449484edb8696284a734c5391bd3190c110856c9b9b10548f34dc3881e485a6bec05b1db52b169808a82957f29e455b4ab9894e168255bd28f14dd2a9e1a289e8953b12644494a79868a3dca49bc93714f129ae0af92b294cb41d41c54935926e24d24c9c645203d24a6246848f08221412403c2ab0dad1ee62ae843f80a608621f7c3ef100e24a421f815f25461374324844109f618d426a82ed13251d666be865e87df1d641f78a651f9210fc3228a6b0f720d848ac8073082a204c95e4a6b887e1d645358a6494fb02f42144a6b8b46434c831832694cb201c3ac83ef087e2a1c32292e710120d848ac814f09ce2a0c54692a114ca40b45424a658ebe1d6c34987710c023e2428a4a45881a0f8251ec2b70bfd28c61d5910e945f110c31a49fb9bfa1caa4f2ca9315422a9c1e791de8eb34b841f7c80725fe0fbc30ec15f09ba24a430e929125b60074017811a8c3b13740af89e487df0fbc97f861d253e201c4fd8a2f0c8a447c404836122b212540a784e70a020c641a58a1d146228e428887590ee20f3c3ad902d147928e620d8a24946301cc95e8fc8945f0d2c51189fb100e0fbc30e929f069628bc52092b1147128be1a592af079e10d4514920f0eba1d341a586490cd6125422881091125187621f92ff253e201c2c985a30b3e18740af88091252139c4fd834b144a106c5148dc30c7e28824fdc34b143118762d1859f0b26488c403834b13f61874322836122b2139c28085f105420e2c0e18a25083617f428a89fd8eea1e5a30ec59313fa28741e7861d145127f695a8a57148a29544fe84e90c82370a4fdca2b146227ec5168975145e10d417185392115297620d8b1094b3106c5a74a4da60a28d602681949403014c4f9cde9077127ae181833a93cb18cc17684d5081a264e1ef801f02364c124bbc3411fb60cf2451c7690f191ee695185c70b464aac2af80531dd510fe55f815f07de10fc4f987b91012498a3dccabf02be201c98983ef087e2b0455b8a9d083627cc562892909ce228c90f8a6b149e1ee43498601056e264a451c3ef14fa10fe55f815f09ba461c21f8807157e057c98983ef09ba24a427388a3243e25dc24b89e525822a7c536841b0c7a1dca4f2d2c1158525de2738a93155a2aa431c841b1b86166c4c548a389ce19d445181c324e6279496e841b20da441a451d2250326426403880ab015a373478a91cb1d7910fe40383ef1546228c55f815f13d620244bb87b70f460fbc90f843f14c927ae1f789ea92ef201c55f83ef12524c3c55c43ef900e2afc989815f09ba4bfc90f88091252139c4bb8a4d069628d452e8a591402106c52787b50f761cf43ba85150386064c220807909aa0f341f74a4f8c8219e24bbc807157e057c97f88091252139c90f9313149e0d2c4bb8497144a39a431e865f0f3e1ea46bc8775220e144420d8a369cd327ec7348a0292ef139c5208a2b147e18e420d8dc30b3625da527c807157e057c97f88091252139c989834b149e292c31c91070f6e1e8c975480986c22022989c4dd1f914c4620683de9253057c26e892909a54c3e273910685730ae495448ef91de4c0e08487eaa5fb07e450652f98a761582975d07312f13e1e2e392688b534b5431085a89f0b171c2b24abf9f0a2a3c7c28807157e2a1c8eb92eb150a10d454092f913c62a2c53083cf0c7a0d1c5378f8725a94be654892fb15154b5625992d509714bae9878f85957e3e1295ec15702fe372a7c2d2bd26064a7c1a58a270696287424b8345069610d450c89f90c7a3e143ae8a23140a4afe1e792eb1b054af64039301253e0d2c513834b143a0d2c95e8a29069648cc1e78a22a57b125c1a589fb146e18f427492be8ee71dcc32f4abf957e418e95e92fd25352afe40392f923ae4c3c5438a8f150a418c3ae8abf029e487c939893513ca0f3c90750638f461d3472283ab0cc2197c87386390c764a1c55e4abfa0c63e0454f83cf157d4c3e4038a82a5f34be4978530d82122332982c191032a036404752f9a5fe4c0c90f9305029e4a7c1a58a1d1452125c97c530b886a360a984c41b0bf94c1e00e803307714be631c92f8a60b3fb497e92bca607201c980c34b14354bfe1a5834514094bf632882e524be371c23f86349ff314ec7fc52fb879e48ca97ccf8720c710d483152f7969616644d550e1a1c21f3297ac4fd1f454bce1a28b0aa5df4bbc4664a73892e126c4624a15942a29f24b3c96714e54bc61a58a26a5df12645b34b97972e127446e52ed856e4aa2971c64122c54aee171863d05ed363e7678d8ea54718c42a0929094e7279c1a38a72a3af2a1c8eb8a82a44b02bc951508da11a204a8dac07300424b5a868cf43067542361a288329aa332946938d4319c644e46a84807a44a46d41db83b5100e138c97184390c9e4aec973864f1f920d848ac86750a02155c868908d00e64b5a8dac4e3087646d40af84d5259b103496252a188362a02912d2e509c64a844039225087211a496692e694e30d1c4ef49e594e22792975c4b325ab053c96a52e98a7216aa973c9e3068e29ba3acc5110eb2)) (q (ReplayFast.packedGroup 6 0x9dc0c0898f06821984172832923524d166a18d27048626da4c7c79f1af21e84382827b04ee082c081818106820cfc17082e506a20bc419491a9131e4d0e6a182431a4d4c762e38fb307de14f42b1804b04324c746dc5341855208da99fc2ad0bed4b9e9738802a67b10441e5533b892a122a6d3cda7006a02dc2fb44cf89ba133a99cc4450201133e224815d2396137426784d107be05746d3415982b213424ccc5c71e82266269eccff0fed26662e38fb3133249a469e82770b9a0fba69ec59d0b8e49a47e68fb31e020fbc0438d3c9a8b2b5c56d849715c526662e38fb31a8a0fbc29e8fcd0b7e174402681671caa4c9430786751b16023c26e818d031606141dc80a907361414198899912ee318625590969333416c170862d05ca0ccc6308cff092604844cc8a169a8b01341dc85c71f66021c6a2853f0abe34f613d9334934726cc97d89a89333266469e89a2a66b277430d4d458972171c2ad933498c331846a2533789564b8299ac04d07720e6c1cb8fb30c1e19d414281850d6a02f420a84ab266a0e7432b8976a66b18b424449a3934613a44d04ff19fe2319a999c65525de18d2998c99d265f0d144c3532d80760182995cb6f0b3226e2994c397218d3aa60758e1099ff3aa467f8cf2974f0cc45d353278cae482a992c53d0b7e394c2af4a439c8a290a977c2e725dd4c860268ec6a6370c0431a4e51817a0f2a6a9c47b19cb11bc31a4c619a1a31846728d531d52394298bc0ab015a17da979d2eb13913aa61238ea8a5df0ba401a5279880e10a2922c2ab046d29ce53988c1093a2d224eec40908511d6631c875893ab0d1454849cf8662223469382411a1527269778b50911b27744e489d5139e265444681090c761a526a3cd47048634aa4cdc657088a0ba431a4999933213a44cd521189c610f401a811108c92e5e5bd9245172d47d67fd834523ad47068048c04a137425c80fc6570c660c6a7fdcb13160e125c5854ff18276329a754ccff1a2d36fe028811a9af704d47de4d3d8c8248f41a982f8976f1c443db4bb381e603d431a4baf8b3e421a5d5c59f0c8e16425d3c2e906352e2e12582451a2d2cbe198831a899f13742674b19844236fa57bc0f9091d2b064e98221176529760438192917b1124268474d89f204d4249462785420b722b5c56b0c4d12e612d93170972057c26e91c1067e0ab434081c11e2912e698b853d0b8a096c2df840f00ee12441ee802707320e942ae8d7b0972173c30785d30cea0a1c043818506820cfc31688bc89734c6429e85c504b616fc20783dd074a0e642ae8d7b0b26158c0188027006612e4248931700ee0f340b385a71fe2179c2ef931b165e08d405480c3010e0a1c157904901be19d4271874d203e12543348af714ba2b0430187970eea1444273921094bb098c52e8c031a4a34f46ac80451d512bde9798a8695834a8420d927894bb2a3452e8345163129761a28a5c91df4adc59c475f868a2c223a6c59306522bdc3a69011031d1d3625b875d0ebe1d3434985ff176e2e7c4778ac095ef2e2c4e68ba715ee2ebc5d5841b044234927f8d3190a7a171412d85bf081e0f741d28399004e124498b80771f9e138c7fd913309563fc27fdc5f51dde02ac98f833e9fe33fc414382a105ba02a4282893c9fe3021c0c28341067e18b46d08488897314f42e2825b0b7e103c1ee8399074a15746bd8fb309713e068fa91069af7009c12d85c505ca4a6c9288ffb06760dac777902b0c1e021c14344b98b8a14f412d85bf081e0f741cc855d074a009c24880770972183c2e98675050e021c0c280c106820cfc0de862d1b42124a25cc5c50a7a096c2df840f07ba0e6498b86590aba0e940138491079a4c8425c8b358bbe1692597c33b158719fc31a44b7829e0cd425b84e724a912e60438287055e02a405585932582141433a833f09c6053c49e8495165e12e46bd85ff15862cd225cc78f0f221d6c3d18ff1097135ee84d8d7b09d21e843d3875b0d263e042ff8b94a6470d4c6f64b2fa6462cbc1a28ab4a647426c6f687a70d2617fc57a835316594c8698b853d0b8a096c2df840f00ee4c6c33a931f068218b4990531b8bce03041b9931aa64319d498f833f055a22f66d085ef092522b645e88aca63f055c0c280c105420a1a98bc5c521ba096c29e85c50b7e103c98b807707ba009c1af833f02ae03041638287263b061433a435f86ba0d7a98dc157067d4c662e28fb2a62f021c1668286a62b17147a0530f85360b62553caa714154c061a58a8ca5d7286c24d8892a5cf0d2c40952e1891e3c8424452dd8696200a96dc15f09a94b0e1369008a58302ac0548376a03f18b480f52bd853e0dda533c34514cd4ad61b78f2e9db73b6c53d4ac3868a2b0a959d02721354aae193866c940f006408d8a0683bb13dc0ee8f2ea5470d14556529f86c23cba949c4f31f45077627084a9210614bc0ee9020a51f1cdc3a0497d869625f2941ca2906962a42939c37302ae0cf2931c1df258548961b88a10a447138c232521b8696224a8bac6530c6a15148ba521782be0cf26f0c4e91bc125c61a2834b12e1483e21a87a10f3e1d6c6bc921b096947a632f8de18f3e1ea46bc87751bc2144c1a881c323d11ec631c87b0a3bf0a4c06b86fa93030d2c4c051cb89f60f7c26a508b88861514942507f89d24a0c3a45075914e) (q (ReplayFast.packedGroup 6 0x165631d90930a7216ac2ca92a907fe15b40fa9362a5db166c976536381ae413a9afc58d24893a361fc8e8ca2a704e48a953438c924d0a6b7c4e71add4b6e26e92daa26b032489a4f6f818e3dba870c4d921c1057626e815c8087172c0214fd989b63f62832c4df20c943361d290cc9ed3067c7b44ee5852a3b9287dc24121f54d6e376869d00be00141144f63827e3a342bf87870022000c7b1504580d641129abc5cd07bd4d367d983eea6970b3416380c0a68b01446dd8116a68712a43354acf9b7636fa533ca67159d4c9e02883b8a647038471e531f854e489419f80fd02c93e6e2ed8f9aa63b0e1c967c2a120650d9e1b48367018148be0f0838a969b48bc5a64ca598be04ec652526989d237528ffc08723fd47060268051031d46d605580ad0be54306039807709a93fee099848f267a12326b4c133063d356e97793269aa301cc03a80af01623c548da4d078a7e0ed42ae46ab81921aaa602c5650abe14fc1dc4bfd908a12743e749cf8c6218a418e49bf8da21a624c7c58b0c6924f60ef8f668baf100c21444c18caa1642021c541042a157a013d2a50086171c2609269042a085c29d859d250e35a44c78fb70b9a19d41988dbb07720e5c26e8fb30956009c016925b0bae0a1c99a861b04aa02a405692c101c208d42828137267635422ebc2d104e21e4c2c8862d0bae4c7c8bf44c189823f22446c197032603c480844c189c212ac6b484dd0662010c131898f0b8e059c25c84c1127a273c1438e2720b6164c44689bf13924d12446c4ab172e22324dfc4ab066239043d0874b23ea357c60293431ab60fac8e08989137a26fc98189ba939f010c4e78217042a24f425c8d6909c24b3c164860f09c2171c2ae8d070c6214fc8bf934b030605fc9ab49cf927a010c27084ab09ba35a41988263131e171c144828b0aca158c82d85930c3218c44e78bfd13924d6a5fecd7f06a20cf40c18bfc927b010c25c84e1095635a44c785c71ff6085c2ad83b91f6e389c1cb82c904e2341c49e4ffb9b7636fc26e84e10662098c144905b04aa273c82d84e117fa063c86085f6939f12ac5cb89ce97fb1384255816702fe0ce419b83211eaa43bc98e8bfd26463fea683c4150bed2ff66838bfd269a40229a8c34515554d361208d1c901f1504407534b9e8600d40ad917e898329142605325806a056c96b43a988860ea2991c3531a894c7668591c10482349a968ca7d0a0928be32b8a2ea4172a8c7228aaea1c313cc7ee50a38b8e3eca69dc653241533f603980750681203e2e3880e97f701dc9a84bf983820cf25f8cbf11a762fec1348d0297e32fc4132826d17f12fc65f8826719f93be69778ebc85ab029405882d4917b0f7c29f8fca82bb057445e4ebd8882428a269cebd09a5285605f8ef880873f2427184e1008635a48fa4043808635a450a404389c20fbc021817f09ba35a42e385d121c208fc2c98ab7142e4c8c6f68351067a0b94538c34514e129f60548a7c9c4f4c5c99a4ce386a235fa021c4e107de171c26e85d121c208fc3068042847f14f4992404389c20fbc26e92d104ba4c742e8898f00864d2c9af804f02ae063a021cd6909ba138c270931d07de17342e890e123ea4b4482d934d131e17e42558d0b180a338c6b18d271abe350c02180c7047e0a4471353578956015c02d933b26ad4c962af932526c3014c2ae535fa5a201d49a5801701ca03029aed2f7092e2d842cc89ae9c1302ec704534d9ad20cc278ed3171e394d2e72992d0a63b137427083ef263a4b44729853d0b8e014c307855ca63b14f42e3934c9df302b416a4d698b8e3ecc2e38f411ad136e60228ef89ad3171c6b486748f7318c40fd87b89ad34d2c98e817f03b613742e3921f1ad236e41679335070e164c2ce83511bde4d745cb8d7f13914d762559345095637b4446cd271a86090c4464db9a63a05fc9a58db903aa076c26e83ef04324b4400c801704ba3c2a9adcc051ac6356c1f68b429ef700bc7bd531da63a4d661678c2d07160d6c196535798361f3298ec3ef0a7a13749a5898f0b8e4b447298053009e15740c7833726394d5650e935386962a129a5c5c7269619d29a8c39900694d2e4c785c71b4e13749a581db02fe35a40ea926907de14f4968855f00ea416c12e85d10c1e34f4060534f87c614fc1cc8562a697171c4c78da726960e342e383ef0a7a4d36307855e901f0074019880ea697171c4c78da707de14f42af832d06b64c76307838a98373244619813f18354b4629e85c70b7e1744870c8fd07b9369e167828a992304ec0a28c90931f263c2e386750316369c616838d25a24c726b7c3ff1add369e4c785c70cea06146b4d21f065932ee1968c2c93330e941ee498fa54a171c7d991f513324c7465d898f0b8e39fa65dc4b90112171c94380710aba1594318853f0a8209dc1a0815b1b4d263e4cc931d010e171c7d9898f085249e43098403095606140c691c50662338c6af8c5f197635a425881451185263e4cc931d0972171c7d99287131e158c318853f0a8212ac044807121c2213401a815b068209cc82d8331246733fc4db50e181123ecc03883311ab6358c9a58ce321c2317c01a8145099e233c45f88c51182230c1f39232931f164c4cc931d0b8e3ecc94384ab131d4d2e0c68674931f263c1988ce318be05149a4c8b5268f0d1444f498f84f6) (ReplayFast.packedGroup 6 0x1f72658c26904ce30ea5f3c593268620d45f78be690cb219478993f6983f41dc60f4be597ca32c40b68c24a7ef4fe49fb8326a7f302bc05893f700ea01cc2c990d306ee19b43168342a7ef008405780b3014a02c42c98cd1210a01d403992d306c20d04318919f20f617da678c245049609246784865816602c40578021014a01d4039859327d62f9c41a8bef07de3c4c1a09069210a467c4324be78fde0d34414486982da2f9a41ac829068a20d2432c86510d1467e316919ea7eb01d4039836f13dd3c4e03a80731e2541ee05980b100ee01d483d53f38872129424753f182d6073a74cce9921714fbe01a816325ad4fb6018825b05da3c041a0840f02c60f729f5c07500ee3c028fbc5cb076e47da9f4c25b22ca0a249f3c0db01194f9619c8634a7c7059c9e653e187023b629efc34d12814f763948754a7b7057c90f5051a69641429ecce9d0fd94f5e06e93d5880610aa9e9c1df0a5d4f4612d8feca79f141c21647218e521c829e6c0cb0fda0fa466c53cb835245429e4c0d11ccd4f1e0fc8a6a97272e4c24e88d492bb125c24d88e2924b25740848924a61b4c3454753c58caa0c8a9e1c1af1c414b2e0da81af25954c761b08dcd263a479a9e0c33909924ae298ed31d258d4efe126892ca77b021c14553bb86c20c9a1d2c3a5098e0f929dcc30f026d4ede2e58deaa76b172c14553b38b96157a6adcd5b00694b3e20a92ce9a37193c281868297f306ec5fc4d058882266267dccfb048609046824cfb99f6091c68d52dd819e092c2fd92dc83a314340e84cd781a2033466b53b1819e0a3c05153af88de1b5a9d6d373048e1bfa6ffc0e9033a37fa9d5c4d909c205929d4c04b1d8d4e9e0288daea74b41e426f84a508c701442315157a2ae0d029d1c63d20e54e862e2825b067e0cec31880fd239e16fa9cfc41527114e76307918aa737138c234539980ea0a9c9914be182e605a45f05397853208b29cac0c500c54e4e2f685f1082a1a0a9c8c3670d054e3e29680e10a5d4da65e08c2102d6309a302d3690c09421684280c0a6e700f49b9538d8496019a9c5c03d00c14e2615685f2a70f3dec08a538584864d6a9c1c23b046e0c2c1015381805e04529bfc03900f94df60768128a6f703b40a95117881a445a9bcc40d21794dde0ce813f086d4dd602881148dff1bfc15f4e0b8526382a9b9c24700bd4dc637081d2a6df038c215536d807201829b5c0a9017a10aa962c40325894d8e7488fed0659235e0ce88d7024d1bee036828f04ca1bea96ec28f05851c9e39386aca42f172c2ae520f929e251427489429def035477b52018a76167c2af4f7f83fe0a8c11a4df59efe0efc00680131be947a621c848ca3bf458482a8562a3bb17241425197855608ea8c3c4d109aa10341cc835f25ad45e61578604a20b136c8c350fd819e43f403150ed87ee107a875c4a70cd515162a283c70b2141c631784d109aa0e9c9884ea5881a0f7271cc6330c5a123244bce39112e125c44a4e39893a126c51d4de389da054c36887649bc335fc954835126c5338e1fd81ad23bd336e222848e8b2b39046bf8f8125da1e843d381ad0f061db4349859498eb338c1c582af255129ae0298bfa90d713f48e2486380ae4b5c07b803490bb0a448cb42f98c820be46ea485b9d4a1014244485784ba09541f748338b7649d2417c203047120ae2c08d8a904f00ec0758169019a054c4df8060904306ac8a8481d88023c3240cc3f91e19203603a82a301811fb61fe839507791fa61f58f2a8fbf142c0d08ed08fb703dc8e746bd80761af23ebc1ab025d1f462dd91dc8f930374201808d003e0f723e0c145027e303a3dfc4db22f11b3605a80a7220918de06780628ad71c941d7414d85320d52091c14d024620cc1a286590246195c2b5864f105515ae4068841016e02d4053867706a60ddc0f587c90656072c66d44eb89ba29aa21bc0cd039a10c671c806084470bcc196412382460536324884c8247048c32486570c9e204c3158841109e053431b8023002e088c2348463092a11cc32f81151f46378441e422389c6476a0a6c64f0ca6192405c80a708524b7405c80b70bea005c2e580a7004e0b3c30d808d0ab6369a091c6490c6e210402b8023002e048c80e84e7029a209c40c84970f92046c60d81c3086105360918841029a088c80e84e70c9e195c32486370fa21f6c24b91e88863125c218422390820534091901d09ce18dc02b8023002e127408d865f21d6306a0a6c0b90c9e02d4091901d0a0a195c324862d1082029c02b885721da1f5c08484991836317c810921703c9048e32786530cae192431b84730246218c413882f05c62104435885700b6016401180170fae046c0a6885d1f461fb20a6c10909d24c0c21a8c5518ea15ac3a4412388e6125432786530cae18dc31688410f82203440c882b1042197c3d087a90e961b343ba81231f462074274920e8247008c00b811b0f92210440c87bf016a029c02c81e50fd21f7c22892011bc6071c21b84eb0a2e0534613803f01a2089411181228f8318dc24a88410cbe192432786570f8241c441e87a10e96378442d93030fb541c62398fa28f830d340118017023a02d405381e50f820cb48385369a04a19729b3c2e51f214d9602d805900ae1954260863106452eae29d805b00b22eaa9b1c2af070d44f62e5913d0ac5))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c5e88bc51786184413882d8a8630bcc11a501981a239e23d6c28f178a40643d653fba7f6159c8cb53fb812e50c45e2879327f62efaa18c28f285950be1498bc501c61024743422b848a15a4115542d9efe2f0aa15d3e104922efc5e383090f2550a606f8eaaa84f0fdc1c983d4a84b002409346c78012002c363503d9772159c0fa8bd3207a0ab45e4503d851a06a417a822f0dda15fc81e5423a832074a35bc6b70e360bcc7b65421833a067c189cbb906262f2280cc1f30afa2f5c061803d0492018c34c90190d122f141328212a83f0fe4a0ec58d179940660718bd1007a159c2c690191799504e0718bd107f20feca098bcc8f5b037c5de80e317a2030c05587ad1782507ca0e8236a83f030c0718bd101be2ef43d68bc1015650845e6941f046d508606f8bbd01c62f440618f62a83f00cc05683caa83b0fe41fd8bcd18162f523d6c06d027e067414a82411c021eb488582f307f62f1c5e48bd528370dfc76c5419827e505e09b8bb8a02f0a3c80b4f5d8356069c0d08bb917763d745de54158e5244946c08d75179a159c1e15413890a2f526ccc3fb1b31385e5e38e17177d50460078228a81f067c1498734a81b01b414b8e309d2b0a4414a8bc51d2a2f0aa05cbc706122f027ffc39d1ffd502602c937300be2efc01b81f7007e00d41ce8bcaa80f2f1c1848bb8a80b38bc3f6540384ca2f0aa00d01b048e4ffe01e93e0a7fb07fc0fb85cb05114fee124803d1ee94fe61bf8bc6a2d306cc8b453f7870a2f1a9f0c0d100c54a0e06b85fb084149ae153840f0b76462c1ef83e1006613148908260a4270c245e3517ba3662efa892c303178d443e0369124a1db11d45dc50eba58a2f2a86ccbd70c1a10aa843c06d00d641ee5e19077866e2eea830c48517713a065dc90231d013c466eb8bc69cef091c5df4e4b9c5e0f0a6ebcdd7177a3b1407b8bbb034e06945ea8e37a7c22f226ebc19b1eaa2eea539c27b264115ce2bc85729393172c887487b94e6272243bc87710f6125c4414c9788ee11b431a4c0b88fa120c1014bdd828605240a58c0a97b3033471b49e793ce09a41328bdc93cf2f641338c9691bb2b1446e4909826a240632b848c912b22544f38909021224024f3c105020e279a44ac89510de042c447415989ba0562635d02918d531e66eb8c7907d62f426ebc3ed07ce2f3a6c4c0d11cee30ca6a3c13f0259343e1fc917a99f703148304cf18092047265ac051023930ce1f390ec984703442108e7300c12fae453841e97cf416c82a828897c71cb488a8b8b80220ef2503ca071a1e09046954a07848a092467949579a4a332c6948c991a420fec7b1486d868206e419d482390fa255c084891e903f2e2c6a347f1897617046c9886510461fc412d82868fe31704324866b08ea1fc48ce846b103e174c4368a0725552b16909926b124d281e3dc832290db173c0e083770a7a47f2432c0dd24f1208e2e084bb1b26208a430c249107b091465f481f8b9e12ec324866b08d6207a411c0e324f1207e2e08d930c9219d42038611103e12fc715838b104a12f441148258c6216e41a048238c6a0ccc2df481f9b1246241c544b3886a375c25944d38a0a134c06047f18cd619b42e985cd08d64e0a3ecccf119f51eee6df853d1765146632490ea8977368c2e084bb1e3d144e5868345151112ee25d85191fad12ee3ec85c10ba2471c30d93eb20660eac24a85cd09ce173c25d86491c7646240df84a70fe2207c412883d0cf21eec41187751692144c0e58b071f2a2b1241ecb6916a62d7c722874b0ee2144c0e58b151f2a4a0a412c82516d22d4c5af8b6f1c8a190c3a58ae50ee2334428981cb1629209631f864121b22b72411c7b50e96391422a81091509207e46388c1119e230c31f86791fca391225dc5c10cea4fac2e085d10c361f6425d864909fe467429e86351d1e1ee240bc81700a6467240bc9f323391ffe25e93788fe341548ce47d9a686173c091831909ce210402d8057109e13a4249844110791f2e21c92848f8702c4052807100ea0b74143432b8836145a010c021104a1fc43ec8e4b0fb2209401088170fa61f843e1832b102241a41a787fe865741dc3e5865906f207146158f130655205e41287d9005200649f58115103e1f8440b8823079e01dc038807317d6218465a817317c5218603b807100e62fac6114825904a0d343f348259c961f663ec884b0042166c3fc47f1904a166c3f847d9815e02943ec81eb03ca41a467e92d307de0d8431885cd20f520d603880751e211f662c985c70fb24b4c1c18d950c351f6605780a52146078a010c0af014a00a44328be70042218441a885f0fa621b43ec81e509ba281a3ecc7d90fa6216424c807100e641dc0c78c33038e1fba83bc7d30052006408d4c3380e201cc0c78c33020e1fba436c07700e611b423884d6906b008441a802120ee1fbc5f3886127ee392c969838306c2421c4368867256221529fbc02110160d2c414508780e201d475d5077804241dc9f58866a0ef00843ec8be710c2071c05780a502ce079483b83cf10a941de0b3807700e200a400c8073196a04545f544d3816602bc03b807309a50086432802d0052006401590c70c8e164c33680211e260c9a3eed06f0431008601680b10042006401580730b263344843823525ae0e041bf8e4b20de086467887f1069a) (ReplayFast.packedGroup 6 0xbcc06180a5178a0aac05a813f01ca2f1c1818bc9285e0dec75c835717ae1c5c2be869b209a50ea756c1a90d360344a068bc30d2e1ca400480110e6a0a645e08ead20b544560d4813f1dfe511c7a9c0d100c13bfe0d48007000600f40938bbf0d9641543998ead8ace1dfca0e4e5d979206a45dc8dd706020cea31bc2430c6d1e7625684ec8deb0a8471e46af84862f121dfc0cd0296018210fcead178d08062b3820117820a7416c85cb17cd08062b383f901a202d420a82a10be2365c77e85a70cee2f240dc8e9101822f0c03981f50dea2eea0dcc29900ae2ee40d482f5178e397488e8bbd06f204fc1ab87170e321b14a1280a282ab44541de4131a2e22f5a05ac15517a202d41fd8bd5077e2f341fb8bcf09fe124205ac21f177a05545e880d1016a2f04098806b000200245dd81b703722ee45e4813f23263d4a098c15517a2034409880b5178206643ce8bd7048a0804357479d843e2ef40aa8bd101a20efc5e680b5178202f42bd8d8b17961e7414c829505222f245e18bc5038250dc9ce8bd51cce31e42868efe8f3b02f41df8bcd0af6362c5e5815517a2034409880b51782066471886af0d36090c7338bc5178e50cc3078e04844b400c5df421f82aa2f440688131016a2f040cc81af03662eec5e4806b05321abc1218245178e2f1472e8bd68263159c1df8bcd02aa2f440cc80bd02620f2c7ea838f072e2f3c5e5806f205200fc2b58e30826302d45e08299044a087c5e49437074a04c21dfc0b517821e745dc81bd17920a640cc81b7177601ac0aa8bd103622ef406a83f91c6238bc9b58685077e09041228391177e400c5eb536b82aa2f443ce8bb903622ef406a81b7177601ac0cc80b5178206f45e48299037e2f546cc85f9017a02ec2b385690bea2f5c8f385a48f3b05545e8879d177a4d7e1fc80d51ec51e760aa8bd107f202d45e081af03662eec5e480d10f394d5e36286df1dee0d240e94ec388023b0c5e6519b8afe1e1a761c3ff1c8f2f3c1cf917082ab05545eb860d26d5055605a8bc1048a3b0c0668bbd036206bc0d98bb917762f2417a919b02aa391c2bf80050d3a01928cdcec3019a2ef40678bc5017a02a4a19852b0c2210ba761d19b016a2f0412281991d862f342b48df504030a645e49437074a0802761c0b5178209147618bd5233606649ab8bcf00de4d7ca199437179240fc375944108f22ee2a20c29905ea089c0078e34a86f06cc0de8bbd027e2ee29afd357179e01bc8cd935ea75f3d0c31a535f816a2f041228ec317aa019c34b869b0d8240fc1008bc8a6af164c7ea839f017a02a453e842b24b241e464585431f95466e05a8bc1048a02f405480991d862f5420083ff179a2f3c1cf8fd526ae10aa761c0b5178206640df81c1036a2ee45e4919b177938567ea8bce849f19cc30d4201833206f40dc9437177105560d881af177238545dd4131836606f40dc8bbd28862ee205ac201017602d4a198bc7061208ec2c593ae816b02d410081b1177a03340df8bd5037a2f240aa8199015202ec02f86970d3e1a6c3798701026208d47bf81ef03ee2f0c5df8ec3281a093c5e283fb04c60b643088bd08263484c10040b5840202ec05a80af007a00fc5df8bcb03ee08dc11a8655062204c47ff4f09a24a2f22361c581046d0e962bf869d00cd08065dc80bb040208d4a2282f3027e2ef45e381af036a06cc8008bd517921b0c3eb420184020e945dc46c38d861b2c70e87331e1207bc0fb81ff177e2f0c127826304ca411c5e24f09846e4d7c2b38bcd08020f0a100cbbd036606bc10081ff06850e960aa80cd027e51140fb81ff177e2f0c01e805f0d2e1a7c360870128822f241d28ec31e1151060cc81b9286f4004094415582aa2ee405d8bc7286e0c248d941558176512c1798155027e2ef4a1b81af036a07dc826900117aa4d7c2b38bcd0fae1004a20544b817608d40fb943682ab02ec0aa904d286d05560aa94498afa2f5aa20c6cb0e660f0a0aac199015202eca20824904962f545df8bc7178a46cc826830906060bfc179830b17720e945de81af070a2eec80082dd1c2a173436186d1217205545e784ad1b85511605d82370afa2f5c9af8bcd046a0bcc2b3819928822f54200921317720f0c6d4812ca88306fc0e081b517720e945de518fa31e2f2aa1bcbbf0492091c784cbd71e122f12a19cbd32046052c0d88bbc9e1302f405480bb0c1e15f478d85f120b63c2282cc00d17860f142b3905aa007156c5e543a5819a2f240cc80bb016a02bca2083a504922efc5e381f723664154a1b830b05fe0bcc2b38585179a18d4a198bd503762eec8008e1b20b21b2c2bf8bcb0e661a747ff80610892001c3bf83bf17a20ff480143a5a88203345e48199017a02eca2282f30f262efc01e9197046a3dfc02f85670b1616340f78bc30d2e1a6c1018bcd052e50343798f7508022f3c5ea83a50b4e094aa22c0cd033251145df803d00be511e34b86c11a8d51160668bc9286e2f34a19806717aa1a5c0dd86c12887386c5dd5441819a2f240cc80bb178a092ca1e82f31c5250fe38d8f6ca87b092c5e4837b052603348d98bbf007a4eb41318265178607fc6c08d7504c22f342b385bb1eea2f3aa1dd373177d50e67bf806d17853ae6066837b04963ae41ab5437817650d62c6904ca86703340cc80a9017610043598f630526)) (q (ReplayFast.packedGroup 6 0x2f1409f915485470a8c3eb8bbc85471abc3cc83e5078a2f542c482a3178204ac5e683151772025c0118029259e2f1477889bf0e621ccc6fd86a1131e049403349bf82562f341e28bd5082a1bf45dd80310fda1b2e3658bce8d5f0a8c5e083c517aa008c01487d7177a4b3c35747d78f320f145ea858902562f3418a8f6317711e662dc82a317820c545dc809701ce0ab41538bc9178606a417a8e9e8b73033c1508bc4854716e42b3831517721e6414e8bc5019e025c1518bc300da0aa45e481a91c6238bc09583c3179916e63cc829d178a033c18a8bb905522f240d482a3178601b42dc479982562f3418a8bb901ce00bc4df856707861cbc2bf823505e642c4784472d881a1b2e26583dc8b13008c01480b501860344060840717a10f16017872d17820f1415494310e5a2f041e282a9062a2ee40d586fd1776025c07385891c6a01b41174589805e16221e2c72d178200bc3cc83c5019e2f1414e85898b12159c11b43c5979239b40958bcd01ce0c545dc87990fae1b2c39986c50e5a2f040d586fd177603f404b802f1c6a50340068bc3078a0a8c2b38fbb047939b60958bcd01ce0c545dc87990fae1b2c39986c50e5a2f040d580971cda38d4a0690589cdb1bf45dd80ff019e2f1414e93830ace16223ccc72d17820bcc18a812b09ce1bf45dd80ff005e44dc11c472d8f322f1418a8bb903561bf45dd809701ce02d41508e9507ca38d439682f5177a2f241c180df02b6078a1f2c6fd177600c41f2472d8f322f141508e95062a2ee40d5809701ce04fc3964799819e0c545dc81ab02562f3437e8bbb012e00c41218df50ad22f5c3cc83e580da01bc5e18bcf081e16ec0b183e48f330c545dc809703562f1c073872d1c6a04fc81182f305ea2ef45e483811cdd1bf60148023062a053c018801b1e864ce237ace7b179d16260958bcd062a2ee40738023005202d406180d101822f44203840317aa1e645e74583a24a08d2095c12b0062006c0118029005e16242c1920c825700c409583ca8d8f17e477e422f866e2f0a095c12b05e60c545dc809701ce00bc05f80ad07ea10442058405047a2f545e78bd1178206ac03780d105ea2f245e3872d204204be09f8bbc82570c545dc809701ce04ac1fa8411081610145ea8bcf17a206ac03780d11c6904ae3638bc5045e2f4401883cb062a2ee4073812b08e22f540d5812f0afe1bd409f8bbd2036452a37ac0cf0ace025c37a412b8d8e2f1406780310796159c2228dab062a025c2469023025615fc37ac69d270a2f042c0938d17ad1b1e1178bd1004600a405a858f81c61bd2117c0310796159c18a809701a2163c5ea84710d8e04ac8118bc50d9215fc37e8dfb0d3a2f040308005045d1b1e2c78bd508e20c5404b812b0d9215fc8118dfb0d3a39ac4c78bc08b1f034401883cb0ace111418a8bb9012e039c0d583fb1c6a01ac3638bbb178203f42c74e6b819e399c9c68bcb10562f5a37ec02f0df920964128062931f090c31b8825800a089a095c3151772039c238902302551bf614e858d046d16e604b80e7005e38d41798238862b0c5415380f7055a03e41a1431581ee03ec07c916b062a209431a43159cda16e44c785f50bf202d407b80f91cd62f248b59425179e44c401480230182030c5dd809701ce0c541bb83791b922f1416186fd0da242e42438bd4931f03dc07c80fb22d650945e785671e96263c5e654258b760d028b5ce6d0b7239ac5e480fb01f200c499f85671e962f344c783df179d263e8988029004602d42dc80c10186263c5e0809707fa1a12736c029004602d42dc80c1018639ac5e480f7177601ac07d80f9012e039c018867f0d0218d45ea81a7284a2f3c1ff8e6ca26300a44c78bc10b7209145eb8023016a03047358bc901f603e42b99131178645ac2fa860f0d5d45ae07c80fb0ae600bc33f916b0c6a09842f882d10b921544145513181ee03e453a4ff7860a2f1a2dcce950b7139b605186d52171375e1228bc71cda2f5a2dcce6b179216e45e383051bad16e61fa80f7177601ac04b80a30daa039c20a840f0b722f5274ac023005202d406180d1018210245e84e6b81ee0d4407c833c931f484c4c7458f8b0e163c31a49bf805e08da4c7c02f046916e685c8bce87af04bc6d487ec81371e645dc409780520a3401180970062006c0178f43088a08dc2c2898e812f025c14680e70062006c0118029005e02d45e0829905220a545e48bc51786026c81b80c1177a3d0c19b8bbb07ae09848bf8e8f177e3fdc2f985f1007a09045ea867f0b7203ec2248bb907ca04fc5e78e6b137e42e22dcc567012e18d47a58bcd1eea42045e743d797820a545e1829917920cdc01880290046006c7a1802f0b720f5c5ea8445241a121c08043d797820a545e185bb179e0a645e4833717760a445e280290136008c81b8bbd1d2a2f44050809d01ce143425890b922621b6204dcbc1081e2f3c2098bcd072a10545ea8023052a2f0c1488bc505322f24050809b01ce00c400d80291e860cdc5dd84b121721b4c36c873b07ae169c8bf8bbf03e200f400a4e95816a102474a516b8cfe16e431a4e99a2d637dc5dd80e701f2111423c847b179a18d4a198bcf1d321fb2a19cdf70062103ca12c5b707bd4dae0d68dd7060a2f226ccc1a11b31464e1508f9b01820b7475cc415213d0d5e33b8bbd033a) (ReplayFast.packedGroup 6 0x2efa2c5c09b044910b65f18bc88403026c5eb82010425087ea0c8bbc8427183c313420181362f5c307809b17ae3c6c04d821f17820b1c1128bd104c6159c5eb85a5085a2f341008213177e09c49fc91e71b2e17b42078f00842709040f8803d27c2084c373869e885b159c05a841300b6030401683ca843f159c04d8bd7016a0a7485480b3235a01643078f1b23262f9c2e285ec8137008404d85670b1610b45e086b720aa087c5df803d0e362f34031840f0d2e2f3c39487ec8e370a7438d442d8136008405a8569179a04be1508d7c8137026c02c8bc1048a1fec04d805b00b22f0412280570b26467c2168655063e015c5dc80b7016a04bc3e2442d978e026c21680b7016a0dfc1bb85d505b910b602c8bc1048a016c5e68057085a2ee42c98097016a2f249b282990b6206a4342910b07f250645e38bd1177a0e147194c0b8e661a849f0421f812e0334216821f177908ae10182368137008405a858f05422f4406080d107ea104c2078415179a2f3c5ea8e7b00de1cc471787331bf61a8404d858b1eea00f45df9055178240fc716822b17922f0c2f28337066645fa2c5c24504922f0482a8bbe813702d4010858f17a2103c5e78413179a39ec39986a10e6237ec717806f082a2f541fa80d1054217a41158bc10b16026ca15806117722f1c097d191025d026e04b8003007e00f45e58bbf0f2607dc7ff82f30622026a115c097016a091481f822b00ce2f24179941906ee2f8e1c18bbc90570e5c1cf8bcb18662f3a412d06117a905561fc819d028205540068be282ab05040aa479d8f3a12420aac19d02a91f5e1fc8ede8d972f345e0829101a20fd42078415179e2f5403783950d1a025c05a81ab17721fb439887331bf61a84365882484cb10545ea81ef01a20fd40fb81ff177e2f0c132904f1eba0c4e0d581ad06251c6e20988d7016a42a238bc0b508221c5c14e88d721511c5e2388411178a12146058bb9204639ac34b86c1047208dc17982a9025a06a45e446b7816a235c7434317978e0c5c5e2829700da351c06682f306121f5c5dc8bd11fe6038c05a83f5078a3a1a18bc297049a01b46a39421019a0bcc15783170496091c5eb8bbf0d6e07dc38b806107ea016404b8037007e2f2c5fd882b179e0ff45e647178d2e1c547b64317978a44945e4831700e627ba18bcd4728420bcc067809705ca3db438b871b0d3638a4a0483171771351e09f940691af235c8d649bf9e422f5246bc0df177a038c5e8880d978e1f5e179830906062ee488a8bc88f3300f406183bf00c62ef412380df17891e2e24a8097204637dc5e346fd84860a440678097016a1a6c3758067131e408c365c2f3026d1b1e1cb9283026116e65e5803f04861b1c6c48e148b632ee40d48e808b0736345e543578a7a158a116c13708de11ec98d42258b72160c5e28bd7081218345e3822506ae2f041218291019e1b2c2b3857b179a08b45e986851d862f5415190ec845b2f5c2bd8bcd0ace16e42c18bc5081218345e3822506ae2f041218291177a033c0a5806726b6217434b869f0dc2027c7618e130e0216c45ea822d06f20dec1798ed917911b2e2dc8583178a2f5c204860d178e08941ab8bc104862ef47028bd3029622221abc0ab0afa08ec2fa830906ae2ee22dcc40921b116c615f834f0399089620480b501c208941218bc1055615f4854422581c2033c30684090b7208945e186970de61b2c5e082ab0b610896031803f007a0892365c0971c2638b46f9856705e63b145dc82f517920ab42f885a71dc916e6070860d081202d403a82a727323aac02d8bcd21ae408c0338e9d0fda2f3c8c585bb0ace4b148c745b1816a01642be880d209a17c45e18bbf0b4e3fd22c4c39722e1160e5eb860d08124dba216c021019e2f140688bd1016a16e43c580cd177a030c2168f311c66122a216c0cf178a03349fb8bbc87cb0a742c143158342410a151cbbd027e026404f80a1062a01641518bc1178a18445e383e51792375ca0d82f30ddd0f9604c80a100b22f0405b80a707ea0bd47008bbf05b209f46c9842c862b0f1405a831505423a9a1e2c09700560064016807700422f3c5eb83fd179a15ec86342a3827e026404f8097016a016402d8bc1179a1e0489c824307fa0bcc5e48bcf00ce3b64340869d06f20a8c37090011776508c28383c4862b2ef45e2812b027e026404f83f5016a030418a8bc107ca2f241bd858905e60d5c2d885070a3e235c0e98bd300061abe36f869b077d16c61798bbd0256027c1fa80b50a0a16c425690011776398c6a3458997920dec095813f01320284a1e91b317ae2efc2be93ad1aea500a1f2cbbd062a2f04095868107ca16242d8d16d179e0ff45e6858d181608da2c4d001078a2eea1f2c12107ea02d428f8f831dfa16342c58bcd07fa2f3c682848e862b04ac09f8099013e028404b80b50f0244e41798bc91db20de418a900117760f142838f8328463bf4370856727090f1604f9189095a398c3c343158d020fd405a80c1012e0cd41518bcf07fa2f3418a918908fa120c25f8f4b0c6a19d42d890be862b3e0c49e8efd09923d2a151d16d127a473a095c2ab055a2f0489c8bc8812f00c40958bcd0dfa2eec04b83f508020ff43658bd4812f1bf45dd83151772025c0738023005202d41e28bd50f320f9420a80c105462f4480d8eb3177a))) (q (q (ReplayFast.packedGroup 6 0x38c5e880c304022f4c23c8475179a2f541fc81a102560a645e38e991791004e5e281b91782090c0098bcd08f212145e98bd503ea1a5c39f823d17a20fec28483130d8e2f2a11ec09b018603845de82018296019a0fac013179a12145ea847917a62f140dc8bc10136030c37e86df0e8607d45e883fb0a12107436392832052391c5eb41f583da004c5e6848517aa11e45e98bc503722f04148809b018603845de814b0342142c18a81d3179e2f1c1bc837b17920c14960867709de12b47ea85df1b61004e5e281b917820a4412181f50d2e1ca4709820104fa08a400983c0840307d434b8729178a06e45e082910136090c709809717a203941fc83bd0026089c1798ec483eb025c05a8137178a06e45e082430136030c05380a5012e0bcc32b81f517aa11fc23a8bd30f32018c5df803f047a36947ff8bca83eb0a44121809b080204ac0d08bbd20364f844c780071e7e1bc2095c09b018637d413e812b17a106e604b80b5242604da095cef100024f8204dc1f5179a0f1404d841104022f5204dc1f5179a016c04d81b91782090c06780b504a62f248028bc30256159c7168e130d2e0b1423c8bd30f16019a162c1b9178202d40fa8bcd00b6094c5e49005178604ac1e28bb9034606ac5dd8bd500e611c481e80c08257094c5e483c5058a2f440fa8bcd013606e45e0812b177206ac5ea8d8b0b7104ae1628bd1025607d45e681b91782026c0678479090a2f4c5ea85091faa1bf45e78743083a1b1c8144253878a07d41298bcc878b0f145e1807503ea2f3402d80b5237607d42098bcc878b0b145e8812b03ea2f3404d81b917820a4412180cf00da443c71885670d360c4c7708bca862700fc9f042c5825607d45e6805b013606e45e082910486033c05a8405044a008406082a7178601b41628e31221e1a6c2b38f6b0b050b160fa8bcd00b6101405a8225004203041568bc904a706a40d68824847b025c05a813706022f1a095c25317aa026c0dc8bc10522033c121823d025616c45e481f5179a016c1e28da084a7026c0dc8bc10522033c121823d025616c45e481f5179a016c05a83fb07fe2f445e782ad1c4904ae11e8bb907ea07d45e6805b013602d41298bd507f60ffc5e88bcf1c4a3f5409585d91d7e2ef2129c1f508e22f3211ec1f5179a016c04d81b91782090c04b80b5026e0bcc240848517aa0fec1ff8bd1179e08941e2839f1c4a0a9c5e18df31c261a5c31b8f6b006e2f2c97792811b1907d60fa809f047904961798097016a0494a0b41f583ea2f4404d80cf03722f04148824304fa1a1211ec23d00ae0b141fe8253179d0b160fa8bd1013606e45e082910486033c6fa827d8ad20892129c1f517a202d471281f517a2026c0dc8bc1048608941538569178638b43788e130e661a5c1e080070c6d08f60fa8bd1013606e45e082910486033c5dc8bc7047a159c11280210d0a10045ea82a30a46094c5e486cd1b410996888913a84a7090c17a93970dda384c2bf86972162000c31b423d977207d45e8809b03722f041218225081215a4424885d0d162f5480382a283eb0eec04d81b917820a4412180cf016a1b2c1fc86850ace15a45eb81f5178601d415380c100ae2ee411e87bd1de108f60d4827d179107d60dc8bc10136090c14883f9019e1a142b48bd70ace0eec36581f5047a2f24156826504fa2ee479980731776069c5ea868108ea4cfc37e85a70dee094a13ec097016a068c0d5819d17762f545de8efd0c0e19d40bf84bf02c909960dc8bc100da0fe404d82910486033c778423d83722f040fa806d07f2026c1488243019e3bc41fc809b03722f041488243047a089c3788e130d2e18dc0038f3e847b06a438d41b9855606e45e88059044a02d40108e3c840308045e341b980b2026c05a81b917ae008412580c104fa104c5e68265082a103c11e8bd5179e0bcc189940707ae1fb40018c0a84fb2f5ca0e856707ea026c2fd824b019e02d420a840f0bc22f545e78e7b0e6238bc380874325061e942838bbd03d60de496e82c51786098c6e241b98afa026c05a823704ca42a204dc27d178e2f140dc805b01362f5c05a82a1042603041bf92d284fb2f1420981b884034dac0d58bb88373026c5eb827d224e09f45e6820101362f5c05a8bd103722f3c30a8bc300ea3a447438bc1085a183c373442d80ae2ee421687af0532189a216c19d035210b230acbcd04022f440dc8bcf1cf61cc46fd86150dea2f0414a90b30d6e1ebc38dc2f31e222ee237ac615049a09f405a8059053a3fb484246158136084c5eb41b9979a2f441fc80d104fa080430a81b90dce2f0c16e8bc7053e2f2472e8e4b28191b9e05a911d1d2106e613e80b500ee3a1c5e08bcd07f20344100809b17ae0a84060805717721adc5e187d10cee0d840dc8bc88d6f0fe4068824d178e0dfc5e48e5d05ea503437590b28c2b026c3078bd6862f0a6c86f427d979a026c5eb827d04260fd4100809b062e2f049fb8bbd019a1054207861517aa2f3c717806f207e189e9fc8bc88c2b089420786f517a10c5e18b867301362f5c2be8be68b1720345de431781363c6c5eb427d813602fc5eb858b228e026c05f8bd70cea18548a4827504fa2f0c5df824117822f1c6cd837f177a2f2418b93fd1c85162e04d8201179a2f5c2c58bd11e36103c5e78e7b0e661a849f0803d1e32) (ReplayFast.packedGroup 6 0x90c3778471204506e60098bb901362f4480d80e3177a1e045e2412d85e6027c0098bb90136030c0dc8bbf03e22f4480d80e3177a2f1409f93730d2e1b0409641f182562f341fd8bd50b1a1c5a0dcc09b015604aca1a8bcc8257004c5dc809b07f210045e8901b00170a8c5ea400983ee026c055823700122f1412594488013026c071941f17a1001600480051782002c092d12500262ee404d80c3015608ec6f78bbf048e09245e28bd701c6037c2c08bd1177a3d8c5e6400b800a2f0400480131772002c09f8bc7177a0c0c76e400b8016086c34b86f300262ee40d18bbb001200145e0908703722f1419b8bc31c2e025e0f99016801700240028bc1210e004c5dc809b01863864001803d1c3e2efc179821c800b00145df81f10136030c004800b012e1a5c7098227024a1bcc0fa8bc5202e2f0c11480131772421c19b90ff03462eea092c005177e07c400580970d2e384c11380090136030c09290870e69025e0028bbf007a002c11640058016004c5dc809b014e025c100813f177a406c10f869706262f2c00286f11bf61ccc095806d00de2f0c9e38bce8257026c0098bb9027e2ef480d9023018642dc5ea8471179a3a2c9f040058016026c0098bb9040204fc5de901b043e1a5c002873f01be2f140048bc70702408c0618229044e159c17981251cde04ac5eb8bcd0bf620ac8624005800a4f8210fc00900262ee4100800b0136030c70990870e6a04940d18df320f50806005800900262ee404d80c303ea2f141008379045e1a7434f821f0dc21c045de82bf033a0d3c5ec422f8016086a10fc381178d0806005800900262ee48438201034606ac5dd8bd504361a5c7098ed905e637cc117421b8136030c033420183ea2f14009912b177107d60058009210e06e60098bb90136037c5de819d018644a2005c00900262ee404d80c3048609141208bc517ae2efc06f8bbd027e067484387350d2e026c06182008013004c5dc809b01862f240d4800b178a037c5de813f00122f0417a910b048a38045eb81b9177d00260058bc500122f240a6c793177e00f404d80131772037c5de813f01c62f440d480c31efe2f0ca06869b1ea5002e004800b048e090c0fa8bbf03ee2f02005c09b0186004c5dc8bc90352002c71886eb0d8a05345e082f50436003c858414d8012053401e8bbf043b07dc04d80ab04690536004801317722f240d4809b0186002c39a8697015646cc1298bbe824f00fc0a6400b80122f240098bb9013602ac053809700da01bc000800b17862f3c0938bbf03f229ac5e581f5029a1a5c709821b23662f0210dc2f5044d07d604d80ab048608d45e0414d8136030c04b80b50626017c80d821e824f00240098bb91792091c0938bc105ea1fca093d4390013004c5dc8bc90352026c06180a7012e0bcc0a68bc1043601b4037800917862f3c0ff821d179629ac5df81f517a2406c0718bbd178a04fc09341f5812e01b45e181ff00de2f3c04d80a714d62efc004800105e6004c5dc81f5178a094c34b86c12161094e123822d8136030c0314127824e380c9b9421d8436002400082f300262ee40d4809b018608745e280df177a04fc82b8060843b086c0358bbb00de2f3c0368bc300120bcc0098bb90352026c10e901b177a04fc093943f0d910876157809b018602b420b80e5043a1ca45e382ff0616094c34f86a10e021d1c1168bd7049617ec94182c30582141c1bc826303ce46fc27585bd133218d2116c1ff013602ac82d86c30459094e04d80ab06263dac1238bd720b62efc861822c843b026c05686971ed62f5c82d8bc70aee195417f8635099a266210dc2f300262ee40d4809b018602ac39a8e310d2e38bc10e81f504362f145e583131ed6091c5eb8bbf21864134116cbcd0ace1f5a10ec09b01862f4480d80e3177a3da45e2421b80262ee40d4809b0186029c052809703ea2f145e382ff0616086c5df803d048e39e210dc1f71ffd07d604d80df0b1506e6711809b00262ee40618009024e156c2bf8bcb0d3a399a0a6c01304364462009c09b0186025c05a801301be2ef40dc872904a60534a0c814b1a8e2f1c5e98bc1060a11e45e48bcd033e0a648d2414d843a2f040fa82530372026c00980df177a030c5e383051792067c14c873500da2f0c11683790299094e04d9413002508b610e8bc1045a09045df824517ae004c11ec2710c1e0b5a116c21d178207d417981b91c261c5404d801301be2ef40718bd101861f1c6f98bc31fee2f240cf939705320d642b387350cee4c5c1fb85bb179d053610e8bc103ea0bcc0dc87150136004c06f8bbd06b62f240cf814c843b484c0fac013013608745e088d70ca607d210ec09b0026037c5de822d179a12145ea81a101c62f441fd847917a6143c8c081b9018626bc56d8843043a1cd2116c1b90e52026c00980df177a038c5e880c3012e0fe43f683c3179e159c2b48bd7273a2f0c14a86b3034226fa0fac1b90e52026c00980ab11ae159c36b8481179a504c1e141b98136004c0dc8bc111ae194c0fa8bd308de080c72181b9281507d604d801303722f0446b86530d2e037c5de80c3014e029404b814b0f32399c5df8bcb0f2607dc1888ffe83731a5c04d801301be2ef406181b9048a09045eb8bbf178e07d45e9814b0403399c80141f5812e02d42a8822c8373026c00980df177a)) (q (ReplayFast.packedGroup 6 0x18546e843c3943227e431786310c5214ec29e8eeb105e2884511818302be088433a8fc9143a0a542a68a25079e165c698435793c60c744fc82e314f228141a689070d5e198c6d1859f1442088432182fb05ee0d44090864907860fbc2e183571e821eea1e1c4e103be38fc1e1936f0a69198e4f1831d13f20d344838a79140a198c36185608cc7201440186630cd21af431b8a288d87014422f8dbb02351af632085930b3e19a4510822122c60d447d68fef0d6f170c1f746af8b461a7a18eca79140a053619282e506b60532115c31d063e0aa4115469f8b8e157a345cccb027e3262101c20324891a161a2888e8c6f0d842c0c58122b1189e2e183568c2b2a7450d460b89fa4562304c7910eee37a22f0c3bb091d170620d8a1884cb0fe420f4197808a0eb4393807e8327065c2e086810bc2064c0af83352312185433a86530c12189c31a41978d02065c132860b0b260d4431b460b814e1784340841509ce19d418c860722ba171478d842b1b9e0e32132c4e704ca4d0c18c42658bc21854340835109ce016c02b884d109e1ec424a8264832f17840c98ed902be056c0cb91890cae182c00b805700b64fcc08d4637909a35fc42746078c0e3eca30ac681082a3bf47eb933e8c17170476c86810cae0b9430a86090c6e18d2304cf570c12182c07246378d0217840c9815f2312170430a862788d614d421285c3273d187e0ce81ce8c2b17840c9815f1f6646222f0c4dd09c246222e0c68103820ab420a8da1200a01cc78a819317de137471d45bd8c1619d22dcc1471ded16c60a38eec8b170514413436786ce346c7cd45838afa465a2c0c389259e0e1a2bbc07913ce32541368c9e8ad3208c2b48107021622922b4c8d5020a2a92285c0d9012113be200850b077a4f7424f44eb8c9a1a0a04cc72b0d320ef404c8060899b396c68d8136897f100c1ee44518d5e1f7a216c0eb0d790f961ff901287af4f841fc8f7687a7013c0258194878b3dc43f640f581ea49021e1c4f50a66101424543a784b64fb425c924e86b31ad499f833a862703c40b2430b81e206bc0b24303869a2a4217ac40f21790bce58482c5868a2a12161c2c3048e090466442c39982090c65f42c18b92426215fcfa10ac10a8e2e2825b05110a561d383e28523168c2e08f9300a63c7a13ec27d049220f4148850d19e90a461228cf884fb09f46638d130a1a344213ec27d0482334c2868d3884fb090469b425386c23732125d21f1fda0d6c07b905b064508f62e482cf0c3508be2e98f0a845b14ec88642298c3e1142113c3651e5d08966e293c4843f00c400f8114843b08740838109124508764ad81051551086e10d8953020a2a8210dc1070212246a100c95d172507fe03b840d206107d66528143029230420f8d0930a721e120dcc2cf070d05363258cd11bba479418e838722c23392098c549145d04b62e4842a8257172c2b141278d7e043a092c3510eb102d62e2825b0b7d026e1fd81ad0e69025e1569034800f0fec06583e90962054c36c86d50e761aa41e9800700fd004e150861105b5002e06a8f34801317b42fa840f0b7d001604b82f3016a2f040098bb9000a026c0048793177e1eb4a164009812e0bcc05a8bc100262ee40058bbd027e0014050809b01862f14072828f00122f0c5e682251aea4fec2b38bcf1eca16ec875409780262ee40058bbd027e001404d80c3012e2f14072828f05262f0c5e48225271a0cdc34b8ed51775025e05a8bc1000a004c5dc809b024a2f2404b8bc30f5a2efc0fb83e4812f04945e480b51782025c0098bb900162ef409f809b018607fc19b8bbb1ce200dc01e8bbf04e20862092c09b01c62f4405a8bc1012e004c5dc800b177a04fc00280a1013a030c77f805f0d2e3ab488440b5978e004c5dc800b177a04fc04d80c3016a2efc01e800505322f241488bc506fe0a545e18097064e0bcc7389076816b001414c8bc905222f141bf82951786026c04b80131772002c5de813f018602ac05a827103f20cdc16b82611776173c1bb82f300ce380c70d4097800a025c5e0829105320a541228241178a2f245e18bd7177e2f1c1bf823c812f002c5de80050142026c05280b5012e2f24149942f178a2f44406814c812f001405081248017001404d80df178a0a4c5e4828f17860a445e080a10016505434b400b8136037c5e2800505262f241488bc12802385a004c00505262f241478bc305222f048928d80800b004c04d80c3000a04ac5e6812d0012002c80d83fb03e22f545e084710b6238dc5e3400982622f1412180091781002e0028131013603940058bcf177a04ac5e680131772025c5e081270d2e1b047098fd50ace50443c3400b80262ee41ff800a824f2ef404b8bc100262ee409f8131013603945e2812d000a04ac5e680c300be049c0018bcb1b1a159c8cd9384812f04b404d80ab22f6004c5dc813f02622f1404d80c326e61a5c37981b9012e2f0a0dcc12d000a04ac6c08bcc801304c45e28005001239da098c12d000a04ac5e6809f00262ee404d80c301c6037c5e88bbd07f60fdc0f8813f17aa2f3c5e0839f178e506c5e48131221504b6002812b179a027c0098bb90136030c179812d178206e41fb8bcf073e07d406f8bbd027e1bbc098c245026107d600282f3025a2f040dc83fb17aa04ac5e6809f00262ee404d80c3178a) (q (ReplayFast.packedGroup 6 0x138449e8cb1188a19d20fac4e7182101660fa884119ca01648468023002e204c196811b069a2f9c0ef87e483eb1f34672805900ae008c00b850709560cb408d81f499cb4b9c2e58f411991016632b805899af139c3804cc9a3b6204a02cd08d00b2015c172835b0645255e02d805900ae331c1208ccb019a255a663ccc31a1a14346844cc18442165c9714c4584fe0b6261dc059187609041238c449877016461b8243187532fe6228241187532c684680a7002e24f48b3808e994b016487b8c5299430d941914c9f89ca19d264ac4d91fad324e26d8fc098b7328462d4c0f8292050c6074c6782960b0a61acfb71f7921864308cc70482334a619c4ad02a5307e04a8060982706840e74c1180b6016402b82a91f79302e22f8dbe97cf015c87787cc97cb016469e4be386a63fa25efc4df0a59297627b901c946b076c52e49f180a228d2486c90d069a27c231bc36125a618da403c6310c5a18cc403859097b7416c8d848a38786228c2ff4bd9976611643dd4bd58a8207dc2af437586ea346a58cc3e90ef9244e4898c1e933301cc8f9491397ca05cc0b48bde91e3301c0b98ce6914f2c443f1c3451519131e263840d13311f861fb83e9083a229c0404713945e356a1d8c44d008e0ec233dc167239d112631a84478892111c01a45e38d0614bc31f852c84531d2c11440ff81fe173c2ef871281ff2414489825b23f22f5448883530c8219ec3db87110bc621b417080ff0b9a247c58c88f081ff241412d85e310da0bac1768bd9016a17143f18ac301fe29ac94445e3920a2f642f18bd517ae02d412d87e10fc60ddc060833b067e0bb4175816507b64fbc04282170545178e2f185d30e271c4c8fd4bd997aa241412d8631067621b476b4bd7881e02d25eac90504b60b9419d835123f214f45ea92210c7219ec3db87a317ae47ec83988f097af173448f8b9311e11c4e48f85f917ae14f43894bd78b2e23c2389c905016a03fe482891304b647ec29e88f1057617fc3c680ff1af2177c8fc923d12220b9492886551f5e3fe48ab8d7681ff244c8fd8905158623c415d840f0a7a01dc3f1891f01fe0f6c38992210c761c5a561d1650546189c06d8f7881ff14f412d8217042a3d0c86880351f5e3bbc07f8ac28e2724145eb862d05c218cc1a4834517aa244405a825b17b20cfc1a88ed9055a2f6c2ef85cf123e47ec3218be307322f9c478822105760bdc2ff86930e252f9e2c9880c97c7241454eca9d01692f6e2f7849109252f661a4834512360bb43168633079a053c19a91cf244e479c8fc923d0f6a1d6c2468fa9095224725ebcbd5016a096c2e28faf067621b4156867506ee13143228d770c692f5605a825b23fa192c172925122ae35dc7d74bd3817a0f725e8c45f02310e960a183a502512f3e12d8eba979b01d48de4bcb80d639d25e4c36106752f1e8538f8b25d125764ae8d9e915311042464881843a220408588a8978b32c40024bc38a86325a5e0c03b019a051402f4bbf80da0a3c718484f909e3a4c3f64bbd8b4a46725ddc89f150e12645414a7994f22a225dcd2ef006a152c8524b938c76166432e4ac5928e166447b49258196249254ec40f07b929e62cc8986940b200c14549e78286304a46ecac511ba257c0828aac937f04644028114931f00c400f811c92bb4cf488848d38922266424748a180d612c41ff86b88437086c469810b114124961f4892492b710e47f0492587ee1a3a46dc74b1ba122ae4558925020e041455548ab91b6220c08588aa85070b741414953986a04ec64949238212319a14cc299052e345246bc33104551ec61a28a8a8ddf066c3d8463f81c21bba2b6c63f0ad9092e174824a8b17066c2c544cd81de1332228c03f08a1055606a815491ab035468748a580da4ec2432c0cf2719133e01784ce8d570694355485d84864102427c3fd220121361f394268a37146c432401381c6004a424c0cf19ad210e062936c907b0b3c8ee482b80724e522a2c6530a89209e09e88208faf00b43eb48258b92369a411c4db1f3d0c2e0bd830a901b170c78f480588724e92401c0dd1ef11fee1b8931e899f006c26747f382963a123ebc0191aa11d3632b874c8fa30b9c94a47c5880a1b0a3dec0d91ef11eee0278dd88f63031c9f847ad83464df2152c26726fd04c602b807503f203bc0278035054a06f47c783330262381a3ccc03d04924f82315c2a70b763e3a154c62b232908ee154823a8f27172c7a0478b8b4633423c2c23720aa15042af4759a13e0cb2155c647219e444c15591b28e77433c15585f2841308c4104473189c23c3c7d6471ba44e0cf238bd0270cb91a4627086908be710542f944b5886a374425a871582063dca387c67b1b821802380c4e127a51bf6323859f0cd51bd62e58fb28de345e41c646ef8812025a35ec6bd1fc11bb6252852e8dd7137c7e446e78b464d0a36cc59f19a11b5e9c7842b0a5912ee25d8e608d9b194c24746cb864204da2b6c5390ad9056627f81588d9316fc15385f48d8f3f9c2fe46c38a5638aa2bbc57713ce2f6a35ec52d1b1e14ba357c53b2509198e06f81ea8c2b123c07792e0863b0c744b9454d84760aa419d43c38b2e39a21abc25f04110c764f1831d13f2040c1a689070786198c1ab8da30e1e1c4c2c9859f0e961db45108e691446170c33a8fb31e82137450f8a1b143a) (ReplayFast.packedGroup 6 0x3eaa75dcf871bd6164c29d8e9c957b07042824a5394a60d2c55e4eb3853a0a12750c5c71f6e3a1c2478e0f072e3a7274fc6571ff53a762e38e0f1e0e157a749c4570c6939ee9889274861b0c3432c8e849bbf29f46ef431b8ede0a1a186ce7b0cb2009c2e385931d260c3474e8e9f1d660c147ca8ea106353ace74385930b8e00846838e0f1d5f0edc756cca521493a7673d830d1d16164c74e831b8b8e157c3dc90a4861b3a4c2c985c71cf63a549958659004e3edc43d831b024a046474f8c1b1f2a0c3418086351d43150429e8ea11fd93a9e05e8a7d1cc1327e2e38c9e9d43098414d80ab26693a7e1c28dad1c563f4218dce8b1d3e4c1c21f8e9f260e164c73d85c70abe18c4314831a9d3f164c73d85c70aba3a7631886291d393a4e2c985c71cf64cac32c8027092a12ac68386571d3e04947498f2521e6324c913921e9d2700842c98e911c1e014c6528e9306453a463188e909d3f171c87985649d3b150418dc35b06353a661db8d389d1f18c47474e9591121664463431b863608dc16583869d27171c5ea92449d23150492283229d1f1ee42af4e8b985a00842c9863f847a18fc0dc4e878a7e2572742c0270eb93a0614e93829cf719649438f8700a614ec2e380210b260c442a2cd07087234f2188c65507723edc2558545078e0c442444e77868a49f273ac44709ad39c600d808e985710e4249415988820562112c2e506b60fbc1124be585ca0d6c112d21f1fda489c112443d887a34f2366c44f12410dae1b5836d018116362318be48b0f04140e28c2a8b0b18bc2c38492862316342c286cd026a0c4475e8e3a88c7118c232424fa3021094127938e9cdb18e42748772898318bc24084c088d31eec2344e6b83f23fb2733c2e506b648a490f4e6386b60e2238dc71b0645397620a8d469c970a4c04d431f81de0c7a723cca50c692b1e5638e43868a29826c0c4431b0138f631c89e31126286c91f8a1c87070e0c59b4e3792e60d3c47b4e35929238ce1a68a8a9c5b106c59e4dff8a861f2a09cc1391bfd38a61a58a608d7b10e426f86bc9c4b12944ad46bda0f2129435e473183be2fbc398870099af335c8914ce9994e04fc6744e2391ee0d344c34e1f85ca06ec19e4e1ba44e0c8a2bac3a10ae9385e56a8b3d044226a270ac3610ca2427c9e08fec9c270d2c5104e058c9e13f43414e0386962a3a700c5f3126137ee1a6889e9bf324ac1a68a609beb0d345464d59809a0b7a6abc1571a1d300628080c0909f12c44274bff9ab230041f483e717fd30066ab83ed180135666018d5d07d635626f9c34d125537be1a689449bb3041c83e4dd7869a23da6e7c34b1449372e4a0834d150537262e48f951b2a08f26e0c36125a64ab41b3c5db06cd36c68c1894c9b4f0d3449f4da19b420d341a789e29b4324546cfc34b120d366e264816505da4ae25ecc3ef1209005e00b8bd8979b005c5e64999802e2662224c0170891111e00b84468c6f005c31b4713802e1c4a6c7c017275d2ee600b8bb88f77005c3dd4d89802e4c7231fc0170c7d1cc600b87308b03005c2c042bf802e0afa0ffc01703fd03d600b80f49b03005c8ba4d7d802e372a117c017045d0d9e00b83669ae3005c7124d5b802e3ffa535c01714d5163e00b858e9aa3005c8c94097802e025a6a3c01720a134f600b93329a73005c7d044d3802e134a69bc017241934c600b93629a27005c9c84d11802e4342687c0172695343600b93229a13005c8c3485b802e216a67cc0171f3533d600b92ce99cb005c9924bfb802e2fea664c0171df10d7e00b835e9963005c9084ca5802e4bba648c01720c5311600b8f429877005c96b4c11802e45da5f2c0171d5d2eae00b8df894bb005c7484959802e40ca4abc017200924ce00b902a90d7005c81b4847802e3a3a420c0171ef9075e00b81d69073005c6d0482d802e3722060c017018100d600b8034887b005c21e4813929a0d34547477b8f061dea3fbd25f15c5041e0858107113d178e00b864509ee12a42f147e5868a2a1a3e6cea113651d762f9866592b224c22f9c345069224521b4ca89069a251a0aec4fd0882479c1b4909f0c8a13740ae886b0cea04dc2d992590925168690e875c8a5f03e46fb438394b22d2218cc0170c9a17a434182ad247242b20fac2e51db1048e12d928b0169024e04990910096189a05cc54f0c6902de31a80a7802e35c202dc4d90a5d016600b89631f4a09642234057835e05ec0f14025870645a2011c0df1265005e3fb87cd00b60164254901d2106005c846802321ea046c9a18a5d004a02dc05380571072204c42381090b4230ec2f98f1b06fe1f949d0405780ae016402d90830ace02e202bc7cd002e423402c802321ea046c02d84a900ae329487b914d192102e68468059064a435202dc0590632139c4208025211a02e405b8bab00b643c42d1812317ca1fdc4ab838323ce17d2091c0590632139c334901c80b7436c02c402580b2016c02b8017004a07d410c85cb0cca0c6409184e721ea407424986691f6d199600b802504321bd466441f583ea1994105805900b6015c84190f50c920c64273849308661f3441c882d1026042493d870b8e16490a0fac059210601640fa83188ccb016424a86650046005c01282190dea04543e680591756423424a8ddd21aa43da5f3c39107591f9684680b7014e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x223423446bd89e61af2446c7cb14f222349528ac4911b1f2c44684689367172c6db488d9b361f2c61f90a314f24bdc3e58659004e3f2426e8dd726ba16643e5888d136626b429c8fa69baf0d145868dc9859e3702562c7cb158936f618d8284987f1f2c61f4db7851602246024d9b8f9611a46d08d8da1460fba61fca79158b0d34562488d8066265c2cc8adc8f9700844468c3f0b96164c29d8d0723ee1f2a6acc0d9050d0f261e49334987f30fc6394ca1865a18da639c3ef1b4130fe446802112b714ec3298439094a20144ad83b51b1d1f2e62287ca974f06ec6cd4a1381ba1dba48fc659065a1294398488d923e2e9c29d891f1426164c87393b3041600cc61f859b132e18f44468888987f14ec9d9820b15c218f444688ca974f2d3c2cd89aa959f013449e4a13923e284c1a590e6942736f45124a059c8a2ac24f6c65923e9247e48f86590baa3a124d8c0271209247e75d8e8b0066393a46bc1df07dd22f632f89868fa31554749473ba0b61cea08bcbb3022d1d36687922e8d6b098494d43c981ba0a1a112c0351a7228ba019c033044a29e2019c2250066175487343c589fa136c84e430d888a3a7a112c22500661964010859308d2171c18684391a0e0f241db8ca5214a150469c924502660f121e4c22508d2171c2c9830d1a0e10e401986510cb200847c28e0f1b4a18c492283c502661eec01a8fb92736085c23a909f12090f163288ca111ad0c3601992b5044a00cc234830d1dc24bdc2ed83750042177406080c30b9e171c32c859326ba4c1c45e8dbb0792301401b805109563a540848c7b18e630fc12483c4879300cc32880210e990c3601992b5044a11a42e380330bb6173c2c98f851c1e14fc45e8541248a0f2c31792f70ca21964010935d18c213f42558e951d3e04243dd86b518f6314c12287cc844b00cc32880210a76266c11284390fa20f241da830c879314ec2c992f90aba4edc1e44225806614ec4cd86510042164c48f82250b360d2c4b9804327661d361728d5a844b008401985d5068a1d3475c8365213e346c2f584fd0bbe089c1128fd31a8e139248fc53b0b2615742e5891f0b36197a48fc0330baa164c29d855d101a172c1a58345044a4a7c509490d89fa3d62446c1090936189240bc9ed069e0fbc48f42a9a45a2e5424e88d884672a6c54583cf156108961a583ef121900ce0198225055208ca32fc34b12e50aa60108439094a20142348fe10a760ed469e4233806611a4119859b00660aa42e58a8d0b3600cc5a788cb16f2289424d81090c72083c31242a9806608cc2cd8a8d0b2614ec01982330b362d3c4658b790936042431c82a8846700cc11984688c4b197c3d0874b0e0a189417842a98cbe1e843a5855d07561152119c233044a00cc32c90e705520cc440b86731bae077c4468e551fd9205e119853b0b2615740298fb724b60ee2154c03321ce08cc29d82250b260aa42ae85cb1bae0d147bd874d20223eb40ef881712790aa6119853b055213061cd925a855300840298ca50b2634f415482310e250aa626082a8846719644d883310b264be432a82250066439c5678dd70a764ecc97c893d03be4c8411949b18b264be44d891128467444c339919d0a6a08cc29849b1844a00cc8738acf068a1d346eb893d1ab21ba2112c033044a11a2484c0bb01520b6240bc36325b20e3239dceb3046d15160558e5e88d319644d889b50b322daa188d21f0661089611285930a764ecc10b85cb0042151411285930a764ecc10b85cb0aba1964188423388e21cea112c53b0caa00841198f7b1bd6089421c83c900a634f21e4c0210b2615743398468844b14ec2c982250b863f2c11f42258cb214ec11282330a76195417283ef1fb636dc1b68ff91d7a35da119c53b0042164c97c8233076a1f2c173830c8467164c97c919d0caa00cc32c84ab10f60f24867873b237246d41198dc505b2414c5f88e3d14510f2629d85930cb246741e4822586620b9475e822487930f242c9919d00664e242c9919d0caa3f6a3a6c99d0b362c42186c53b076e10f2019c30d0dd600ca35ac9a9062f166459e41259d3e0452019c659004e0c342e385930066010c40b932b25ee363435a861b238e0b440928217062e1d346dd8bfb1e023f4c73084d9017a495a3a6c0330b26171c1868125042e196440b932b25ee36340219245004215745d38d39082610549044125861a164c2e386b50cb2009c40b932b1f6e15942af919d1b763b848408e61017a10547a8909702ca125409291d08d6b0c340198659004e164c40b932b25ee36342e38043248a3edc01084250846242450282170ede2e9c77086b50e9a08ba35ac6b5050d2e9e2e380210b26157440686291a724cfc5d34a05940a1592484c30d084600cc2c985c71f6e00844238d931ae624226c6c5931d2a126c0928dc8902f171c2c98fb70a76496c74e40338b8e164c40b80331d21205e2e385931d76205c30d8e9d0a7a371c7f68f1c902f0c342c985c71b1a4c1c40b8e91803e086460248178cb2009c18688170b263a7429e92651ea2489c21280211da647426c6cebb0b8e164c2ae853f1e7635cc6c9922a986b0cc41904817861a164c75d932b1d223b8461a8593102d30d66c685c71cc213d461a4e918cae171c2ae8e871d2212540924d8d8cae171c2118fb71d42147c7de83cb1b1a) (ReplayFast.packedGroup 6 0x12744aa4b29879e1dee849877b07852c8e9d191e307852c862e182390b062f5258fc0e3085127f62c9880d08d1180e28889fd0c052c76220924a9637111423f8df70d0503d601a80f501de123258bc86300920a8a516ce4517011f063e08c29027632224b2cbc5187122ee20a86c8838b071445d81cb12c924ee7228a2c917722ec0e2893a959b02ec130886c95972dcc5a183cf16b925de7aa8977159306f419e4ab78296050c6464a7f867621b41bb48e9827615da441c8e9110529ee7aa84750f7d29de221926c8beb02ac05685f485b70a8416d4a71a4de135a0e2c1c7038a2cca474c8e9039222ea1ecc3d91eb5299e2e38562906f01dc0388bff106d07c6320822103e1282e99e83cb126f24dc2464807878e201a504c8c3119e13a446249f7880e10aa4f0c1bb0915276629f90c4939b13e427a882c8d2b1a544ec495392a6051409f8c1c934f325c2c8487d844221f24cfcd3b1b0200d249ccc7918d631a249bc0bd1c0d244e5bb8b4308362d9a488c5c70a82158a46cc8cb117e106c462486992260904434463f8c7e30b245ccd270286326245bd0191cf2031460148af915e09041218d02915f34641238cf6913b22741218c5a913b314c09d8c9a9137365474d463fa0d218fa134ccf317ea09a468a4891898618d2443c27125f920d60f280bb05b1204601d803900091fd606681d28fcb038c7a6469593860f3c4e64685854217c2304c6092611135669c8eac85af10ec16b839909a918962b1862f08cd0d1e26e815f20e10cae03a807105110c6641a8847277a030216bc43b23961efa114cac706560b5c1148319068e4baa18cc62505ae0c62312c22909360cac16b89668657189416b832b0631189616b863d045211a424e86250cba1e7c6bc8685068a419491e8a908d0b0d1c50f4625956e0b5e3ae82d7268e08a416b85cb1f6612743f242d784521e4c53a42298452299c11482d70f6222da16bc62505ae08a471989388c4b08a43d842d784522a2c1a28229126e08a454585cb0c7a1e4c590923f21ba2caa114c2d7045222bc1a2889a845308a416b82ef94e227dc52f422985de08a416b891085df08a416b920714bd08a611482d71c8508a616b8a5f08d20bbc2e586610f421d2c32c879315920424114862508aa082c1d58acd0be7272488942ef85ae11a49528a5f1592198408487a104521a549898aca85af0bbc16b85f2865f137c7e942ef8cca0b5e16b934705dd0cae1a38684863322441a5889c85df22d416bc4690c7a196c3d3869305ae0bbc443832f12e10bbe177832f1db50b5e19582d705de11a431e865b0f4e1a4c3b6832f14f61fd445c83c31022278453b92ed14fe13dc18c48b985ae0cac19789850feb18f41a58a09247e4a4c505432f8b963ecc195c32f0fea11a41778a8d0c7a196c3d487750f4e1a4c1958887857617fa195c32b13191fd6537832f868a22e416b82ef08d22f6431e865b0cb21e9c3b687a10e96098c3fa83c30b960cbc443853b0ca612ac2138d6311b2317c0848b1d14b22c5a46cd23b17664c9c808812a910f437458f8b3126062ca23fac65b0f3e35e43d386930fea267c46c888725ea269a45cc2ef05ae0d1431e8b2317b222e4400c5cb21b90b5e1778659065e20045688b1b165a0aec3c982d7094a350a596c2ef0f263b6a58dcad10dea25c2400c2ef0cb20cbc56884691002204458d480188d219641978ad105de0d2c3c98801163712944ad85a51ad52b463c98bd88657072c195898885df1d7485182ee9103044c0888d3885df2f6432c832f0f260bbc4408345004e12ac99785d52352349c1108a8891030bbc32c832f0f263e1c40782390956342c6938241265d0bbe32c832f0f2618f41778fc909ba009c25585d523522204443899e9103349c1108b0c85df3e1c32c8469065e1e4c31e865b0f421d2c2e3880f04722b447e484dd269e220444384ab1a16317c69382ef1343088453b4887910e261491f89a09103267c58f88810442348a568c793020648ec73d8fc9095613746af88811ba22c22566cacd15a2429c5e387a7049a1a4c847828492230d241a2891091b34acc6f6910719c617f2440cb17079e2c6a10ec881043a236245cc8b9247e2cb2600c503180133be0838dd91229216e643814519dd02fe05f885a8fd303143f44e1f8a763a1a1b6c36d1c3d1616314858480b3422402c42a5818a0a920e8c0d503a1397e26e8fbe899f00c42674e3d8312117408c4d09a182342225bc339096d378e01890cc93934a1c4e4485b8166216a3fdc0bb0ff51fa602287e88f0b069c6f142ab8b3e0aaa14ec29d0f0910b60a4842c9baf034ca07400b8342002a003c1a7000d218e2e293e883a306840e84599a5a6218a2cac5990b2908fe2e1823e9a234b4c68849f7869627da53acb07093622d2499c635073a1164993437186e60dc4499497192e24b7a507ce77141e49f22d7ca750b5d36de1b085e9244a351a6cdcf55067d343627b8f2f070214ca57bcaf70c6925ae1a6896a92070f342d6488d869a22344814cb3a4620d348f841018c5e18c43148101037e06f43414be182c239d218dc5c9063620f2434d36917c221a46594c3f86e6346a40dc435103525be1a7896e95e700c422192e0958b2bfc24b8af294f307541c581c1037a122a4aac49b12a922361a592148f9729f468644698f96)) (q (ReplayFast.packedGroup 6 0x8a42d583ab0b521bc425a85cb23fe2f1c31e865b0f421d2c722896b170e214c3278b23170a17ac2f4c5e9165925ae1d58bc70c7a196c3d0874b1c8a16a4378816f096a172c7d987a70d264c245aa45ab8b521bc40b7893b096a172c31e8fb3111a2f1c32d87a10e7a172c2d588df966e206e1c18a308b570eac5e3865b0f421e0c3a585cb089e3914310881b170e2e3495993bf0b55206e1d58bc70cb61e843a58e450e7a172c51892b716a916a60b7893b045212d42e5856d0de23ecc4468bc70c7a196c3d082e30b520eac09585370c6218a429d879b1f1a2f1c31e865b0f4e1db440d8435174225ac5c0481b975a39a45d445a9978e18f432d87a10f061d6c3a5896f1036237c5cd8b8f079e16a246fd1031c8a237a4b7ca2d1711206e5e3863d0cb61e843a5881b12d639145ad496b972a2e3c52c8e6c927705bc25c84b490372ec47228ba08de312d4302c80102dd12d62b6834b127605bc1f78229096a125434884170c3a1c0452284e70cb22234931856d0c7a2f1c32e87a10f3e1d6c38686f112d618141578e3f06a24aec66b8d01146e0f3c52b46f194aa28cc51f881b148d12d632c816f111a24ec11483ef24c618740ef84e10ada18f45e3865b06961e843d3874b0eb61a4c4c1896b12de05bc11481df09c22f1c32c84b509ce428420b86f0930729545198a3f0e2a291a4b7c3f3148125ae1f98a48927705bc446891d0c4e0eac2e1856d178e25ac86e893a92d70d2c44b493b8c7a196c1a587a10e9625ac4b78175127628aa4b7ca3f1c8a291a4b5ca43147524762e18fb2911b05bc32c888d097208a448bc2cf1b82009a446c16f0cb2205e1978d8c8be7428c0b7456d82de15b42718fd3111915b62b68a8b102e05bc31e8bc7111a1bd440085170cb61e843a589170b96196454d8a93152a2c8c7228a99075617ca48bcbc70cb61e843a5873d0b9619649248a87075630f4483ca05155122362b6816f07de205c2b6816f04522f1c446816f11f71964931488d8452077c44648f9955231d45564715a6161c546e848f3956231d455a488d951a21c663a8a90902f171c0b7856d0452196440b882508a7009c73f8452902f15b46c6816e8adb170c31e816f178e19647d9856d065e3d045548a93154605d4839456d8b8605bc7d986590896475c32c816f08960cbc2e18fb30c4e0eac31e8bc70cb61e843a58e4521ba2ac44f48175155d0cbe2e7802682eb4094984416f82de0cbc0ba880f10e215b47c38b99102e23e22b6c34d0ad9205e167881690e30cbc0ba88708adb05bc1978175101e2e644c588fb10e105d62b6832f02ea05bc7c3880f04722e6432c888d059e0d3461488f2911b15b40ba888c8adb05d40b78983065e203c5cc88fb1871114e1b08f9482eb31240ba891517320cbc0b78f87101e05d422985170ada261c47dc2cf1f0e205e11c8659185115b64b78bc7151618f432d87a70eda39a440b45178cb2475a229c32f02ea18f40b78bc708a6189c1d58aef111e196c3d0874b1c8a325448d4453973205bc0ba8a8b1f0e2f1c4c38a8904424a7c5488e4123c615b20bacb99065e05bc1a68f87101e08e432c8d9f059e30a447b416f82ea0d340b78a8c82eb252c0b7cdf902de0d34197817512810fce32c832d1bc105d60b7863d06960d340ba89070b963ec44a1923f10e905d60b7834d127e2f1c31e865d0f4e1a4c0ba930911f505d60b7863d069a36845e3865d0f421cf42e58a31083625120b7cbc70c7a19743d3869302de05d448b9309123905d66248a8b178e18f432e8c5b02de114c5918bc70cba0cbc1a7865923ae2a2429d8175075604ac4f141758f521dd43d0874b0e7a11540ba817907e62a5c950851687e725ac1f944538f4e1a4c47d9309131105be0b78453122916be1e7814f0b5d114e1a786592492172c4f1416f98b618f448a83ab18922a045e3865d069e1e84545875b0e96278c2e58fb1150a10d4985816f08a5316e1978a829893189c5778da093d32a4c7228a94923727a41a7891a987348544ef48fb91f62632312c7bd0f661892197c65917323684197883d1efe388c1678c28865f30e46f98c391b4e2f1c31e865d0f421cf46d085cb1872388c1978def069a252c61ec41b146319645184c3994c20cbc7118b991b422f1c32c863d0cba1e8439e8c391502172c5e38659151a25ac518c605055e0a2c14280791efe0fcc51887d8987320f41678f7f18530cb467f48fb869a23ea4b5d2a1150d1bc619686f080f7083c03d495f83c208ba197c32f1b41249e2e18fe29233172c33a87bd03b207841c0812b1ec24742447c86f093621c64b5891890df21c41a6834b10dd21c6447834f10e1182e327860a910b2214493910312bd2e661148627120a2bbe431804d054526f63298d3686af0bac1ab49bb937639144de49c58b562bbc5cc8de913893076465849b169d0d5e8ce858306ad27ae82d89ea96a72d4c24d88ce8ac315842b185c70b49300e506837f06752f1e2c9919d08d12cce624824118792c6e69c844891cf194480f8b1b06450a0e03a8071014a02c414148e5a7d6179a470c651064611d434148d191c20f3c46848e39aee489c24648b391ca238c4738b2311652b369488acd1aed0f4e1e993048bcf179c2f280c0966346b41c54b2d9802344a595c78f26110c662e4831892ab10d43cd487790ee) (ReplayFast.packedGroup 6 0xc8c8e484751045049621c8fb508c6087c09242338cb20c1c11985cb13660a2c2e584530b4908ce11982a907de0c1a15fc01d005e4c1c15f455386b60cbc314812b27661ef47ca85a4860f08cc15480d70cb20c1a1cdc4fd213d0c1e32b83070b960a2c197cfed04b2172c1258f1306b60b9439d871b06462c6c026808524921d8c7ca43079fda3714255856c846708cc88d80d68467196406b8307046604642e585c706b63c4c1c5850b0b4a1584314805504960afa119c30701ae158c318835b1f6208cc1c3430781ae36ec19786e91c7e0bf41838dbf159e3cf2197c0d7065e172c1cd8fb105ca08ca197d3070552035c32b85a90aa60cbc1728ebc8b53035c6dd83570b5219642d2855f1f6218c406b823393d608ca2d4c2a901ae19641138027262e3de441285a91b8e3fb22d4c2a90cb2035c11380270b8e3ec432b9307065f0b9456686348553035c9f586270a7a0aa41da8eae85531964154887b065d12d61ad8386865f0cbc25c8ac3065f170c33a80d7065e46742ce862705520eac5e385a909ba0d6c90f817f07160abc2ef86610f4e16b434985ff096916a632a853d0b0313941728891243d0cbe1548659233a16941978627260e4914255860f0adb22bc71b42a9924e0aa21cdc28b0f7a0e321abc675243e398c0ec93aa86ab0d9432885808553170c7d880d705523ecc32c82e506b6487c913919d0b4a15f49e242a99f0e203c92280d70b863ecc7d8823385ca0d6c90f9227228105be963863702fe36d206bc16f01ae1e4c154816f07de05bc154822901ae19649528233178e498c11481df07350aa60b780d70b863d0206bc16f06ae16ac2d480d70452172c33a91ff0cb20d8415492d3058e0d54600915886ab18a432682d78b4a4eca06bc2330ada19646a2823306ae15b42d5816f045216a416b85e906f22f1c33087a10f4e1e7c3c186931af217cc30292a9220e37b414981ad1f3a17f41aa80d707f61c64051460595fe4c2457645f395ce4c2457c45e995e22c045748afb16064bec57a45ab82de0d5c1148659122e16a61ab816f07de15b60b784e11fa605bc1ab82290cb2498c1ab85f302de08a40ef8233178e0e6e1cd856d069631d4536456d98ea280a1abc16f09720d5c0b78659065e2cd48ce4357846615b432c816f065e0e6c5e38357178e08cc31383ab0ada16ac32c816f065e0e6c72086590bd20d2c2d4439b94d20d2c4ff4357958a2bfc57681750cc108ce0b783570b963d040b783570c3a08a42e5863d178e196c119867505520abc38b42a98c0a0a2a119c2a9046618741cd89ab137226bc4d189ac8cb72f1c31e816f05520d5c30e8229073619743d0875b0cb637244e389d71382272c21a92be8cb705bc15482330c3a0e6c32c8027138e275c4ed89c113964bec4e84605831642aa1cdc60506ad0b5e2e584dd23fe057c838812b13e20b5c1dc839b1a1118760b784b906af08cc0b7835707dd17a68eb85ac896b0d2c25a45ad8f421d2c90589e902ea241a1abc5ab178e18f432c816f065e08cc32e8627075614f49f582a906ae17a42d68897069626444c48175131917a627183b7076a32c401a845f02b629322d6c7a10e9626ec2d6897d069605d44bc45ad8f421d2c9058175132116ae0b783f38b864372119c16f0be608cc24a83f30b9616b411491ff0b5516b62d683f382de19642b6822924c615b42f982a9178e08a42f4897d07e626022f4c99507e62642119c16f09c23f4c11945ada63205ba119c16f0ada08a447d816f0ada08a40ef82a9046617a44c0856d02de08a40ef8233178e31d2119c5f3178e18f432d87a10f0615b40b7822917de16b430e8233069628cc5238a55079e424c4ad8a50846708cc545909312b62aea30ec6bd0b5917a65e38c75132916b60b7856d0452077c2f98bc70c7a196c3d0875b0e96138415485ad0bd218741a581df09c225ec63a8a49146e1c54520461d951623e44798c750e2a2a7a2f4c98306962ac454d8aa90e2a2a2a2d6c16f0ada1874114456d8b863ecc0b743f189c604ac440913c85530aa40b783f10ada1e4c1f7456d82de0fc4114891f05510fc6154856d0c7a05bc5e3891d07e241cc1a593150b53287c0ba8a18896b292c5198a47147239b452d43f182de2234154856d06961e4c51242a98ada0b8c31e816f096a172c378893b045247fc2d482a920e61e847d983f1025614dc31886290a7617a42d68bc924e62f348ac45e98c7a125c4aa885287e305bc25a85cb0c7a0aa48398fb30f421cf44468bc707e2237a2d6c88d0de205bc25a85cb0c7a0aa48398fb30f421cf42d48bc70cb22e5c40d8f8116fe13a45be43f182de24ec11484b50b9647fc7d985a9111a125c24d83f1116617ac32688450bd10fc62d4849707561bc40b7893b096a172c31e82a920e63ecc3d087830eb61cf40b38bc70cb22d345cb8b5516760f3c6bf92a907e24c2c35585ac855324ec44685a9092a12d42e5816f045247fc15485ab8e0227dc34845a9896a16ac095853b0a6e16a45e3863d0cb61e9c3b687a10f0624ec2e5879b138a093449687168f372f1c31e865b0f4215b417184b50b5604ac29b879b0a76172c378893b02de16a47d9843510a625ac5c38b23170925ae31e8bc702ea196a429cba516462e8a2d5c5a902de12d42e58bc70c7a196c7d987a10e7a223446f816f1276))) (q (q (ReplayFast.packedGroup 6 0x218e82d93410675015602a856290a718bc29f82d78cae329416b8034908b172c10b83b7249120f669a8ced1a9a1e04657481b8b96150410a8562900b087c86447e59ab236f23b5c4e91ba637422ffc5ff0ed64ba2174c65705d1115e328854f08ad002629e80088fa332943e847e189d24392142ce99050907de0fb92448faf15742af80530e251ef627488ee80ab015469c4457876e115c1da8e468f3726941a488fe8ec7139c245474d800a2f141368c588e7b11bc78142e985d235a238ac13317710db6172871506d91c862a4895c8e334d44592471585ca0dbc7c846f1913e127454346e981c6030421182d88d9b1c845f346bd80ea01c414346ab86b646c232dc0df133118961b09273244a39748ac42e785ce2f3a30ecf55026e0bb419e460586c2114a2f9c32d037117a648d834d1216246a2d4c32d0b5116b60ec895e8b5700c40b245a9a0d206e461685d103c2025a07fc34901fd16065fd80b48a8f150c69e4283850627d2186c031061908262a382088adb02943a64561834e22822a9c0d51b3114d62ed8c9086370b3c18d44d5815e2f821e2c64f0789130670a921e804b0a7c01244639d020c8a229c25b27424952227c83d104a0d8412a8f952596176c420443d8cb20d5e3278ca0860f096c4318aef162e006c00f8c93153a18c49268fae85cf096c091833f081e355a141c34b069a243a06bc32d070d008e06b812502220d5c29d812b1f0e0a0c01191f7076a329429d90a48047044429d83570256172c9d980d70caa3e1c0928bc705ca3fe479e8933009a0a8c144828b055e008c173836f05ca3fe42be88e685cf10cc32a82e51e7a0c1c02683ab087a397c8e08f67029e0b9a21ec6610f421d2c3664357824a2afa088c0d70222049432c832f86620d5a16bc133045504462278125065e04445688125022227b4092865902220cbc013844f17b2172c9248659022204941978027089e2f6421e862905ad10f632c8111024a2f1c33087a70d261e843a580d705ca0cbc0138bd91002172c1d58f3d01120a2c15785ff120e0ae61a28b108223044406b845308c610f2088c0d7065e0ae40928e2520f220141da81110fae1352235c0cb0fc10ae615c85cb1f660cba15cc12501ae0b942318453178e0ae450b86610f3e35e43d08783126a1de450742b994ea30745a982b925d5118e851832e88a72474197444f865e19640138bbc887b1944172836d86de28449c943578ca20dbc5ed929a865f04943ae42a989fa497a10dc21b10f10a1631788812735049606b8659024a12540ab836505520cbc43d8bfd09c60a12197ce3f21460db2154c0d702ae3ae409282a90cb20cbc1ab887b087a1a1429d844f059a04ac7bc846a889f3ae42318684887b196406b812502ae0d94197887b092a36842e5828b0c4a0e2a1abc32f01ae19646d08f870aa62092197c0d7044e055e09284950cb2055c197802706da0d5c3c9887a86af049424a8157065e1964013835706db1a442298700865f055c092849501ae19646d085cb059e0b349248f79051201d4197887b08d60afa197cda10b963f8c09281571b420b3c1578bc7060f30749548b52857f10e41da8e9f04670edc1da84d482af055c11984e3024a125406b911b17fa0a1679c8fb5076e0ed408884d48467055c15480d70cb236842e58285065e444c03a853b087a27220abc125178e19641198157024a035c32c887b0b960a2c1ad838712320e2a0abc125178e19640ab823390f6125471f870106a2139c8918b5282af223c092c0d704660afc0928659060e0b3475c8651243e055c6988636860f035c1548125057e089c1f742bf824a0afc3c98125060e0d5e15483ee860f049415f84e31fa604941198659004e1f9415f84e303be14d215fc659024a009c06b82a904660afc2e592490dea0eac1578bc705ca487c9ed814f0bda3fe421982e78cc21e843a5875b089e0b9c1c1919885cf2e6c5c08d83171d0afe09282a907de08cc32c8125004e1f9406b82bf0caa14ec0ef84e105ca0b9c31a42bf8cb2049401382a90466035c82e85a5057e28347f641258466035c092853b060e172c166812b1ef20a2403a846b06ae427c1b68d5088d7172c14480750a7604ac21ed1f708790d5e18385cb024a14ec09582330756035c32a8f87178e36ec172863508660d5c2c0867486af0abc1ab83850cc21e843a5844f169e23e41a692b311090c1e092853b05520c1c06b445381c627da092c23301ae196422981250b960b3c16692490b4a3de41db93b3051218a403a824b1a710496154845301ae0494172835b1fb618a485241258552114c09280d688a708cc15480d70cb2114c16782c70b4a4ecc314835b2725114e11982a901ae19647f68a0d260e15042b0423381ae08cc29d846b08a6172c145812b01121e4c26044538552114c235c0d7046614ec23585cb050a0a2c095906f009a130421ec3b504b210f229ac4a50a69130626083b888d7035c154823308c714ec18342e78a6211ac29a420985ce0822183c2e51d7a2f92119c233060e1e4c154830708a7035c88d83ee860f08cc15480d70cb20c1c2e5828505160cbc1b2909f1d720e2c15381b510810cbe2e58fe30b960a2c197862902564c5c7bc430781ae12d406b82a90466049632b82e506b63c4c7f6921f13d6386c0b184db05ca443432b81251a72) (ReplayFast.packedGroup 6 0x1744755933a862f00146428c81190e31ec6b7881108d20fa486585cd062d041e5ef852d09c2041c27093df09c233ba082c105020f24540838a82820b33bc4a0810511811d363a685330a5a19cc270875d0b46186c1c286708e9b14b427088128d93006401487ef10aa20a442c811d021624e21f2c39307d60f94836807e8d5723a43a68964898700749c0425f87de060e0c185cf05ca4f4490f835b029a14f4013825f047e183c1c581af1d7a266c0b2425f83063f2490f84c527a223f47f6825f06b62f4c26145479bf621d2261c2e51aee3fe443189a28307060c7cc44b78cae1aaa0c1d3d103064f6c260921f098a058c261867306b60b9429e8ff90d9217d49648a6483070d6c90f93d10ce6053425b8fb31e82060c0bf838b055e4b248248547006621ec33090270249151e489887b095632049868b50896f487c9e8835b096e059400d82e519fa35dc01885471ef605345de44b79212480a223c4691afd0ae60168807133d049609282b916ee11a46fa894b11962a32092c8a7088e2de415c8a8d1bea252c5bb8b41024a212c570863d06c219743d0834b0eb6289425c880101ae2dc44438b5b17920cfc1e784b69097111c5bc82b916ee37d44a5812510961f8e328929d25360b94912815b03f2356c3128f8f166a2032223ca8d1bea252c22389db1f65111e5468df51296232c5b28b410fc62c4415c8b771c821e8438288811bea252c5b883ef042a085c4938b5b09ba111a493ce410f421e0c3ad84e9079e448c84a8fa906a218840a7902d067d111e546820b1bea252c425815f088e4f6c7d292db146a2b84206924306be040c19f8e550329232e25c8dce91030ae40118b768d6f0d7c0af8a3480b712a402d42b98572232a1c4c4b915850ae65468389029a0ae21c4c9cf07120d344a589c71e810e2657082e3138a2de44e78b65124e2d3c0848649068a2c4482f888116d626d4110838906a208ec4f38c4709ce13a408c8fa316b50e261c38389235a311c71e81190cea3f4c35b49e78c820bdc5db8dd4939f420c493c927064a229a493c92716d62b844659301144a172c54689cf16e214e41a6894b076a43745a78b5b086a476437a874926062d924e7c34d0972252a1dac439094e19249729223076a282c30a4927951a14ec4e789271b9d273e54689cf13b7172c6e749cf8c8e167c29d91330556014c1cb866b109611b46c749c5951a27141a28b11139e447c6e789d78c8a094c8ac85cb0d0a274623882aa8d0b0d844dd85cb22b2272c34280ab054e0e2c1438e7f1b21273e322834516220d84129859f069628942e589bb13961a14153834d07160a1c73f894a939726ec9c949c78f261ada4e2c2b90c8a0c9431b45e389c2178a1aac32506a926ee25c8452931b26042d1898d0046272c547498d92d626042d180270b3a164c03b855b13762a3c5488987151239043d3876d1b42085c10a898d10f2271c1728c45138a29841ed8e69151526ee4c085a31376272e4b5802713930d344a649bb930225ac2d18027137636844c6c9810ab625ac2d180270b3a171c10a88791f62263485d8990937725ac4c085930b3a26ec3d3876d0ab6168c0138077069a251c47b8da1042e08544e3887905ca31144e2892b07b639a44a449c7867a3e448b69274938b26444c0896b0b46009c4c690ba9377197472089ba9383364c96849bb8c762dba4d1c99111fa3a941ee80bd12d626042d180270b3a3f5485d92271aee3ef24c8c96b1302168c0138da11302168c19689a3130226444b585a3004e06e411489bb0ede26524ddc9a3037208a44c085a312d6009c05580a9015a0f7401889b384b6495a4d1c98112d6168c4d180ad07ba23f419685a30372009c91049a3930225ac2d180271b6226044b5859d0b46268c1948ae316f626dc5898be316d9268e4b589810b46009c93385bb063526462e3934f0c4e25ac4c090bd017a0e649bc89910b3a3f5461d801b067a18cc31692609323168c013859d1faa171c913898d269e189c85e9379017a05946dd90f3091526362a8898d132200c40b280a90ede26548e79274932b171c12d860f050d264654e83e2931b37ac7bd928d07b9260603b85c7246a26041f183dd015a02f41174989842e085401a4983902201824c0c981098a3f22231c6290c62118c4e749818b8e260c2af89811307171c91a862f0a7a4c4453849818b8e48d47078053187525f666481368cb71364265865b0a6125ee2e39081081e383c7d890bc92f318d46d280fd14d525be93292c52531019e066806692d7173c93a8a45097a3f224afc0d90edd12ee2e385a3097525562a88634927703bc1ce87ba926b3d540c7492d9d9217da493c59f27650b9e1b082e708a5247e7d786310169246e21c83b5076e363a02dc4f300b5246623f84871b49245e485928f22e50a069d482811b2503260648bbe921f2ecc808490b87ee0f9c3d549078d821ca42008b8b229d23ee01f80612792033466743d39dc60f4a47cc14921f6050c60648f397ba306a473cab719d121f663388ae90e721f443948df9fe205244f348a18cc602ec45048b3a16a0f72450c0df05b9225e0558f168cdf192c3374587962625344668587151d0c7e10f8115194a0c7a448cd21080234a2446c0331afd221629181e49103167c336420984b2082243cc5cb20b608dc8ef80ab1b79)) (q (ReplayFast.packedGroup 6 0x1a2c0a28d27188e03bc40c800d9816347a005c1311a4234a40058d23072a003c6928d290ad6003468f456b807e242c1f3856b0e850036691806f01b2332c0d080db1a2e003c69280ad0156003468a828f0f5e154c2b385f91e0217c2006cd2301b6003c69280ab001a081c13b8f8f0ab608fa103ccff27fe33ca006c395001e34941fd8f768017036466581a101b6345c0078d2507f6030c0058421250617e469582071a2a0a3c5df800d1c5e19fa103d16f231615e485a400d81b6345c06180ad001a0e443588d1f1c3a081a33fc00f1a4a0fec1de400b81b2332c0078d2507f61d0c39f8e2f0cfe468c005467f81b6345c0078d25015a0a4c1478d1d1a2a16ec1ef838f216a1dfc33f856706b104c6694873d0262348c1cf868d17ea036c39b468d9a521a3439e47378e6e345a346c1311a461e7468b80df0d191e761cf8737851e45bc68a468d8262348c04e800f1a4a0fec346869703da1e72098c00f1a4a0fec48c87430e821a6c39287370262345c06d80df17ea1a36665803910860efc4934131801e3494149828f1a3a34540988bf50d1a347c2c487988d1b45cc258868c8f33217441541319a2a0abc0078d2501b2332c4a08d2b103e21943cc8bc10d1633cc6238277026125060078d250b12347c01f83e707260eba48cc00f1a4a030c20e83e907ce2fd468f80db1232345a39ec00f1a4a34a41fd806317ea036c06c8d170e7a4a0c35c8d2b1a4616244858d1e8e7b332c0078d2501861cf40a589278d1623a623c8d268e7b1d0c39f869b0016000403046b98922003c69280c308424a0c2fc8d2b0af6420458e85f480c7003c6928d2907f6030c0348063193206ac35c406380d2003c6928d2907f6030c05680ab014a1cf466594291a2e00e44658d23073e249c5e5809b196e3474474806321961a841f687471a3e246694185891a5523a601c8d17001e349406180a510ba33fc4a088430d321a9448c88e8928303dc7aa865708f2120469387bb1273052462349278072003c69280c30d2e1cfc031841d10ba24661f685891a3d232e01c8d1700d2003c69283fb01860fa4235841d04ce1cfc68a8bcb013632dc19b8d1c8e7b34a40d08069001e34941fd80c30d731cd435c873f095a10741f4873c914f311c237c46f1a451cf62488d228de705cc7069152840f0e648b783df1a2a169c2ad8ff519e5064e2ad8cf2801f030c06e8bf50072081c03086990d4a1a5c37980dd17ea00e40708ccb01c6345c061800f013a06840cf819b033a34a468e8cb71932064c19b87db1a2a23a46918ffd07d633cc4658d1e8d131214690446f82ce05ac65b80f122b5003e07180dd17ea003c693869d0dc203846658689103e11ba344c60d084e141c0bb8ed088df081c444437d99f644d413182b384ce33cc108c62b1a29003e0708ccb114e0acc0078d2306fa2402007c0e31a2e03745fa80e11996081c453846f188e0acc23c8c990d321a2435286970d8200e405680a5073e3f548b88dab08da3d2c40f812901e6003c3dd8cf31d6a09b4108437d81c2332c45380c301c6345c06e8bf5040e1a743708697062a0a4c1478d1d1a2a0df40e6816b0d1b0cdc65b437d81c6345c070837d199511be34c86a504de3dba159cd210d3a1b8434b86c1040e038466580dd17ea038c68b80c305660ff44488d230a3e11d464c87ad025232dc073916d239e1a040b38ea31a390ace34b87290d36032468a83bd0fda0e3c8b78d22840f03745fa803900d2038466580e31a2e02a4052814b0d16051442c8d27188e03bc23c847508de11ec69088911a52068415986970d361ca46eb80c91e1a0ef468e8d151a3e0e3c39e820700a200d2159c0e301860294031885d19fe18343dd8125071e0acc346490388ea1a2a480c4711a5123a60408267066e3452465c0f7014a3c8432b830f1232356a453c1a1033a34a423a8c98910321742ad8cfe90b3332c34581451c0e311a425c73f0db6033c28781d30576474a408d3071035201e044828a8e9b25dc24947159886090462b46bd994a0c822d6c5a3004d15f61508dbc8a5b0934481441386c20b3c11e840906be4cfc06e8bce87a3095414341238b8a096c09193a123d6103c2fa8d971b790c5e1f78f9502fe448217ac4390e2a2402127c34d128507f6244848b088a3b120fbc57d03ed041e29684e10a661d34011895f020e0bd41e8800503fa31b464083ed062d07f6127860f0a5a13843a680230a66104c0fe85ad0eb907f63398075003201dc35e81fc88270f4417a81070a6614b4270874d0046257c26c8bdf24ce24e459b849b117d0f4629684e117be046218bcda71501093e17a81070a6614b4270874d0046257c3398bdf0a0e471c12783d1100e204442580c10826046418b484b805200848c28c869023196429684e117be14cc0ec81190662317a403d0811c1d0f46127852d0ce6471c26c853307a201dc248840f100e0f821e8c24f0a5a19cc8e3874d0a6620441e88021100e11a2408c52d0ce60bd494389d90ab90f4617a880d0a662f7c29684e109b21d34011895f020e0bd42fc850702320014637893918fe320c01c8c7716722cfc1e8915f18450bd608385330a5a13843a6802312be19cc26c8bdf0bf2141c9a2805305ea0ee4002855b005a0e5c8e3824f062e201c2348c7718fe320c01c83f907d2308c24d8b36900f) (q (ReplayFast.packedGroup 6 0x3264345861f0dbe1b6c34d890711f600f46908d1f0af6362a050c58b196d002e00186310c5a18cc13381308003000c0078d250016347c00093c90d2e1a7435087290d821c7c37087471032348423884851a4e32640b887ad1a3a32dc9e581a901fa311c0508ccb061612b426591731a4502862878ed11216059c8e78d228003002c68f8003001e34940508d2107f2029c07c84751e42349c187915f1a3a00045fa40a78016347c0078d250142348440c872b0d4a00fc1c883d7015a02a4055868b10822fd41f68264814311c424288b88017003c692800b0142027c1fc83f71a42348c2c48471090a349c64c88b91a56000c318862d0c66003c69280c3015a02a405580a5014e332c420895917ea345c40f80390bf60e9487e80ed04ce32dc098d3e51a29029e0078d250a1e00f434b869d0d821b843c387ad1da2039c33d8cb6807b210c0338bf501b6207a005c003001e3494005803d1a4e11c423a8d211932029c746857f0261029e001813b188e03cc605403d8016000c24a803d029622e40a48ccb061e3b3c623403d8016000c053803d1931029e0078d25014e332c28780c3033a4d5c0b8c1310005029e00180ad015202ac4208bf510861a5c36080a7193204c63d68335196d029e001803d861e03e4790400b800602b405580a51a3a00045fa800b1996256468b8293007a06940d48cb719320b947aa403d8072345c03480c3110239e2005cd1d033e00045fa80690006003c69280c3007200f4693850f02960efc34b869d0e6a1b8414c86ef067232da000c00f1a4a030c06d80d91a2e332c1bd819f007a349c3f9800b000209ba01ec47108d63482005c50f02963a0c1df4003801e3494061800b0262349c0538bf501b6036468b8ccb0a1e052c0b88003007a0efc68e869d06f6067c9b8417187f20fdc6908d2308fa120c857403d814e2fd40b88d1f009a04c469380d91996052c0078d250a1e036c68b800b0006308c2fc85fb1a563bf48258572800705c468f80a717ea0364665800b001e34940528003007600f46238cf3056634849af8c99090e11fc49d42b382e2347c0538bf501b2332c06d81311a4e002c06184850b12326440f819d074909be0a5819f1bae212a0b8c1311a4e029c5fa80d91996052c0078d250a1e036c68b800b07aa23ec34e86a10dc21d1c4858d230d72027c3fa837906f63474340917d2581029e0988d270016003c69281711a3e029c45c915f0d11029e0b88d1f014e0294056800b01560c4c66589591a2e003c692884319f61a5c131826d04ce1c7c6798d151f1e169c2dd884d1a4505c605380a5015a002c05583131996256468b800f1a4a05c467d826304da099c6798d151f1e156c2dd82b307ee348a0b8c0a7014a02b400580ab0626332c4ac81311a4e003c69288b90292311c077848708fe0e743dd85b6814f0294056800b01560c4c66589591a2e003c69283e907da348c68f8399259a4de43968cb7014e09bc0b88794814f04c469380a511720524623805108de03bc053446f8152029402880ef12f90c4e01c81311a4e002c0078d250a1e0efc0a586990d3a1a8435286e10e8e1bbc65b83131a3e11bc1f4857888df003c69280c30152450c03f841d188e0fdc23743138262349c01c83bf0d421d1c34c86a5001e3494287800b01520fb46dc890b2286229a108c313196d04c62ba8bf5001e34940988d2107f2002c05680ab014a19fc66589591a2e11cc15985b70422029405680ab1996256468b800f1a4a1a3441582650df21a9a132c0a5015a02ac4ac8d17001e3494061877d056e09943a186f99c5e2062346c6990d4a09bc3be45b79a2e33cc1038e49226911ce005857517ea003c69283e91a460fb468f92cd098e11cc2db86348cff003c2358d248be332dc2bcd1171a4515d60078d25001604c469080d9199611ae23a935f19310f5669080c3007e018434b800f1a4a1ca440c413188e2002e0078d25015a02a40558d2907f6002c28685091996349c42080df17ea345c0648d2102620acc23b846d0ae90ace0078d25018634ac3cc85fb201504c600580c91a4202a405580ad001e3494694850d199621045fa85091a4e0fa4691925917863f52064c0a9015602b40078d251a521434665884117ea04c469180c90262348c05480ab015a003c692850d199621045fa80df1a2e0f54131826d05650f5605480ab015a003c692850d199621045fa80df1a2e1df43538e2f0d361e6410388190423156c68f4131801e34942868ccb01be345c05480ab015a21045fa83fb072a04c458c94050d4d04c60078d2507d2030c055826304da099c6798d151f1e169c1ea87390e3e1a6c39f882b056e107a005c00f1a4a34a41fd81311a42002c5fa81771996037c68b803903de348c1f488cb08d60ac486541ef8072037c68b800f1a4a0fec06180c9083a432c3a08cff0d4a1df413182670421032606f8d1700d2003c69283fb018602b405480a507da09ac8408d1f1a2a0e6485e828f07be169c06486f71c3a1be434d86b1216e081c0d38c9900a632dc07b897c8193099c14782511fea07bc6798a6b0af203240d381ab196e03dc64c45798d36156c3cc426b87da45bc1cc8d1e82ef003c69283fb018600e42b586a70e8610741f483ed1a46347c1cc916f1a2a09ac0bb807c8ad700e40e1800f1a4a38bc34d8843077e) (ReplayFast.packedGroup 6 0x348c75b8cb680c7347406580690e6a06a40d28c99196e03dc7aa82e50d9500f60018ccb004a347400683ed019601a4000803d02ce36e435186ad0e8e107c2fc82d9051a0a6c39a81a9034a326465b8feb1ea900f60018ccb001a0fb40658001007a1d043528db900c6019c036c2a105b1019e20b8cf50b7a149c08340638006332c71093c30362242465b88b902da311c71e85bc807b1eac20f85070bf220d2007cbf51a2e00f43928d1717ea003c01ec3ed0d4e1ce43be913504c6099c6798d1503f218ac15382611a46169ca13400f9a2e0fb40228e2f0d361e6440c8d2122e20e3c1d7400d87f633d4694400b87da065a001c1c302961a2c69384790006070c345800d159200340e1814b1a4e240c0018145188e1a2c0778d5300162fd403880491a71002e65b88911a4234a40d080cd02d600e4077806b0002302c68f8f0d07ca1cac717800b1a4500360e1814b1a4e240c44880031a5206840a28c470d1603bc066800100e606dc7aa86cb001e2fd40068167038e489c256836b09da1d5c3a28ed3081e349469183e90839003e0c08f44801b34840778039001a348c6058d1f0fda0fac66c400d80d206dc07780011816347c786872b1c5e002e3528e311b720a346b88d2480070b940018bf50386052c69389031a5206840a28c470d1603bc06688591c9a3d5423c80bb196e3484448816b001a32dc68e803900d234a400083e51e1a348c3958e2f0d4a5034718807d1a2a0a4c1318d1710660b62001c1c30296349c4818d2903420514623868b01de03340248081037a06dc65b84791b662244690806b1a3a012403881670006081401a838f077a38bc71882932076345a001cd211a2a3844a0680111c5e0ef2000c0a50152000c316800b1996018c5fa803d02ce00040a28859188e012418f400180c62fd406d8d17000234a40058ccb001e3494061806701463452033c1a10a1a0fec036828f114a2efc2a986e10d36074c15d80668147018c5fa80db1a2e0004694800b199606840078d250a1a0fec00186310c5a18cc06193e5066632dc68e806b06f6382a01ec06317ea036c68b80011a52002c665800f1a4a14341fd80c3007a1b7c371869b0e8e4a0c69580a311f64e2c0c98d1e8147000c00580a901030b9442c403d80c62fd401e80db1a2e0004694800b199606840078d250a1a000c06180a903a2073c1bd8d1d061e2162031c0011a52002c665800f1a4a14341fd80c3010210743a086a500c600e403f40638146311c0058ccb00c602a40b3816b042102060078d2507da020468f40a3801e34940008d290016332c28683fb018601040b981711a3e020483a807e8103018c0078d25015a0fa4053400b800234a405680a90156210406f8bf51a2e020462380a30da603240058cb7034e05b407581508193028c35380a9015602b44208bf500c6003c6928f4f1632347c053d0bd1a45028e0408c47015202ac056884117ea00046948e2f0d36210c09d81491932349c23c8d2101921fb40bb4081815202ac056884117ea00e406f8063000234a4001862d0c66003c69280a501e60c2c65b81a7014602040fd87bb071e029c40f82190ab6098c68f83ed1e9e1c9c1d740a7800602a405580ad10822fd4034803901be345c0078d25000234a41fd88b705260a3c68e83331a29020605480ab015a21045fa80690072037c68b800f1a4a000469483fb018633fc679882b116e09b434c828f0d4a345458c808104d6348a051c0df1a2e02a405580ad10822fd40078d25009e014467f8cf31a3e20ac1368e491e9d018e00080030c66003c69284ad0146018c65b84d10ce6029c5fa816b02da332c62380df1a2e03f4027805119fe33cc1458d1f04da0fb44ba40fd800612b40518063196e029c5fa816d188e03cc00087bf1dd1029e0008003095a018c3df8cb70146059c06c8ccb02d2311c0798cf080c7003c69280011a520fec00180a9066a347419c82e5035a34540318bf501b6036468b8ccb114a14341bd86e110b21fd2031c003066a347419c82991a2a000469481ad001e34941fd80c3014e345c06f8ccb0a1a018ca06856b1a41029e00183391a2a01b419a8d1d0532000469481ad055e099c0078d25000234a41fd80030c6218b431980c300724064492868f19fe348c1f689791a3d028e0078d25000234a41fd80c301fa2fd403480a71996037c68b8039026214240648d271a4207b423c8c9901464dec65b800b03de01f468e8e4b0d45028e01c80690da61b5434d86a9014620ac158807c83df0cd400141ed800203246908d29001e34942848d27035611e464c4131814e332c06f80fd17ea00046948131013a232c0bbc1ef1a4504c6061800f1a4a000469483fb01fa2fd40538ccb01be345c27680390ece1d943ab869b0d4a1d14415807d056e1082053c00f1a4a000469483fb0006030c05481c30a1a06840988d1d014e13b438e86e30d16073a0b8c3ed20ea36e2098c0011a5206840078d250a1a070c07e8bf5018604c40e7868b0fbe349c23c81771a4104c60008d290342003c692850d00d20fec06186db0dc607b43a384f10f4a107433b85f907d246d469185bb05321cd207ec00f1a4a000469483fb000602a406d80d91a2e332c28681a1007a029c68e837b03a21b6c0f684ec814f03e49dc403d801e34940008d2901b2332c28680c3015a))))) (q (q (q (ReplayFast.packedGroup 6 0xa600188c50052348405f839708b2015c69280631a4e020464c80030002143c2848ccb1a5210440da933d1b56037c65b87ad0afe1a744218bf5030e079206fc05100e603c460840bf80ae34940318d270102326422580031a3e3f649e486970d82028c28780ec8147000c9e4809d8d3a1c8c24f408180c6349c02b8d25005234842428d290a1202fa014c0631a4e015c692844b000600041dd843901be03bc05f850f0a12332c69481b500523b3c2438bf50f9e079404e8039001e059c0898d1f0146348c652808081bf037c02b8d251932000c746935f0afe03b666587ad061632da06fc0631a4e015c69283f90776000c00087d301be326424584ff09f603041468155199603443599045035232dc68e817b06ba478206fc0631fb201443e98d2700ae349400080bf0a1e14246658d29036a00a476784fb17ea07ac06180c106c61af205fc0031189027640c804507da1b32031c0571a4a000c04e806311b1027602b8d2508be347c2258003007e4f2434c86e50765018e22f8d1f000600041f68bf50f6601240478c2d2691015e001800100ae109c21492791a52208c2ed8a0880af00042eb4025a7ba1282007d3d91085001e421806117ea033c7a38d16800700040018ccb000e34940128d27117205240d88c471d9e195c00781eb1bba21ec21c80bf1c55003e0018ccb000e349401288b91a4e05246238ecf0cae000407789bf00c6059c02b90e10a4634a465b800f17ea00e4062923b1b7e347c1f284bf1a45018e2948523087202fc7e486d680af12dc02b40258006332c0038d250a560092007c00f004b001c692800113b9003e0018ccb001e061c62380071a4a14ac06f400f800e34940018ccb0002003c0f2852b1a4e22e40a48029188d003e0018ccb0362018c64c4007801e009400380031996000404e81e50a4e349c7a28938813b00940038003199606cc0d880fd1932079c09d83871e8e311a007c025000e000c665850b000200940018ccb01da03f40f1800f012a02741bc800704c619d4771827f1a2e33fc37f820681fb000c66581b11932009445c813b188e03ce2528118801f009400380031996142c00380d106f2003c69083f91dc619d4679827904fe03ca076c0031996000401281e50362326400380638276018a012c00f1a420fe40038003199600040b3818702fa062c6238cb701d6034409d81491932349c0d8802503d6047c07e8d1f072211d469483bd00d61cac71786d11c62054c14684b101d9047e0d384751a5103f61bc80d10cea01340008e7d19e6414c16f827901e7345c67f86fb1a29009600380031996061c62381491a4e03440be8cb70316003c69083f9000214846948675034e009468f804d1cfa0b7c04782071a2e09e434d8bbf1a2900960038003199605f465b8187188e052469385211a52069c283813b193206c401d800f00d6348407980251a4612c448b40258006332c003818b0cea03440c38c4702fa32dc0758167001e34841fc91cd07a6345467f8e11004a3472079c0d107f239e4865828d07ce03b64208067881e348a007c0070006332c00780638f66311a014c0491cad003e09d814911d23262003c00f1a3e00a464c8007017a22e409d8c4700c60e5c6d583cb0a762ecc6054063801e347c01488b9193204ec623845f0006332c00381af196e06d46948bf51a42018c6918399264d018e1f4884e800f00a445c800f1a3e018c0148c9917ea000c66580010276311c028802500ce078c331805702ce148465b8d2901da001c69183991875019e0018ccb001e347c0318029193204ec623802508be01440338fad023d019e0318003199600a464c80010276311c0128d1d17ea032c0f2816702f63fbc65b80ed00ce34a41fd80071c22348c68a85b504ea0fba033c0cb000211c469083f91c222f3468a40298006332c0d880671c0e311c014847901bf0524693402997ea000c66581b100ce381c62380411eaa32dc0b680631a4200a49e68d228053000c66581b11eaa04dc018801b187606c409b8029081e21aa053c2a1081e3aaa033cbf5001e347c0318067014e059c6238041019601a40018ccb0292349c23c84751a4234a444893cd1a4601dc1cc80df004a347435e81ad0532014c39a8269201d037e32b80df066e46c206fc003199606542708ecb2361029e0018ccb0362000425b81e280cf0ba40018ccb00c6003c68f8bf500a2019c06180a700ee348c77380cb202a1a9c717858901931fb469040c3807201441cc83971a4634849f18dae80cf003c68f806317ea000c6658d2b004200cc05383991a46019c1f486711685029e02880250d79028e6f183971a464f34690408180ee014424480b72599018e031816717ea00e468b808119e633fc75a8e4927c10206031816717ea003c68f80391a2e032c029855b0f321a6435282a500fa34541318e5280c7003c68f80630102326409d8bd1188d02060018ccb000206c40f28067188e1294082406781de302a031cd27117205249d38c46807b032c5f5807e801f2fd40018ccb001e00f401292d2807b000c665800d07da032c03480251a3a00f41318f4f0d5a1a943a387ab083e141c2fc88a100c638840cc81b10d62326445c8299027609d46238e3d0ce9018e0018ccb04c63d3c3518d1d001a07546878063053209d433a8fef19ea103c0bf8c471a52) (ReplayFast.packedGroup 6 0x311c020800302e2349c0148d1f089a36e400586a70022049a014c5f91a4a001c62380410052348c1f483f7007900a60b88d270bf234940038c470082000c0148d290a120fec611402982e2349c69281771996143c014417782ee0e5c0c9c0770006210c248872d095a03b465b417782e2349c2fc8d250196001c623804100f2000c69083f9007a0fa46918077073205dc66581930e5a4de465b84ad01da260a0c9cd251a420fe469385f9000634a42848c2282ef0fe40038c47008200f41f48d230196000c28788d50e8a1b840e786ef034205da0b8cd25000e311c02080031e5a347c02b83e900d2348a0a8c007188e000c23c88211931044e67980031a2e33fc961406380c60004003817080c701341cc80031d123f3422d8fc927ae018a034c007188e000c034847108f234a464c81ab02264542034c0691a4a100c09886c3199501a60658d2107f2001c62380410732000c74680610daa1a5c39483bd0022064c64c84751a52026c6658069196e069c0b681508137001c62381730a1a00a2034c3991a42032c0018007188e010403083f90d2e1ca41de8011032632640db84751a5201a403b8001081e030404b828d013634720c9c0031d1a15fc3d6914f02ef32dc3968d2882e33de489f8fcc81db001c623816d01d61a5c34c86cf0d4a03b40a9416b88061b0a076c007188e05b400081a7034a34a468e840d175621ac0764131826234840038c47019a055434b869d0e521b840b5816702e62fd43e488030996347c4488f0c82d7100c00084290006141c28f81cf034234a20aac0cd0277001c623803b00060182098c007188e000c01d80cd086203340038c47196e066c0b48403000600040e7812f8a0e10a208ec007188e05a408e8d26823f001c62386d31d9904760038c47033616e469280cd085a347c6c384ad0b1503f62568d8681a7034c75140f3800e311c075840100061e142568d871a3e20744fd8eec81cf00840009283025e345a05fc007188e000c0df81b5037632646658cb702d2187a022d3c91ce6242a003c0bf008a001c7128118807f00fc1df40bf817e118407e40bf817e3494022880317ea014400188430d2e1a74360872301ce112c08e80ef01e232643d68cb681cf03cc69380070a0e000c24f40bf817e039c07ed327008a263a073cd2107f2011400385070002039c1cc8d231ef22fd406583e9083a50143a140e788b2112c69080f31a4e105c00385070006127c3aa87290fda348c07384f31d49039e8d78532817f039c6928405000202fa073c0fd17ea039c0228007023e0fa469180770816362c4ad8cb4823f000c42186a10e8e1a7437086990d4a031402280070a0e10741fd83f71a52348c8e7807706fa32dc68b86ef001a332a073c0e701fa2fd2073c0ef193203c465b81a301ce000c09481138afe1a7442140f3800e011407940fd800201147a2407f8dbe1a6c9e4404580fe347c0228bf5030e332c0c08cb70336001c0b38507000600fc0668431039d01fe0228bf5030e332c0c08cb70336059c003800100fe030c2838003019a073c36f86e10d3603f49c58cf281fb4c8453982770502345c68a8891114901fe0228bf5030e332c0c08cb70336001c283800302ce349406a81cf0dbe1a6c000938b19e639f47d94045800e059c28380451a3e01fc66580fd1a4a00a60628003108600a434e8d290dc2304a07ec00709c200047e48409085503b668a82a51a2d030e2708405017f3f24215407f8072011468f805102ce001c001817b196e01fc64c80ef1d9e438405f8d250186015c1f48e891a4601dc1f1937905ea046a05fc0c50a0e000c2918d871a52348c00785610962348414687d5080a075a03fc08100061a5c4214045818a001c0228d27017e32640b3850700063cb4692852b199601fc30f40bf808a349c00381670a0e000c23a8d291e5a34942958ccb0342073c03fc0ed0dbd01160b3807f1932011465b8495000e141c0018f2d0fd2210c6928d230d3a100c37086ef1996148c76786571a0a438404fc491091101160b3800702f6332c02283ed07d6349469184511a52364c26585b324ed0116022800300ad0206367900c80ff001c24a8731008a059c04f872f0d5202046dc807f1a4234941f58d2324b21244202800700023254215409f82ce001c28380030afe1b843d6861f196e05ec6654081872201142838003103220741e083bd0fda34946948567013e348c2918ccb0c3e3c1436f82630d8a004c3d68d17196e099c9358d1480af210c0628f288053035400188430d321a7435286e1202a1bbc2f840078006000402b8d1f010200a466580071a4a4f2434b87290d822064690847919321eb465b817b23a9001e0148ccb00ae347c000803f017e03f469080070d2e1ca478683f50851001e001800681fb101421780df8b4643a2014c0df0052046206fc0571a3e000c0b380df1a4a03f47968bf481fb059c0e180010302063465b811300d6066c09280d50006000401f93c9086e1a5c34e83790dc2073c20c8735051a0ad416e8d1681bf070c00080cd01fa037c0c6842702270b0433a40df80ae347c01f81670006037a07ec0571a3e00fc0b380030302037e5fa80df1e5503b634d884281bf00041f58a7d112e35c469140bf810200a425540819a4e00a482f887a80c72364692405780ae00a46df40579b76)) (q (ReplayFast.packedGroup 6 0x15e0058ccb005206c400081e4808f25b40b24045882a1a0499f40299932348400a8d23000e311c001803b00521fb2020c0131a5100a639787330afe1a8460f91508027148c93c401181021a5a005c00b0d360552005c01300162fd40148d1f0022349428680d50342000c00086df039e059c7bc402980260044692850d002a348c0018044804b04b47634013802632dc0398025036e00546918011000e311c00180010076033403086970e520c5414680c1080a0322012c007188e000c64c803b019a45140304013802200546918007188e12c42c54011802a348c0038c471a520094693801107fa348401d83bf0d2e1b042429153193100460088d1d033e00946938d29002a348c0378007188e000401d80cd077e00a434c869d05260a6435286e11a2e2f3400980bf03762fd42878cb704e634940b4842d2642347a009c19f000e311c001817300163dbc06981cd04c6345c1bc8012807f200c0618ef4805337c41df4011804a349c69480151a46001c62380010022347c023844d072600fc34c86e5075a0fac0204011819a001c623803b1a5207040008057080e255c68a80251a4e0efc34c86a500522fd40b9807d054a098c1348d1700220a7c7328d2a8053000401440579a520004005804197ea00a60388838804b0094694400b800e311c0b9800a804b11c469080151a46001c62384750fda017c64c4015802a00940208900804b00945fa80291996001c6238173001604c400a40418052332c0d0802517ea001c62381730016100c06380150006000423c8c99025e1bca012c0411a4a00a466580251a3e00540038c4700ae11c423a8d2119320fe4786805f9b52454a02bc0291996010469280d5000e311c0018d29034214347588003004a01fc68f40418052332c00a8001080604c41cf849127ae017c77a4029802a05ac0148d24801b02ec69280d100020ab468e81a90082003452e940d1a2901066958d250006345c40f85fb0bb2222a014c0251a3e000c0148697279100a60128d1f002a1ca4360881900523482012c01500c601a45fa4015802a34a403b8cb700822fd469383cd0002015c04d80cf019a349468b8ccb0806019c7918d21004a059c0c580f30c2e4f3a012c007188e000c40180231a3e1134012881c802b10340038c4700ee32dc075804117ea349c001800100f2347c00a8091011e059c00f8eed085a0f7435d8095095a3bea00ac007188e01e468f8047081a01dc65b80eb00d601045fa80030002098c04e801f00960f749888cf3095a169c2c58ccb03fe0a3412b8d1503e6094437b869b002a4f241c88d2500ce348204ec0791a3e131c2068007188e01dc65b80eb00822fd46938003000202340b38eed0d761b3c04e8ccb03163f3c1f084cf20e212b40a981a3034a326468e8f031d8902760038c471a4e01dc65b80eb00063bb435f811e80f301045fa800120a61ffc7e792cc80ef01045fa8001013a34a403b81671ebe473a03bc0791a4a349c04e8d29081a132c85e8d1f000e311c0018077193203a477686bb0e5220642488d2080ef0274694840d00ee000407b8f2105ca0dac190409d80f234941e6809b81a2015a03cc09b098a00040208bf5080601e4046918d003e3f3c1ef4079800201045fa80791a520f340be8ccb019a015a04dc00100822fd403c8d290806349c0038c4700061f2485e849107ba05f468f8d21071e332c22684ee80f301dc26581bb0e5a49dc00f808f0b8a364c2f38e3a8083349c0038c47000201e4020809b1996031c0b9809d001634a420180a1196e132c0dd8d871ae2347c22680a3193204e4283916d0c9e234a051c4cb08061f6c1f08f6722da173c2a240a18136332c0038c4702e6002c69380eb0336047c35f85b1023a347c36e8d870da230ca04dcd2700ee001c6238003018a210c04d8cb702da10b4076800b01fa347a04dc0031a4e028c69088430d321b941e6809b1a52001c62384cb0142361c68f83910761028e1e6809b1a520e7c0c940a1800e311c0bc800a813b0f3404dc0c500ad019e0008491073e102c9eb842900bf322c7d840579a4e348c0038c4700ae3494284806700be347c22680a280bf349c02b8d250a120fec0018007188e00ec03086970d82209c64c869d0e4601dc00090bd095a3f0c02f80c1051a2f2c65b80f7260e29ac065405f800e311c0d881b70142332a02bc001080610a42838d27000e311c01d800300ae017c34e87230136347c226849e8137100c00383991b0e4b147e1809b0c1a322c29e8fca813700049ea40578806001c000809b1b0e3f0c02b93d48137141c6938007188e00ec0018d1f089a02740304057873218346458fcb0aaa281a01ed3d900c10046010800b0006000406288430f2a1a7413186e10022345c204858f0c220b6c824819906f207640e68cca8023098c02981268017000c008800b00a600f468b8057103e4024131812680af00442ad800a807b00440038c47007a03ac65b807301d2326469280410006000402b83e91a460e643968d290136029c665400b8016044c0018794807b00440058007188e0104001803d0732210c3ca86991bfa043c2258f070225049e1338e531a29044e13180790002044c98782688197008c251403d8006001c62380411a4a348c1f48056805311c40a88d28802334940018f2d1a3d002e69280cb000e) (q (ReplayFast.packedGroup 6 0x25340858069092a01e2034ca8f086a37443a491d90fed013e02780390b3a3f5437585a3002e01bc03585f90a0e183c3068ee100fe45c429990a108ee11e400f83a3088618d408b8081011e0e34034807d011901a6877806905ca08a2047c32d05fa396203ec0911092024c04a808f199a34b409f807c812b1f0403e8d48812732a460b8c8f028a01f2047c1ab1e92023a048cceb1a9634bc655819d1832023e12187c7225502060408cad011a0fec6758d4b1a5e35741118780811b041463e408187ee0ffc41e82231ac901fe2ce81f7101e491203ecf272791013e01c801700de013c03cc60d0a65013e01c85a300de013c03c86570c9e0cb40138cdf194604fc2a340798b8e35cc37580390b46013c00b8493225e01ac6e1806f2142046403c8023115631c46178c15027e01a203cc5a3023201e40828c5c80f311142218dc3065a0cc484f8079131239ac566404f809e1bac01c801700de18348508118809f1bac01c85a300de171c7d99227009e008c03e8311065901f64558c5c809f15446a9804f19be317465c814502d221d2027c301065900e69a1804f00de005c85080391025013e8518039009e01ac03e807f16e60f3c5a1407f869a2aca027c5c700d625bc01c801700de01fc0278119115630c203fc06b002e00e42e3896f119a01bc0a2814b009e04646b98c7a80fb25a44b083cf12a101a646888ec809f137c3764039802e01bc03585c70a0e008c234804f04c6459c9ac833119ce35b40d0806912f635546b0807d142600e46318fe3023100e6603803919ce23c40a28f0480fb35b40378ce7034201ac2e385310c36359c26f88871e46046469f8c07205e0a5c4924069809e01ac037846922ce4d641988069002e0d4403e853109be04646bf88dd18c501f6308802300d6013c8b38a13084601bc9ac822900d2085c99f92870caa171c7f1828706663cf2034c04f00d6005c037807d0eb230b2027c06b002e013c034807da4be08a2034c02300d6013c00b806924a5013e0118027009e009c035846900de01f44a986eb00fe223c42d407f8b8e3edc0139227004611ec6d2843f2386157203ec02710dd013e027938680f74d842af400396da000c000407197e609045fb402185ca1c6a00bc02100e2005c03d89cd00de01ac022838a80f713dc01080710dce26c200bc653250e14ec7c3859d0b8e280483c8d07002d01c627b84f509f201ac2e3884700e2109498b859d0c3501c627a84f9108e428c2e380c1054e36f2010c06b148a139c2e38019005a01c401086e709ee009c7f18d9307721b247c0885080f3009c0528075063601c400c802b0432055c42f885510ce1ff441487ef00f6202a037c07900de3f2203cc5c71b2901de181894e80e737ac72991a080d714f40358073016a183c11f407380d60a849f5807309b243840b083d922421ba432d407380d617442e383dd0c1e48d2035c5c71f6617440358073192a0f7400f88fd246a02344ca407380e6173403585d100ee1b9c2e780ab084a24b42c1807913220f7496085a911f901e626c84f30a6101ce03585d11a0a01dc2e7807303c24b044c640738b9a3f542e893eb0ba616ec04b899903fe3aac896834280d714f405a806b0c1a08fa035d3eb00e608bc27c85c71f6614f405a80930b9a01dc2df8d7504ba174437385cf125a041c196807d0a6201e41c68d7500d501f60ec890480f3008c9194073884a171c7d9853d016a024c03940778b8e3ecc373853d27d6060c17286570c6a28bc75e8a9d0b9a024c2e88d050b7e08fc82d860d0c1e2cbc1b580739fae0394037c5270a3a041a035c55b0a4a39bc315800117fe385a034c1f9054e0982033c229244101961f7816f1f31009606e802480c713f48f3406186c226ea02fc53d016a085410b93ed07b600d202bc25506ba0cfa020c04901e2060408a403f8442000201ed197103d00ee620824118a900a6682809e802b44cc90082ab00a63bca007c3570451003615d88a2801726bc24c89aa800f080c3ec400397fe270c1108aea8003005469480011a3e003c0058ccb0006001c0a8857f0d3a4f243e28d24800f000468f8007188e000c6938fb9001900560008d1f001e001c623800308e211f46938467001b11344604001801e16240078001001a349400a8c99007e2fd40038c4701d2002c66580030002210c34b86c1025206ac0204015801e10146958021000e311c01d800b19960054691806f000600040d884851d5634a414683ff005234740d6858f1a2e207c0678e18805334ac01080011da500366958007188e00ec007800b19960054691800307ee034403086a10e8e003464c81b1090a11e40738d290a12349a006c0031a56001c623803b01a2018434b86c10d36105c010800f072e002c665800122a21eb40d58cb71a52104499e800d1331003e0038c47007600f40148167002a348c69083950016332c0378003001e1fb404c8bf50e6637f40be86a1196e019499680eb019e1a1c0868d17041a39fc679804b1e6d00f669280d1002a348c69087ed0e661a8409d40299a4200546918007188e000c0148d250076034401e40298052002c66580570a56148c2948d2900be00546918007188e000c7aa8fb51ea232dc258821a80bf002c66580570a46000401481b103c6427c003852b0cde14a46238fb52136237445583511119) (ReplayFast.packedGroup 6 0xfbc50f8a391642126469940f785c6190c386876923b20bec2b7843302421782079cb2b0212236a076cf551c0e04dc738818e813b41ac04e40e981de25745d9409d8ace03946ee80e9013901b61bf806d01564e4a074c1dd150e159c1da8427177604949508d330442298204ec56701ca37740748a8b013a049448e8a870b86109c95090dd1a66088453687e114c5027604e812481d7377427081df0322039e7aa88f2813b03a454580e70c9219ac48e8593113e2a1c54082210c86106c04e93090c461e443cb87110eee1dd417d8571024205041dd87630a2903a62b385a70bd9039e6ee8a6081cb37748cb40d59aea46ac2a640d3859e12d2068cc0f1139033e65f8247048630da066cc9d027e334a065c4390c29031e66281491849002600485f50af9018e32b806307362cba060c5db06ea177406040c580661972006c5970019024644f921b113e0244464834d097221d2048c0c7018a4d240a680cb018a024409288890f9e165c06640cb819e4d2406280910f9e032c46786450192094c34240cf916202440928889018a1f3c3db87770786033606488c6819722c4320889f05c6172c0488125111203143e78a4f0cea032446385390ef6088474b84af11860d3426e88748193167c00840918122031e03488928123171c06285a32692334404880938b46005c04940c5913e23341a58893068a22d42a385a708d21f3c2e58fb3004622fc46280c5119e009c7208175024903166e48fd30fc60cb40b740c38a7a29dc86240bf8b9e0fba05dc80107e60fba053c345131500e601c908280f34fac03c40a38a861c82009c0e10025028667e8db6813b165c304409b815215b2008c53b0b96010c03d89bd133e0b9415c400ba662002c0a6809e801722f404f932f133a00441a886491c461fe400589b91b9a346c04d85350d09002e4d48889130e388c37a88010f2612e44d789ad1356002c3e684e9021212ca008c8890022261c04f814d013900464c380a3135e388c04f8997002202ec8f389b90142029c4d540a1814626bc4c3899705c6027c3248e2309c6129c21c848d02423d5417c8fdd014102ee008809f0c92388c05d89ab09c6129c21c84651c9a123205dc011130e265c05189af1c460d144ce83611372029e05d8fa3135900464c380a30022029c1a2899d06c2388c4c387f9157a13741a586b712e5029e4cb80a3135e261c711809f09f614044d689b924d21ed43a593031356138c9538f410aae1462008c4e7132e028c4d78987013e004424a84a7135602fc0538dcd09f626e44d68dd51fca4c0a05fc0a3135e261c71181590a0626b44dc80bba0fe4c0a053c0a3135e261c1a2899d014e1fe405d8d7d06ce070c4dc86410cf902ee3fc89af130e04241a2899d014e0304092842f130e388c3fc834b12e6343c1c580571352057c185841b18c9029e4c38e230ff202ac05480ad1a8e197a008c0a70146027c3248e2311ce237c0c4866b0cea00442ab92a68023237c71188e7030e05ec0b3800b194e32f460480111055029e051809f0c92261c711847f090a185491189ab0016248a051ce23013e1fe42f189b921064cbc4ce8325132e19042548691082e13849a185930c261b1c0924039a68612a401c8d0c814313a44d6409f930e02744db89871352027c4dc80a108d222f42e5834d11ee3d047d98801135626bc4d687cd086a125c2d092d48143027c4dc898700c2197a04fc9b70046027c23489fd0a7a014c05088f7069e25cc10a93ed0b0102864db809f08d2261c25c865e813f26dc33b8987135239043d3869306960d344b988f70b96009c7d98125261226ba04ec3451339026e2cf809b0a764ecc45e409b932e026c4dc820b130e167c32086470a3219ac44489ab092a042492187030e1235e43a8867908aa374493d84e7075626b421991331f4a172c6d0409b8b3e191c29d90d3223e17ac8d9859108e24eec8f3409995aa2b94714834d13f224ac25c88010dea2b7c56c92b115b5025e29e80b527da29aa04acac115f9024e11e840920d238ac2098f9481232ae400a408f86a2035a046c64506d902061938bae80ff0b241e8407d86b6008203cc05f071101be084870b220501ae16783c9047901a61a5889e809f465c01f40399b3a191427b8f2f007237dc07d803122e2122201cc48b1c7215ec8d3402b88763eda00bc5c71f6201ac03e8e3500fa00e403480230aa216742c9807f002e01e41a686610f421e7c3c18d7900560b94789804f042a085c389404fa3da1de4141402b8072164c2ce806900fa005c03c834f069a19843d3876d009e00ac4ef404f80d600e403485a3045201bc65d402ba3da39a471b401780fa00e40348023009e005c037806b092a14cc21184250c3212541dd802b01020e2c11482e5067a489c245402b805600643ee408186be0dac114407f807201a400b806f00d6497c114860f215501e603c807f00d601a494f822880ff01f400b909f1c0101f6303803880f300e42d1802700d216742c9893f129e250c4a383cf236d01a601c85a300d219dc013894d00d600e42d180690b2616745b6807900fa38cc5ae83cf136e07c4571407d8072168c2ce80690cee009c03e865705ca487c1ad8e6713d6386a03ec349162501e601c85a3168501a601c85a30b3a2db403586eb002e01bc5ae8b7316a22dec29c8a8f2146)))) (q (q (ReplayFast.packedGroup 6 0x26247e389ee808b17542e386510b461464038804480db175401d802f0b8e194403685cf0106168c28c80459fa2383c7db8463008a124a041d3f50bba175402586510b9e171c172836f269a1894597406d8b9e01b2038cfdf20d60c1418088e080db4fd40318133005e25ac034898907dd01a629f83a880c7171c2ee85d50096158c2b285a30c6219441b7806306462cbc8e89227089e097a025c237209a244201dd3f52536030406e80e30baa171c2ee905b0b9e00c67e38651276a206c10b82e506de497c112832308ea0c32017c5d50bb619441e582e5074100961988852803b01c4124824517d9001600586fd003a19243358005020600942ad8fb90209009601281030c9219ac6ee802f020a3ee47bc80a9026e03e4036402f8c92040c01d8104804b040c82f8025070a00bc01888f310dd00c6017905f004a0dfc324866b1bba3d5419e863301f24b840658f1a805f417c012837f0c9237742e58289005e3d5412c833d0c6618c407c92e10256031c994402f8c9219ac41285cb0512093415781030b2600ec2b4821d054617fc43f4025a76a0394081802f004a21ba017d05f1bba030c6ee864900963d5403a802f003600c407c92910a7a34da025d05f1bba012c7aa806880db111405c8fb880d30d04297833e8097040c324803b112a2fc42bb813d00d100ee21c8de71f71001682f8ddd01aa1924335801d1bba0014025803b00da156404192e10176123a041c08b088a377482f80c31bba192404e848b012223cc06c8d9080db00ec6ee905f0c920274067837f00da4b8431980830916132419e4083819e417c1bf8ddd01a101b600d93e68077377482f8649013a020c06d837f070a41ac03682cd01ce4b840708441017a346c215803b10d2489c4f0403b90e623cc0df803b0a66483a073ccdb01f203467aa833c80db41ac6ee905f0c92027404180db070a242407080d10a7a01b2070d2e1026e11046bb88f310d221ca06dcddd20be0dfc96983850c920274579866b20d615440688989121204dc06d40d1888a2bda041cddd0c92027433580cf0106156407080e70916122431980d081cf19246ee809d01ce3dec79080da81cf192433585510ab63774579906f1036085c69b40e18c9237746c881fc81b723cc04840d18c9219ac6ee905f12aa1114061cec51bee0e2a041c09d019e02a40418137088a02ee07c8954810702ec048404b8c9200746ee804b043e04641e5933d087224da025c01d009619247dc8083090212146ee905f0cd6036c06580c71eaa3f5426b80c3005e00c407c86350aa20342061d05f1bba04dc7628df7017a3e5421580c31fa5036e06580c701b63b146fb8f1b0715036e01780311ef60346067837f0b31032e05480ad1d8204da063c01b003e394409b40c38a661392041c00520be020c47983850177090c0684083803a00146ee889f069a21ca025c6490cd6417c6ee8d8b072e02cc05e8411010602ec09b848d1c7222a46bb855b0096033a05dc445091a03e405c40838986014407a40058c92007400280bb072e020c07493748107417c32480830cd502ee82f86490cd6377404e808398a602440a58c27070a156c06740058c9200746ee80830122027462980050296050c6138c0d036207f40708884813b032c08c40058c9219ac82f8ddd1896314c6288c4d0296457c6138005070a07f406c80cf0ab23642041cfd50122020c79d83cb267a02f404e81191c0e47a204ecc4b18a631446278c550286142460689171eaa12c461040838062087c629814b0286309c7628c0c803b41ac00e405b96c212645a5401d8dfa0072025c37f0679009647c88ae803b049400e8ddd076a00940258b6100b638b405d88c71696042424c8b6f0ed62d5a02dcddd0c920ed4012815d118e2d2c0848b3d0cd6164c595874b0fd62d5a025c0391bba1924335802503be1c0434884f500b6020c21586f51382038c2ac887d06962262012c6fd15110076835809d0ace377432483b501ee03ac107801d004a48ec30a80c3267a381c24640258ace19246ee802521ba170c26792e11faa4b6a012c0251bba159c324882f0096031c247848d267a0e5c6f5862707dd031e82f8ddd1eaa063c04880db071637dc7bd80cf018e051c45740db9212036c076404ba0be37741c081d50c3a076c0ea8649125223941f7401da0d603dc02588d70ace012c82f8649088a18cc3178ddd076a020c073890f02360074601887d0121039e02583ef004b0094380408384762cc2012c4f509c21a4433a893d0856020c01240c3817a24241e58a788097159c3248441088a18cc3178ddd076a170c06180fb01ce012c79e80910c4e23cc923807281cf170c22084430c5e19246ee81d503b607f475288e51175012e02585632382039c048404b8096024449a88f281f7170c324890f1266158a07bc4b901ee0b1c82f837f0c92159c9c940f78ace37741da881120de03dc2e58443088a2624403803481ef159c324866b1fa637741da88110472024407b848d01f607540de838a81f7172c703813701f218d42a8828b115e033c0c58147058503de2b386490dea10544008685157a14140da838a81d737742b386490cd60ed42c98091024a286c4fc822101d61c1c38187090eda03dc3a883c30c42288c48e8a1f093249ea075c091021237744fc924304160c740758a19084e) (ReplayFast.packedGroup 6 0x53c5c18b9d1b062e42069c2e500ca2c1c49086f5068a2792065c24d05ca01943c180cb160d0346317833702fe118c23a861104f9033e031808c818f3c4c0638d390a6e0b940328783160e24840ad8341049a032e1a28a9315161d4c55040c785ca019478980c70046085438940c7818e192c38c40c7818a1e0c3ad82e51e262c1c1a2863508662a4c5528a8b102214e42248aa10b5e360a062c2e50b963fe405a80c51556167c7db40c5868a2c1a05ac0b50a760b9478980a30e25027e29e809e81870204592822912ce12e449040c19342297a034c0170b9e0fbc2608068817f02a47049334817708a400140b9817201a62e780688173005c2e78046816f16747db40b5842a0822050c4e10eb9027e12d8bd7016a455c459409d950e4a8428840338066031431d8e41013e008404e90650142294a04ec09d014308b404f409d814200cc33080c50c76390404e40a18142027c010804e8167127404840a1813e008455f409f8066198404f89ed256a0282051c217004502860198e41013e1984050849b115902860198e41155a00cc7208b27013f027c062863b006619847208659172e08041b285171a360d2c979834d10ee0b94050409f806639041138b530cc102765da849d11d5011e7cb880906c2182c1f787fb0a0605949388046811f43bc466408ba5422a32041c0310be501063dc833a805337942538005064d001e014812516be00a4003804105e501a600b8bd88083005c5ae85d50c8a173c0498361017e20245d39158800f19640038125107e2a142ea8b570c764d54167809f17261e7c386803115b20b8c110808f05ed001e09280170b9e001c114402996be2a14020808b0ebe00a45428fd309c2093a014c5f906c24b4c0348469150a00a45ac8b55013e02748ac84e7049e020c3c980d711de2d1c15784970c050276328864d15b22c8c5ab408b96be00a45ae40858ee21e3c28a81c30c020abc85540838ca20b94312407d849a1f92034c36100d2177c0914041a6a62a9c5af802916be013c2f4832d008101c62cb8a3c809f4ad412f84c080530b14584883f06aa2a1441f802916ae0d2c0648a1c80532c2400288c3009e19a456c8a8500e22d1c084800b0ace165c1a58221232e315c50e8119099a3f4c0b38c9d1c7a00a49bb8cd2809f2b640058baf009e2d5a038ca85069a250c3c992ae80db194c867406986c20b9c12d9255010e0cfc0dd85e680cb01e41d34063802e001a02ec4bd24e900c600b921f03060d6c18b85c71fda0b9416782551f2a06bc6d6889b1082186c412859d03ee156c01883588013096c00440559a9e33841bd8d408097072c7e24049868a2a92020c06503be4b1a014c05d0015003e00785c500523d043024029801e17147a0800f0bbe0084014804100920e9c007833508a50126010800f0052177c020804904b6193c7d7891f067e12440fa8c2a8093096c9138faf067e0bb41b98136808329ec1e240298c9e10e400783071b4a00a426d91050b1a2432014c00f0042193c2f2845306e63b644718029123d003e010800f094e00144c9400f8082008400740418f2600841968040808b34442d5833e8083488432786368077172416787e5185900963fe803f1061000e194800280430b9432b85cb214a0094022832b007604cc1848df7050a43e4010403b85ca429470f803b08b63f4a01dc2e508721abc85280450076172c19580250a82010432b83f119260cc439d807c80770b9401d90a4808b0b9485280250a7e10e43578041066201147898988808b195c125403b9c3e11747e9402585ca429429f854108721abc2e580410076195c11581331fa6137c27184db052a011416b82331312211439d804b0092034c012404b85ca42942a084390d5e010429f8657045604cc7e984df008a0b5c42289890466138c09a85cb0222015404281e5185a161a022c5cb014a02cc19584290aaa20da020c5cb0082129c1728439214a1abc2aa832b057d010625382e50cae10e495392e51f723f643398de50cd642942618551100a195c357873b12ba396c010403b85ca195c21c90a51bfe152c2a4804120f2011467e8faf04b64d9c43690c5009600d401d92088097006c029927f27360592022c045008210e4025939b060d012e22d8fce808b010421c92231f8601149138fae808b028c85240258046079c1988025000233746618ce117d209041f589c28083195c85285490b8a10e467e8faf04b603c402087bb051100ee21c8cfd1f5e46240af8163192602dc0298306805f269447f81c913a500960e28882800f0aa4012860d27ea00bc2e385cf0182009407180dd0076012c01185d50ca21a7c3178dc7000e011428c8233057e25fc099888908be1aaa025c0531bd63dec11983b880774ed410a855b0aaa0b943eb4025805e4fd42ea83750bba176c01d8025108e3f4c18c8fd109ca115c15f4025a7ea00bc01d85cf0bba00947e8854f133608cc40786b4804b4fd401785cf004a153c4cd8233008900969fa85db06ea20b4017803b0b9e175434f8541008a14641db8024808b0fbc64f403b86ea176c029855b0aaa3f444cd8847046627ca017c5cf00c617749fa85d5009600ec01785c706ea176c328804506de01a441688470c1e1ee45974069805e0dbc4b5806924ba13f49fa85dd007601b403185c706ea3f442a8899b02ca)) (q (ReplayFast.packedGroup 6 0x1ec8ce8e8f163a01ca00cc43d003200c4328836505ca489405a89ca803714ec0368ef30ab900663278637009e393a008c0110f16168c325866b0006171c74780b9002e02fc00c801f142a00ac7fc801a8023192400885a32555004600885c7000602e400289d1003a007c05e801a803f004400b8e3a803b004400285c70006274405c84fb0037004425d85a30fe2005c98b84288023171c00f878b000a168c001801b1d1e005c00e802500420aac25382cb01be411c33382d3017226047db8675047e0042012c37f21d10086862846d0d5d00462498f550022139475380ec803f000c05c801d0b46005c2e38a1505aa007c3258fdf0cd63a3c0128027005a14f4010402d8006168c2e3801f0c9619ac00d84a700f60ee42ae40278a76269a012c309053a2f542c287d680432c7c730401f810200740018e090b4602e495e8f1d047e168c4c0401d8b46368c00180b90b46171c30d8409002e006c7e4801d003e116c44b801507720a442fb401f800602e42d185c7002e4a1c4068e26803b192c00cc0030b8e00648998f87094e280200cc5a30b8e186c00b88970006006c74780b9081217dc8ce880d0522006479e401b803e37ac6838c048007006c0018049001d006e00185cb1a0e003c87c853d153900669f587d0802329c491a84d6801f000c0218031002e172c0078019002218cc316863105ca0bb490b807b064e246c779866d266d004600180430062003c00d8019002210541ac401980ea006401680b11e26009200dc0030086172c0138f1305ca1f5c29f853b003600ec4c4401b8006010c2e5802705ca3c4c3eb853b10c614fc31780170042195c01882630aca00d4168803d006e0134028801b218a35ec2498c6103d6211c7ef830500aa002c430801d00ba102413e405d833e2a1c02e834d1e0901760848715048a092461b4055802e002c599840904fa02440848a86807b172c01380031e26010c17287d70a7614fc69c803ba18a482201ac5cb0006159429d853f0516431402692091a71009e018800f0006009c7c393b30c5e18c4314853f218a1d32013c00f004e000c8378011001e005c0624027842e000c0218031059209c453f86330c5a18c490b8025072e124c2f78d9a804b29fc318862d1a6e34440578376801f000c00b85cb0bba448401380250c5e18c4314853f0a7633f42ed80350d060dcc1b88847218a3f443e580dd05160a1c4c48337001e124c27280ef031d00d667e91210b96000c021801717f246244238fd1001e146c272828b042e3392012c0270062018c11485cb0006005c1938c3f0bb6434c91b80250baa462496988471fa200f4009803a804b000c0318031064e434c2ed864f187e172c2ee8043046a01ec90b86830baa2db40128cf9108e34dc7e8839d01ba0ccc14340278006018c40080311f12019a001c0030aa200d4013912100aa01747028b1d066a419a02ac5a3006a009c03180030b3a46a4018832904522db401280172242156c0078c3f0bb613941f08cf9010e183405d40278006154410a821700ca168c0018035006208a42ce855b042a16b443c83290002005c0138055042e172c035807f00f20ddc0e0927509a901ae13d895f00d6335203cc5a30b3a005c0418ddf00f1020e2d182290b3a0ca40008017004e01ac66a861900f3263405d406b84861e6a02ac59d0006156c10a85ad10f200d42d18031042e005c03580ab015202b416883e100aa0ca41148377000201140138277017638ac03c405580d602940018551042a085c02a406b8b3a000c2ad82150b5a21e401a8551042e168c01880170ede01ac05780bd14fa0f8402a80ba80d7172c00185ad0ede01fc2ce855b042a21e401a85a30062085c00b81e900d60ca41148377000201144c8802704e201e666a8243007501ae0018551042a085c032cf1300ab0b943894035800600c425c8079132a4fb42e785d30ede02a44d9402f81822612013c035005d000e2d1800300aa018c01340038b4600c41948002806b2db404a822115a6072449740038b0600c42e5800305160b4410940038006008c2d1859d002e000404a8035254a009c0438fc91b76062c0c6808f1e4201942ed842880cb331c12089b6806b01349f38cff0015000e2d1803100464884001859d0b46008c5b6881b047200c4533853f0652009401380871f9202240c2818d006a040467c40038b96206c313828b0c32299c29f859d0472008c2d180311cf6000a02ac0230b4600c4910403b934a1a5402a4031806241a401d80c9012500ee032803b0b3a416c2d185930106002c053806b037200041a8822116da35fc5b7406b8b460cb201dc08300d6168c2d6803a814f0264530406b8b96005c0354031a0d200c2041d0690baa024c1b0808280770cb401d4065865a18fa024c5cb0a7a096c7e58f008037006c17280651e26172c5838063002e2d24490815b0b5a010c7db802723fa192c890853f10c6389c0c2866b13120a2406880a68037248400d8049016e1bd45a440b785ca3fe43d080330f1e172c05b8fb70b26167c5c19309173d02de1728ff90b9602da024d0bb06a24a7400d87b500922c1a062c5cb1c4d012695190390091006e1728065003624841a38ebc80370b942e580c70036085c062886d06820a240448164818b031c10b8023018a1d6c172806501961884069929d019e) (q (ReplayFast.packedGroup 6 0x3c7a08002800b002400280070002002c5b08a8916962d5c048805b26061d2c1a587711442033c0a68b6f00962c32005c001175e000437e800f00024804002913300a6167c36c80110c96002c17f801a8017014c29d8027046208643e187d6801300240b380038eba000c0024009801e002486e8914801300140018345001a24c2002c0010016001400a8647001e167c29d807b05560f1c2368009102a363a004c001001600540079201001244cc10583ab014e0244002849500de000400a859f0a320d2c41d80c91435002e0058665002a002c00980c309c6006600786748027002c2258a6f00122c5400a80010b3e14ec97f800f0972004c7db8fcb25b5002e005800913a9002e00583451c8619041a980010022049400e82bb0e1d00560038add001200540038369000e2d2c5448b6f16c2190400790dd16ae13a4048930321c61d2200ac00f1e820062004c007002a00242894019800e0da200ac00700122a2470980010022275c0024009800200a40078014800f00642b38007001217b2009cb0f16122c2c9588b04801b003c86e4009803200340038567001e12e4004400d801a278c0038a910002003c0088125001601c46d0878d21ba3ecc6bc8a8524322a1a006cabf0002001400584a7000200140038567002204942cb834b145200341928669013233041a8801f0bd900360008011024a001424a800f143602440849083143e00346e88a1d21ba3682006c74f0d264c2450c40078002001c00880130ace023455f400780262afc00980010022049433b800b0042200400384b9158e00345828b29161d00360008011024a00343d840218eba004e00080390002001425380010ace0094010800f0cee437400385670002465c0098011024a002c2cb8005012200ac110803f004619a40a28cd2805700040028495002204945308adb15ae03cc56a40238ace465c110803f004619a426680cc804b00046d08011000a159c01089d68047088401f866918ad0086008864506aa0d9405893eb2725003e339800f1fa62afa007c5cb001e00842e192968043003c2e18a8a80330044000401789520012007c6731fa6169c0008005095231ca001c14d000300042e1800f000612e4000400f8042003c31c80030002205c48e8125002e0d2c50f8019143a13a401185c10ee5008e0018001004224740598a1e8033437400140178006437400780030002008440b891d0de2376c3d48775150e049454284e90139003e0018001001e12e455f400f80060004010801915220d2c25c8a28800700843ae8003003201da001c00f004218e40008da1102a171412d80030712049405190e700be35fc38b8351055e01140548dbc801f008431c867700020d343ae8da10fce171412d80030a7a0e240928bd70016017c2cd8d7f1f021c5c1a8920f055e026c6de4001804211a400b8c7300022d8c5458345161e00640188b75024a2cfc0ba8e4080030084000875d003201dc010801718e600043ae8031024a11a472087a70d2617f4007834d0039003e0188125128a4c2449f40018042003c11480330f4e1a4c00080230049003e010801718e6003c092800b0032008c01287910f4600cc9d180a6804b008400b8c73001e04945b48b45083611a42fe40238042005c639800f024a008c10b82150416002c0b384691c824aa42ca87a10f4e0abc15e84471f021c143ad87830d2641bc1a884e70bfa339402c83fb0f260e0c00e87bd16762d845aa908b1b0a4c2c1708ea905e100760458a86802f00842348017024a00740158abf1b420064012402b8b963ecc010875d122a00647d88a91150a3f8c31c8dcb240a024200ec017024a0084234834d069600ac01785cb005a007411480a71f6218f432e87a10f063ecc4a7893f12864aa463a8d85055e01f2017c34b004211a497f8da10032077c63a8a28805b008401987a10f060d341a5802b0b961bd43ae8fb11fda24fc4a1824d1b0900ae4a486f5144500960ef887080432a3c8f78a8f13922a3c0108b7309724bc2010c02b16ce009409285a707de172c5a18913005e00845ae8acb005a4ac4849875b16f62db41b084eb09ce0212010c02b0b4e0fbc01089630a5a4712017c02b0b4e0fbc3c48761005a00847d1402d80562d9c5a185a716ba2b2c9588b7b1e824b5421a8b508057380c37a8a26804b000c40b8da080432a3c27984fb09fa13fc4e4815f09ba015c51a84d2803f170c8ce823f0c560102000c01f003200045ec864f0002009400e802106d9009600e800f00d1000601280010032193c175809f1209009600c80010a7a170c012919d0aba025c48240258cb2173c2d280218bbe007c00c801d016a2f62000c0190042009432c8329003a193c01585830002177c1778a0f044225c2015c5c30a7a20348ce807b1d1e08fc72991570bca42f2012c4b900390086010929b003e215c172836f0032196401185df209a30d2010c01f00322f6400c8659016a0cba00fd2b5003e00842708fcf0039008600c8abe803f4ad400c801d0bbe2c8400f8019003a177c59086590652000407f802e803f0d1432c8329240e0d34659803f11e9007600c8228802719148ac80050a42007400980050c8a18dc334814d008e08f44eb401d8bbe4fac00e80050a7a170c0308d8906c219a48ce807b1ca6010200ec5cf0b4a1794030853d0b86) (ReplayFast.packedGroup 0 0xc00080170006028400c4003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34242 : (runProg 6 (evenMask 217) (s34242,get4 s34242 0) p34242).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h4 h28 h30 h36 h64 h76 h84 h90 h93 h100 h102 h107 h114 h119 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s34242 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4204,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5220,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),(R Z6995 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨⟨Z270,(R Z4748 u76 76),Z270,Z270⟩,⟨Z1121,(R (R (R (R Z5352 u36 36) u90 90) u100 100) u102 102),Z1121,Z1121⟩,⟨(R u107 Z2230 107),Z7163,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u119 Z3257 119)⟩,⟨⟨Z436,(R Z4921 u90 90),Z436,Z436⟩,⟨Z1370,Z5503,Z1370,Z1370⟩,⟨(R u107 Z2444 107),Z7516,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3550⟩,⟨⟨Z683,(R Z5072 u84 84),Z683,Z683⟩,⟨Z1638,(R Z5714 u102 102),Z1638,Z1638⟩,Z2649,Z3801⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4294 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z5253 u36 36) u100 100),Z926,Z926⟩,⟨(R Z2055 u36 36),Z7055,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4791 u76 76) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5374 u90 90),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R (R Z2266 u36 36) u43 43),Z7244,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3359⟩,⟨⟨Z493,(R Z4948 u90 90),Z493,Z493⟩,⟨Z1392,Z5613,Z1392,Z1392⟩,⟨Z2487,(R Z7590 u28 28),Z2487,Z2487⟩,Z3632⟩,⟨⟨(R u7 Z714 7),(R Z5119 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),Z5787,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2697,Z3859⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4486 u36 36) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u4 Z973 4),Z5276,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7092,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1205,(R Z5415 u90 90),Z1205,Z1205⟩,⟨Z2326,Z7400,Z2326,Z2326⟩,Z3422⟩,⟨⟨Z553,(R (R Z4992 u36 36) u100 100),Z553,Z553⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R Z5660 u36 36) u100 100) u102 102),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z7691 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3690⟩,⟨⟨(R u71 Z751 71),(R (R Z5145 u84 84) u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1789 u3 3) u36 36) u43 43),Z6888,(R (R (R Z1789 u3 3) u36 36) u43 43),(R (R (R Z1789 u3 3) u36 36) u43 43)⟩,(R u126 Z2800 126),(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u36 36),Z4668,(R (R u4 (R Z163 u3 3) 4) u36 36),(R (R u4 (R Z163 u3 3) 4) u36 36)⟩,⟨Z1072,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1072,Z1072⟩,⟨Z2180,(R Z7134 u28 28),Z2180,Z2180⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4881 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1235,(R (R Z5451 u36 36) u100 100),Z1235,Z1235⟩,⟨(R u126 Z2390 126),(R Z7447 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3472⟩,⟨⟨(R u93 Z641 93),Z5034,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1583 93),(R (R Z5688 u36 36) u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z7757 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩,Z3739⟩,⟨⟨Z804,(R Z5195 u90 90),Z804,Z804⟩,⟨(R Z1921 u102 102),Z6919,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u119 Z2863 119),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4228,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,Z5237,Z859,Z859⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7005,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u119 Z2907 119)⟩,⟨⟨Z290,(R (R (R (R Z4756 u36 36) u76 76) u84 84) u100 100),Z290,Z290⟩,⟨(R Z1127 u94 94),(R (R (R Z5358 u36 36) u90 90) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2236 107),Z7191,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3321⟩,⟨⟨Z456,Z4927,Z456,Z456⟩,⟨Z1375,(R (R Z5590 u36 36) u100 100),Z1375,Z1375⟩,⟨Z2459,(R Z7526 u28 28),Z2459,Z2459⟩,Z3569⟩,⟨⟨Z691,(R (R (R Z5077 u84 84) u90 90) u102 102),Z691,Z691⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5729 u102 102),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,(R u119 Z2656 119),Z3808⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4308 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u3 3),(R (R Z5257 u36 36) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R (R Z2078 u100 100) u102 102),Z7071,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z4796 u76 76) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),(R Z5379 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2274 107),Z7266,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3376⟩,⟨⟨(R (R Z515 u3 3) u43 43),Z4953,(R (R Z515 u3 3) u43 43),(R (R Z515 u3 3) u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5627,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2495,(R Z7594 u28 28),Z2495,Z2495⟩,Z3642⟩,⟨⟨(R u7 Z722 7),(R (R (R (R Z5127 u36 36) u84 84) u100 100) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1706,Z5829,Z1706,Z1706⟩,(R (R (R Z2740 u54 54) u55 55) u61 61),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4495 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u4 Z986 4),Z5291,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u121 Z2128 121),Z7098,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4845 u36 36) u76 76) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1212,Z5433,Z1212,Z1212⟩,⟨Z2334,Z7412,Z2334,Z2334⟩,Z3428⟩,⟨⟨(R u4 Z561 4),(R (R Z4998 u36 36) u100 100),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5665 u36 36) u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u121 Z2550 121),Z7706,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3707⟩,⟨⟨Z774,(R Z5156 u84 84),Z774,Z774⟩,⟨(R u107 Z1808 107),Z6892,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u126 Z2813 126),(R (R Z3986 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4724,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z5324 u90 90),Z1082,Z1082⟩,⟨(R Z2187 u122 122),Z7146,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3117⟩,⟨⟨(R u1 Z389 1),(R Z4887 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5461 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z7457,Z2404,Z2404⟩,Z3498⟩,⟨⟨Z653,Z5052,Z653,Z653⟩,⟨Z1589,(R (R Z5692 u36 36) u100 100),Z1589,Z1589⟩,⟨Z2623,(R Z7763 u28 28),Z2623,Z2623⟩,Z3754⟩,⟨⟨Z808,(R Z5200 u90 90),Z808,Z808⟩,⟨Z1928,(R Z6936 u28 28),Z1928,Z1928⟩,(R u119 Z2868 119),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4264 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z885,Z5243,Z885,Z885⟩,⟨(R u71 Z2021 71),(R Z7043 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u119 Z2914 119)⟩,⟨⟨(R Z297 u102 102),(R Z4771 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1135 7),(R (R (R Z5362 u36 36) u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2240 107),Z7198,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3333⟩,⟨⟨Z473,(R Z4937 u90 90),Z473,Z473⟩,⟨Z1381,(R (R Z5595 u36 36) u100 100),Z1381,Z1381⟩,⟨(R (R Z2475 u46 46) u64 64),Z7559,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3575⟩,⟨⟨(R Z701 u94 94),(R (R Z5085 u84 84) u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1663 1),Z5766,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2663,Z3828⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R Z5264 u102 102),Z958,Z958⟩,⟨(R (R Z2082 u100 100) u102 102),Z7076,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4801 u36 36) u76 76) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1183,(R Z5394 u90 90),Z1183,Z1183⟩,⟨Z2310,Z7293,Z2310,Z2310⟩,Z3384⟩,⟨⟨Z531,(R (R Z4979 u36 36) u100 100),Z531,Z531⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5633,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2504 u128 128),Z7621,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3649⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5133 u36 36) u84 84) u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1736 u36 36) u50 50),Z5836,(R (R Z1736 u36 36) u50 50),(R (R Z1736 u36 36) u50 50)⟩,(R u119 Z2746 119),Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4512 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,Z5304,Z1046,Z1046⟩,⟨(R (R Z2159 u46 46) u58 58),Z7102,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4857 u76 76) u102 102),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1224,Z5440,Z1224,Z1224⟩,⟨(R Z2344 u125 125),Z7419,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3443⟩,⟨⟨(R Z620 u29 29),(R Z5010 u102 102),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1553,(R (R Z5670 u36 36) u100 100),Z1553,Z1553⟩,⟨(R u114 Z2590 114),(R Z7737 u28 28),(R u114 Z2590 114),(R u114 Z2590 114)⟩,Z3713⟩,⟨⟨Z782,(R Z5175 u84 84),Z782,Z782⟩,⟨Z1885,Z6896,Z1885,Z1885⟩,(R u119 Z2854 119),(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4735 u76 76) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5341 u90 90) u102 102),Z1103,Z1103⟩,⟨(R u107 Z2220 107),Z7152,(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R Z3123 u122 122) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z4905 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5470,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2425,Z7490,Z2425,Z2425⟩,Z3506⟩,⟨⟨(R u30 Z660 30),(R Z5060 u84 84),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u93 Z1594 93),(R (R Z5702 u36 36) u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2638 u55 55),Z7820,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3759⟩,⟨⟨(R u1 Z814 1),(R Z5205 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6955,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u119 Z2874 119),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4274 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5247 u36 36) u100 100) u102 102),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2038,Z7048,Z2038,Z2038⟩,Z2923⟩,⟨⟨(R u7 Z306 7),(R Z4779 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R (R Z5368 u90 90) u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2255,(R Z7217 u28 28),Z2255,Z2255⟩,Z3352⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4942 u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1388,(R Z5605 u102 102),Z1388,Z1388⟩,⟨Z2481,Z7584,Z2481,Z2481⟩,Z3610⟩,⟨⟨Z705,(R Z5094 u84 84),Z705,Z705⟩,⟨(R u65 Z1692 65),Z5779,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2675,Z3833⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4474 u36 36) u100 100),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u84 84),Z5269,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7083,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u71 Z329 71),(R Z4835 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1197,(R Z5402 u90 90),Z1197,Z1197⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7355 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3390⟩,⟨⟨Z547,Z4987,Z547,Z547⟩,⟨(R u93 Z1490 93),(R (R (R Z5655 u36 36) u100 100) u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u57 Z2518 57),Z7630,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3665⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5137 u36 36) u84 84) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6884,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u119 Z2758 119),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4584,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1054 93),Z5310,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2171,Z7107,Z2171,Z2171⟩,Z3071⟩,⟨⟨(R u71 Z362 71),(R Z4865 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1231 u84 84),(R (R Z5446 u36 36) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u126 Z2377 126),Z7440,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3449⟩,⟨⟨Z629,Z5017,Z629,Z629⟩,⟨(R Z1579 u29 29),(R (R Z5683 u36 36) u100 100),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u114 Z2599 114),(R Z7743 u28 28),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3733⟩,⟨⟨Z794,(R Z5188 u84 84),Z794,Z794⟩,⟨Z1911,Z6903,Z1911,Z1911⟩,(R u119 Z2858 119),(R Z4044 u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4743 u76 76),Z247,Z247⟩,⟨Z1112,(R Z5348 u90 90),Z1112,Z1112⟩,⟨(R u107 Z2224 107),Z7158,(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R u65 Z427 65),(R Z4911 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1364 u28 28),Z5490,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2434 107),Z7498,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3524⟩,⟨⟨(R u30 Z669 30),(R Z5066 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1606,(R (R Z5706 u36 36) u100 100),Z1606,Z1606⟩,(R u119 Z2644 119),Z3784⟩,⟨⟨(R u65 Z843 65),(R (R Z5210 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z6978,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2878,(R (R (R Z4144 u36 36) u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4206 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5221,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2007 71),(R Z6996 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z2903 u55 55) u64 64)⟩,⟨⟨Z284,(R Z4749 u76 76),Z284,Z284⟩,⟨(R Z1123 u94 94),(R (R (R Z5353 u36 36) u90 90) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u107 Z2232 107),Z7165,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z440,Z4922,Z440,Z440⟩,⟨Z1372,Z5507,Z1372,Z1372⟩,⟨(R u107 Z2446 107),Z7518,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3563⟩,⟨⟨Z685,(R (R Z5073 u84 84) u90 90),Z685,Z685⟩,⟨Z1640,(R Z5715 u102 102),Z1640,Z1640⟩,(R u119 Z2651 119),Z3803⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4300 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R Z5254 u36 36) u100 100),Z932,Z932⟩,⟨Z2064,Z7062,Z2064,Z2064⟩,(R u57 Z2946 57)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R Z4792 u76 76) u90 90),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R u71 Z1167 71),(R Z5375 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z7250 u28 28),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3372⟩,⟨⟨Z496,(R Z4949 u90 90),Z496,Z496⟩,⟨Z1393,Z5614,Z1393,Z1393⟩,⟨Z2489,(R Z7591 u28 28),Z2489,Z2489⟩,Z3633⟩,⟨⟨(R u7 Z716 7),(R Z5120 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5818,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u114 Z2703 114),Z3860⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4487 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u4 Z976 4),Z5285,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7093,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z334,(R (R (R Z4841 u36 36) u76 76) u100 100),Z334,Z334⟩,⟨Z1207,(R Z5416 u90 90),Z1207,Z1207⟩,⟨Z2328,(R Z7401 u28 28),Z2328,Z2328⟩,Z3424⟩,⟨⟨(R u4 Z555 4),(R (R Z4994 u36 36) u100 100),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z5661 u36 36) u100 100) u102 102),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2544 121),(R Z7693 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩,⟨⟨Z758,(R (R Z5146 u84 84) u102 102),Z758,Z758⟩,⟨(R (R (R Z1790 u3 3) u36 36) u43 43),Z6889,(R (R (R Z1790 u3 3) u36 36) u43 43),(R (R (R Z1790 u3 3) u36 36) u43 43)⟩,(R u126 (R u114 Z2803 114) 126),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u36 36),Z4702,(R (R u4 (R Z164 u3 3) 4) u36 36),(R (R u4 (R Z164 u3 3) 4) u36 36)⟩,⟨Z1076,(R Z5319 u90 90),Z1076,Z1076⟩,⟨(R Z2183 u122 122),(R Z7135 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3105⟩,⟨⟨(R u71 Z370 71),(R Z4884 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1239 57),(R (R Z5452 u36 36) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2393 126),(R Z7449 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3475⟩,⟨⟨(R u93 Z644 93),Z5038,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1584,(R (R Z5689 u36 36) u100 100),Z1584,Z1584⟩,⟨(R (R u114 Z2611 114) u122 122),(R Z7759 u28 28),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z3750⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5196 u36 36) u90 90) u100 100),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1922 u102 102),Z6926,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u119 Z2864 119),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4248,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,Z5239,Z864,Z864⟩,⟨(R u71 Z2016 71),Z7038,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u119 Z2908 119)⟩,⟨⟨Z294,(R (R Z4765 u76 76) u84 84),Z294,Z294⟩,⟨(R Z1128 u94 94),(R (R (R Z5359 u36 36) u90 90) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2237 107),(R Z7192 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3322⟩,⟨⟨Z459,Z4929,Z459,Z459⟩,⟨Z1376,(R (R Z5591 u36 36) u100 100),Z1376,Z1376⟩,⟨Z2461,(R Z7527 u28 28),Z2461,Z2461⟩,Z3570⟩,⟨⟨Z693,(R (R Z5078 u84 84) u90 90),Z693,Z693⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5730 u102 102),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R u119 Z2657 119),Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4310 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u3 3),(R Z5258 u102 102),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z7072 u28 28),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z321 71),(R (R Z4797 u76 76) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5380 u90 90),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2294 u76 76) u100 100),Z7278,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3378⟩,⟨⟨(R (R Z517 u3 3) u43 43),(R (R Z4954 u36 36) u100 100),(R (R Z517 u3 3) u43 43),(R (R Z517 u3 3) u43 43)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5628,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2498,(R Z7595 u28 28),Z2498,Z2498⟩,Z3644⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5128 u36 36) u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z5830,Z1712,Z1712⟩,(R (R (R Z2741 u54 54) u55 55) u61 61),Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4504 u36 36) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u4 Z989 4),Z5295,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2136,Z7099,Z2136,Z2136⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1217,Z5435,Z1217,Z1217⟩,⟨Z2336,(R Z7413 u28 28),Z2336,Z2336⟩,Z3430⟩,⟨⟨(R u4 Z564 4),(R (R Z4999 u36 36) u100 100),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5667 u36 36) u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u121 Z2551 121),Z7718,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3708⟩,⟨⟨Z777,(R Z5169 u84 84),Z777,Z777⟩,⟨(R Z1814 u100 100),Z6893,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u126 (R u114 Z2816 114) 126),(R (R Z3988 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4730,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u30 Z1084 30),(R Z5325 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u107 Z2216 107),Z7147,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u1 Z392 1),(R Z4897 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5462 u102 102),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2409,Z7474,Z2409,Z2409⟩,Z3501⟩,⟨⟨Z654,Z5053,Z654,Z654⟩,⟨(R u93 Z1590 93),(R (R Z5699 u36 36) u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2629,(R Z7764 u28 28),Z2629,Z2629⟩,Z3756⟩,⟨⟨(R Z809 u76 76),(R Z5201 u90 90),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1931,Z6940,Z1931,Z1931⟩,(R u119 Z2869 119),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z887 u50 50),Z5244,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7044,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,Z2916⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4772 u36 36) u76 76) u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1137 7),(R (R Z5363 u90 90) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2241 107),Z7200,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3335⟩,⟨⟨Z484,(R Z4939 u90 90),Z484,Z484⟩,⟨Z1384,(R (R Z5596 u36 36) u100 100),Z1384,Z1384⟩,⟨(R (R Z2477 u46 46) u64 64),Z7564,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3577⟩,⟨⟨(R Z702 u94 94),(R (R Z5086 u84 84) u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u1 Z1666 1),Z5769,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2666,Z3829⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4422 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R Z5265 u102 102),Z961,Z961⟩,⟨Z2083,Z7078,Z2083,Z2083⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 Z326 71),(R Z4806 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1189,(R Z5395 u90 90),Z1189,Z1189⟩,⟨(R (R Z2316 u46 46) u61 61),Z7294,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R u107 Z535 107),Z4981,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u93 Z1484 93),Z5636,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2505 u128 128),Z7623,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3651⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5134 u36 36) u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1738 u36 36) u50 50),Z5845,(R (R Z1738 u36 36) u50 50),(R (R Z1738 u36 36) u50 50)⟩,(R u119 Z2748 119),Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4524 u102 102),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1049 u29 29),Z5306,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7103,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u7 Z342 7),(R Z4860 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1228,Z5441,Z1228,Z1228⟩,⟨(R Z2345 u125 125),Z7421,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3445⟩,⟨⟨Z621,Z5013,Z621,Z621⟩,⟨Z1560,(R (R Z5671 u36 36) u100 100),Z1560,Z1560⟩,⟨(R u114 Z2592 114),(R Z7738 u28 28),(R u114 Z2592 114),(R u114 Z2592 114)⟩,Z3715⟩,⟨⟨Z783,(R Z5176 u84 84),Z783,Z783⟩,⟨Z1893,Z6897,Z1893,Z1893⟩,(R u119 Z2855 119),(R Z4012 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4736 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5342 u90 90),Z1105,Z1105⟩,⟨(R u107 Z2221 107),Z7154,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z421 65),(R Z4906 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,Z5472,Z1341,Z1341⟩,⟨(R u107 Z2428 107),(R Z7491 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3517⟩,⟨⟨Z663,(R (R (R Z5061 u36 36) u84 84) u100 100),Z663,Z663⟩,⟨(R u93 Z1595 93),(R (R Z5703 u36 36) u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u119 Z2640 119),Z7834,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3760⟩,⟨⟨(R u1 Z817 1),(R Z5206 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6957,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u119 Z2875 119),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4276 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5248 u36 36) u100 100),Z917,Z917⟩,⟨Z2044,Z7049,Z2044,Z2044⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z309 7),(R (R Z4784 u76 76) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),(R (R Z5370 u90 90) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2258,Z7223,Z2258,Z2258⟩,Z3353⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4944 u90 90),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1389,Z5609,Z1389,Z1389⟩,⟨Z2482,Z7586,Z2482,Z2482⟩,Z3611⟩,⟨⟨(R u7 Z707 7),(R Z5095 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),Z5783,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2684,Z3835⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4476 u36 36) u100 100),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z968 u84 84),Z5270,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),Z7084,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z330 71),(R Z4836 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1200,(R Z5409 u90 90),Z1200,Z1200⟩,⟨Z2322,(R Z7358 u28 28),Z2322,Z2322⟩,Z3412⟩,⟨⟨(R u4 Z548 4),Z4989,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R Z5656 u36 36) u100 100) u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7639,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3670⟩,⟨⟨(R u71 Z746 71),(R (R Z5138 u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1765,Z6885,Z1765,Z1765⟩,(R u119 Z2761 119),Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4586,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1058 93),Z5311,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2173,Z7124,Z2173,Z2173⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z4866 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1232,(R (R Z5447 u36 36) u100 100),Z1232,Z1232⟩,⟨(R u126 Z2380 126),(R Z7444 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469⟩,⟨⟨(R u93 Z631 93),Z5018,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),(R (R Z5684 u36 36) u100 100),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u114 Z2602 114),(R Z7744 u28 28),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3735⟩,⟨⟨Z798,(R Z5191 u84 84),Z798,Z798⟩,⟨Z1914,Z6905,Z1914,Z1914⟩,(R u119 Z2859 119),(R Z4046 u76 76)⟩⟩,⟨⟨⟨Z267,(R Z4744 u76 76),Z267,Z267⟩,⟨Z1114,(R Z5349 u90 90),Z1114,Z1114⟩,⟨(R u107 Z2225 107),Z7159,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4914 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1365 u28 28),Z5491,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2438 107),Z7499,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3545⟩,⟨⟨Z679,(R Z5069 u84 84),Z679,Z679⟩,⟨Z1614,(R (R Z5707 u36 36) u100 100),Z1614,Z1614⟩,(R u119 Z2645 119),Z3786⟩,⟨⟨(R u65 Z845 65),(R Z5211 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z6988,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2897,(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4208 u36 36) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R Z5235 u36 36) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2010 71),(R Z6997 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨Z285,(R Z4750 u76 76),Z285,Z285⟩,⟨(R Z1124 u94 94),(R (R (R Z5355 u36 36) u90 90) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u107 Z2233 107),Z7167,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3318⟩,⟨⟨Z452,Z4924,Z452,Z452⟩,⟨Z1373,(R (R (R Z5587 u36 36) u100 100) u102 102),Z1373,Z1373⟩,⟨Z2451,Z7520,Z2451,Z2451⟩,Z3564⟩,⟨⟨Z687,(R (R Z5075 u84 84) u90 90),Z687,Z687⟩,⟨Z1649,(R Z5727 u102 102),Z1649,Z1649⟩,(R u119 Z2652 119),Z3805⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4304 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R (R Z5255 u36 36) u100 100),Z935,Z935⟩,⟨Z2076,Z7068,Z2076,Z2076⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4794 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R Z5377 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2269 107),(R Z7253 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3373⟩,⟨⟨Z499,(R Z4950 u90 90),Z499,Z499⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨Z2491,(R Z7592 u28 28),Z2491,Z2491⟩,Z3635⟩,⟨⟨(R u7 Z719 7),(R Z5125 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5819,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2717 u84 84) u100 100),Z3861⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4488 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u4 Z980 4),Z5288,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7096,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨Z1208,(R Z5417 u90 90),Z1208,Z1208⟩,⟨Z2330,Z7407,Z2330,Z2330⟩,Z3425⟩,⟨⟨(R u4 Z557 4),(R (R Z4995 u36 36) u100 100),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R Z5662 u36 36) u100 100) u102 102),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u121 Z2547 121),(R Z7694 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3692⟩,⟨⟨Z770,(R Z5153 u84 84),Z770,Z770⟩,⟨(R (R Z1791 u3 3) u43 43),Z6890,(R (R Z1791 u3 3) u43 43),(R (R Z1791 u3 3) u43 43)⟩,(R u126 Z2807 126),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u3 3) 4) u36 36),Z4704,(R (R u4 (R Z165 u3 3) 4) u36 36),(R (R u4 (R Z165 u3 3) 4) u36 36)⟩,⟨Z1077,(R Z5320 u90 90),Z1077,Z1077⟩,⟨(R Z2185 u122 122),Z7140,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3106⟩,⟨⟨(R Z386 u68 68),(R Z4885 u76 76),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5453 u36 36) u100 100),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2396 u102 102),(R Z7450 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3489⟩,⟨⟨Z647,Z5040,Z647,Z647⟩,⟨Z1586,(R (R Z5690 u36 36) u100 100),Z1586,Z1586⟩,⟨(R (R u114 Z2612 114) u122 122),(R Z7760 u28 28),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩,Z3752⟩,⟨⟨(R Z806 u76 76),(R (R Z5197 u90 90) u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1923,Z6932,Z1923,Z1923⟩,(R u119 Z2865 119),(R (R Z4074 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4254 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z866,Z5240,Z866,Z866⟩,⟨(R u71 Z2018 71),Z7040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u119 Z2910 119)⟩,⟨⟨(R Z295 u102 102),(R (R Z4767 u76 76) u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R (R (R Z5360 u36 36) u90 90) u100 100),Z1129,Z1129⟩,⟨(R u107 Z2238 107),Z7193,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3326⟩,⟨⟨Z461,Z4934,Z461,Z461⟩,⟨Z1377,(R (R Z5593 u36 36) u100 100),Z1377,Z1377⟩,⟨Z2463,(R Z7528 u28 28),Z2463,Z2463⟩,Z3572⟩,⟨⟨Z696,(R (R Z5081 u84 84) u90 90),Z696,Z696⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5731 u102 102),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,(R u119 Z2658 119),Z3826⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4322 u36 36) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u3 3),(R Z5260 u102 102),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R Z2080 u102 102),Z7073,(R Z2080 u102 102),(R Z2080 u102 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4798 u76 76) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5381 u90 90),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2295,Z7280,Z2295,Z2295⟩,Z3380⟩,⟨⟨(R (R Z518 u3 3) u43 43),Z4962,(R (R Z518 u3 3) u43 43),(R (R Z518 u3 3) u43 43)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5629,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2501 u128 128),Z7606,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3645⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5130 u36 36) u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u36 36),Z5832,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2743 u54 54) u55 55) u61 61),Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4506 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5296,Z1023,Z1023⟩,⟨Z2151,Z7100,Z2151,Z2151⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1222,Z5438,Z1222,Z1222⟩,⟨Z2339,Z7417,Z2339,Z2339⟩,Z3437⟩,⟨⟨(R Z569 u28 28),(R (R Z5000 u36 36) u100 100),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5668 u36 36) u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u114 Z2587 114),Z7724,(R u114 Z2587 114),(R u114 Z2587 114)⟩,Z3710⟩,⟨⟨Z779,(R Z5170 u84 84),Z779,Z779⟩,⟨Z1871,Z6894,Z1871,Z1871⟩,(R u119 Z2852 119),(R (R (R Z4002 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4732,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,(R Z5326 u90 90),Z1088,Z1088⟩,⟨(R u107 Z2217 107),Z7148,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4899 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5463 u102 102),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2423 u43 43),Z7480,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3503⟩,⟨⟨Z657,Z5056,Z657,Z657⟩,⟨(R u93 Z1591 93),(R (R Z5700 u36 36) u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2635 u55 55),(R Z7766 u28 28),(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3757⟩,⟨⟨(R Z810 u76 76),(R Z5203 u90 90),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1937,Z6946,Z1937,Z1937⟩,(R u119 Z2872 119),Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R (R Z4268 u36 36) u90 90) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R u114 Z897 114),Z5245,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7046,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,Z2917⟩,⟨⟨(R u7 Z304 7),(R Z4774 u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R (R Z5365 u90 90) u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z7203,Z2242,Z2242⟩,Z3337⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4940 u36 36) u90 90) u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1386,(R (R Z5597 u36 36) u100 100),Z1386,Z1386⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7568 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3606⟩,⟨⟨(R Z703 u94 94),(R (R Z5087 u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1672 1),Z5771,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2671,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z5266 u102 102),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2089 57),Z7080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4826 u36 36) u76 76) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1191,(R Z5396 u90 90),Z1191,Z1191⟩,⟨(R (R Z2318 u46 46) u61 61),Z7301,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R u107 Z538 107),Z4984,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u93 Z1485 93),Z5651,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2506 u128 128),Z7624,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3661⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5135 u36 36) u84 84) u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u114 Z1746 114),Z5846,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2755,Z3882⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4548 u102 102),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1051 93),Z5307,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7104,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z343 7),(R Z4863 u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1229 u84 84),(R (R (R Z5443 u36 36) u100 100) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2346 u125 125),(R Z7434 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3446⟩,⟨⟨(R Z625 u29 29),Z5014,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R (R Z5680 u36 36) u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u114 Z2596 114),(R Z7739 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3725⟩,⟨⟨Z787,(R Z5186 u84 84),Z787,Z787⟩,⟨Z1894,Z6898,Z1894,Z1894⟩,(R u119 Z2856 119),(R Z4020 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4739 u36 36) u76 76) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,(R Z5345 u90 90),Z1106,Z1106⟩,⟨(R u107 Z2222 107),Z7155,(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z422 65),(R Z4908 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z5485,Z1358,Z1358⟩,⟨(R u107 Z2432 107),Z7496,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3519⟩,⟨⟨(R u30 Z664 30),(R (R Z5062 u84 84) u102 102),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1598,(R (R Z5704 u36 36) u100 100),Z1598,Z1598⟩,Z2642,Z3762⟩,⟨⟨(R u1 Z823 1),(R Z5207 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,(R Z6961 u28 28),Z1977,Z1977⟩,(R u119 Z2876 119),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4282 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R (R Z5250 u36 36) u100 100),Z922,Z922⟩,⟨(R Z2052 u36 36),Z7051,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4786 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),(R (R Z5371 u90 90) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,Z7225,Z2261,Z2261⟩,Z3355⟩,⟨⟨(R Z491 u90 90),(R Z4945 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,Z5610,Z1390,Z1390⟩,⟨Z2484,(R Z7588 u28 28),Z2484,Z2484⟩,Z3613⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5115 u36 36) u84 84) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),Z5784,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u114 Z2693 114),Z3854⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4482 u36 36) u100 100),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z969,Z5273,Z969,Z969⟩,⟨(R u121 Z2117 121),Z7086,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z331 71),(R Z4837 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1201,(R Z5411 u90 90),Z1201,Z1201⟩,⟨Z2323,Z7366,Z2323,Z2323⟩,Z3413⟩,⟨⟨Z550,Z4990,Z550,Z550⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R Z5658 u36 36) u100 100) u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7647 u28 28),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3672⟩,⟨⟨(R u71 Z748 71),(R (R Z5140 u84 84) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1787 u3 3) u36 36) u43 43),Z6886,(R (R (R Z1787 u3 3) u36 36) u43 43),(R (R (R Z1787 u3 3) u36 36) u43 43)⟩,Z2764,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4642,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u93 Z1064 93),Z5312,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2175,(R Z7130 u28 28),Z2175,Z2175⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z364 71),(R Z4867 u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1233 u84 84),(R (R Z5449 u36 36) u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2384 126),(R Z7445 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3470⟩,⟨⟨Z632,Z5019,Z632,Z632⟩,⟨(R u93 Z1581 93),(R (R Z5685 u36 36) u100 100),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R u114 Z2607 114) u122 122),(R Z7754 u28 28),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩,Z3737⟩,⟨⟨Z799,(R Z5192 u84 84),Z799,Z799⟩,⟨(R Z1919 u102 102),Z6906,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u119 Z2860 119),(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z4746 u76 76),Z268,Z268⟩,⟨Z1115,(R Z5350 u90 90),Z1115,Z1115⟩,⟨(R u107 Z2226 107),Z7160,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4917 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1368,Z5492,Z1368,Z1368⟩,⟨(R u107 Z2439 107),Z7508,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3546⟩,⟨⟨Z680,(R Z5070 u84 84),Z680,Z680⟩,⟨(R u30 Z1620 30),(R Z5709 u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u119 Z2646 119),Z3787⟩,⟨⟨(R u65 Z847 65),Z5218,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),(R Z6992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R Z2899 u54 54) u55 55) u64 64),(R Z4184 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4226,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5236 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2012 71),(R Z6999 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u119 Z2905 119)⟩,⟨⟨Z287,(R (R Z4755 u76 76) u84 84),Z287,Z287⟩,⟨(R Z1126 u94 94),(R (R (R Z5356 u36 36) u90 90) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2234 107),Z7168,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3319⟩,⟨⟨Z453,(R (R Z4925 u36 36) u100 100),Z453,Z453⟩,⟨Z1374,(R (R Z5588 u36 36) u100 100),Z1374,Z1374⟩,⟨Z2454,(R Z7522 u28 28),Z2454,Z2454⟩,Z3568⟩,⟨⟨Z689,(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),Z689,Z689⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5728 u102 102),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2655,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4306 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z938 u3 3),(R (R Z5256 u36 36) u100 100),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R (R Z2077 u100 100) u102 102),Z7069,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z319 71),(R (R Z4795 u76 76) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5378 u90 90),(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R u107 Z2271 107),Z7261,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3375⟩,⟨⟨(R Z514 u3 3),(R Z4951 u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5616,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2493,(R Z7593 u28 28),Z2493,Z2493⟩,Z3641⟩,⟨⟨(R u7 Z720 7),(R Z5126 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),Z5821,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2719,Z3862⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4494 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u4 Z982 4),Z5289,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2126 121),(R Z7097 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1210,(R (R Z5431 u36 36) u100 100),Z1210,Z1210⟩,⟨Z2332,Z7409,Z2332,Z2332⟩,Z3427⟩,⟨⟨Z559,(R (R Z4997 u36 36) u100 100),Z559,Z559⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5664 u36 36) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u121 Z2548 121),(R Z7695 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3696⟩,⟨⟨Z771,(R Z5154 u84 84),Z771,Z771⟩,⟨(R u107 Z1805 107),(R Z6891 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u114 Z2809 114) 126),(R (R Z3979 u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R u4 (R Z166 u3 3) 4) u36 36),Z4716,(R (R u4 (R Z166 u3 3) 4) u36 36),(R (R u4 (R Z166 u3 3) 4) u36 36)⟩,⟨Z1079,(R Z5323 u90 90),Z1079,Z1079⟩,⟨(R Z2186 u122 122),Z7141,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3107⟩,⟨⟨Z387,(R Z4886 u76 76),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5460 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,(R Z7451 u28 28),Z2401,Z2401⟩,Z3495⟩,⟨⟨Z652,Z5047,Z652,Z652⟩,⟨Z1588,(R (R Z5691 u36 36) u100 100),Z1588,Z1588⟩,⟨Z2613,(R Z7761 u28 28),Z2613,Z2613⟩,Z3753⟩,⟨⟨(R Z807 u76 76),(R Z5198 u90 90),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1925,Z6933,Z1925,Z1925⟩,(R u119 Z2866 119),(R (R Z4076 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4262 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,Z5242,Z875,Z875⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7042,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u119 Z2911 119)⟩,⟨⟨(R Z296 u102 102),(R (R Z4768 u76 76) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1132 7),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2239 107),Z7196,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3328⟩,⟨⟨Z462,Z4936,Z462,Z462⟩,⟨Z1379,(R (R Z5594 u36 36) u100 100),Z1379,Z1379⟩,⟨Z2472,(R Z7529 u28 28),Z2472,Z2472⟩,Z3574⟩,⟨⟨(R Z699 u94 94),(R (R Z5083 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1659,Z5765,Z1659,Z1659⟩,Z2659,Z3827⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z943 u3 3),(R Z5263 u102 102),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z2081 u100 100),Z7075,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z324 71),(R Z4800 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5390 u90 90),Z1182,Z1182⟩,⟨Z2306,Z7284,Z2306,Z2306⟩,Z3382⟩,⟨⟨(R (R Z519 u3 3) u43 43),Z4964,(R (R Z519 u3 3) u43 43),(R (R Z519 u3 3) u43 43)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5631,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2503 u128 128),Z7618,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3647⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5131 u36 36) u84 84) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1735 u36 36) u50 50),Z5835,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,(R (R Z2744 u54 54) u61 61),Z3875⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4510 u36 36) u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),Z5297,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2157 u46 46) u58 58),Z7101,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u121 (R u107 Z3056 107) 121)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4848 u36 36) u76 76) u100 100),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1223,Z5439,Z1223,Z1223⟩,⟨(R Z2342 u125 125),Z7418,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3441⟩,⟨⟨Z599,(R (R Z5001 u36 36) u100 100),Z599,Z599⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5669 u36 36) u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u114 Z2589 114),(R Z7735 u28 28),(R u114 Z2589 114),(R u114 Z2589 114)⟩,Z3712⟩,⟨⟨Z780,(R Z5171 u84 84),Z780,Z780⟩,⟨Z1879,Z6895,Z1879,Z1879⟩,(R u119 Z2853 119),(R (R (R Z4004 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1090 30),(R (R (R Z5340 u36 36) u90 90) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 Z2219 107),Z7150,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R Z3120 u122 122) u128 128)⟩,⟨⟨(R u65 Z415 65),(R Z4901 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u30 Z1305 30),Z5469,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2424 u43 43),Z7484,(R Z2424 u43 43),(R Z2424 u43 43)⟩,Z3505⟩,⟨⟨(R u30 Z658 30),(R (R Z5057 u84 84) u90 90),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u93 Z1592 93),(R (R Z5701 u36 36) u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2637,Z7818,Z2637,Z2637⟩,Z3758⟩,⟨⟨Z811,(R Z5204 u90 90),Z811,Z811⟩,⟨(R (R Z1948 u46 46) u54 54),Z6953,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u119 Z2873 119),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4272 u90 90) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u114 Z909 114),Z5246,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z2030,Z7047,Z2030,Z2030⟩,Z2920⟩,⟨⟨(R u7 Z305 7),(R Z4777 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R (R Z5366 u90 90) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2254,Z7204,Z2254,Z2254⟩,Z3351⟩,⟨⟨(R Z488 u76 76),(R (R Z4941 u90 90) u102 102),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1387,(R Z5598 u102 102),Z1387,Z1387⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7578 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3609⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5090 u36 36) u84 84) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1689 65),Z5773,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2673,Z3831⟩⟩,⟨⟨⟨Z35,(R (R (R Z4472 u36 36) u100 100) u102 102),Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5267 u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2091 57),Z7082,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3018⟩,⟨⟨(R u71 Z328 71),(R Z4834 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R Z5401 u90 90),Z1195,Z1195⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7322 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3388⟩,⟨⟨(R Z540 u76 76),Z4986,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u93 Z1487 93),(R (R (R Z5653 u36 36) u100 100) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2507,Z7625,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5136 u36 36) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u114 Z1758 114),Z5850,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u119 Z2757 119),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,Z5309,Z1053,Z1053⟩,⟨Z2164,Z7105,Z2164,Z2164⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R u7 Z344 7),(R Z4864 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1230 u84 84),(R (R Z5444 u36 36) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2347 u125 125),Z7439,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3447⟩,⟨⟨(R u93 Z628 93),Z5016,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1578,(R (R Z5682 u36 36) u100 100),Z1578,Z1578⟩,⟨(R u114 Z2598 114),(R Z7742 u28 28),(R u114 Z2598 114),(R u114 Z2598 114)⟩,Z3729⟩,⟨⟨Z788,(R Z5187 u84 84),Z788,Z788⟩,⟨Z1897,Z6899,Z1897,Z1897⟩,(R u119 Z2857 119),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4741 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,(R Z5347 u90 90),Z1108,Z1108⟩,⟨(R u107 Z2223 107),Z7156,(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3211⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1363 u28 28),Z5486,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2433 107),Z7497,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3521⟩,⟨⟨(R u30 Z666 30),(R Z5063 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1604,(R (R Z5705 u36 36) u100 100),Z1604,Z1604⟩,Z2643,Z3763⟩,⟨⟨(R u65 Z840 65),Z5209,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z6969,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2877 119),(R (R (R Z4142 u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4284 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,(R (R Z5251 u36 36) u100 100),Z924,Z924⟩,⟨(R Z2053 u36 36),Z7054,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R (R Z5372 u90 90) u102 102),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2264 u36 36) u43 43),Z7227,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3357⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4947 u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1391,Z5612,Z1391,Z1391⟩,⟨Z2485,(R Z7589 u28 28),Z2485,Z2485⟩,Z3620⟩,⟨⟨(R u7 Z713 7),(R Z5117 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),Z5786,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u114 Z2694 114),Z3858⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4484 u36 36) u100 100),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z971,Z5274,Z971,Z971⟩,⟨(R u121 Z2119 121),Z7091,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z4838 u36 36) u76 76) u100 100) u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,(R Z5414 u90 90),Z1203,Z1203⟩,⟨Z2325,Z7398,Z2325,Z2325⟩,Z3415⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4991 u36 36) u100 100) u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R Z5659 u36 36) u100 100) u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7650 u28 28),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),(R (R Z5141 u84 84) u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1788 u3 3) u36 36),Z6887,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R Z2770 u125 125),(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z4644,(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R u93 Z1067 93),(R Z5314 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2177,(R Z7133 u28 28),Z2177,Z2177⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4880 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1234 u84 84),(R (R Z5450 u36 36) u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u126 Z2386 126),(R Z7446 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3471⟩,⟨⟨(R u93 Z635 93),Z5020,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1582 93),(R (R Z5686 u36 36) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z7755 u28 28),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩,Z3738⟩,⟨⟨Z800,(R Z5193 u90 90),Z800,Z800⟩,⟨(R Z1920 u102 102),Z6918,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u119 Z2862 119),(R Z4058 u90 90)⟩⟩,⟨⟨⟨Z269,(R Z4747 u76 76),Z269,Z269⟩,⟨Z1118,(R Z5351 u90 90),Z1118,Z1118⟩,⟨(R u107 Z2228 107),Z7161,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u119 Z3255 119)⟩,⟨⟨(R u65 Z431 65),(R Z4919 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1369,Z5493,Z1369,Z1369⟩,⟨(R u107 Z2440 107),(R Z7512 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3547⟩,⟨⟨Z682,(R Z5071 u84 84),Z682,Z682⟩,⟨Z1637,(R Z5710 u102 102),Z1637,Z1637⟩,Z2647,Z3789⟩,⟨⟨(R u65 Z849 65),Z5219,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6993 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z2900 u54 54) u55 55) u64 64),(R Z4192 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34242 ok34242)
