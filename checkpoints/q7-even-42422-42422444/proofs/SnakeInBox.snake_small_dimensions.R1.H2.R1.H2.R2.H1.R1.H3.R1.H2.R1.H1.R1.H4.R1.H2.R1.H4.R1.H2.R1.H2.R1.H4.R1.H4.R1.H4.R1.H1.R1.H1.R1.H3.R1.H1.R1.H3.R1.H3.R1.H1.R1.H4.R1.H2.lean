import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s15077 : Store4 := (node (node (node (node (node (lf 1138821) (lf 12282405043) (lf 9076870067985174806694) (lf 1117019164310814784)) (node (lf 14161191059) (lf 7084410014100092207262) (lf 2105593) (lf 2056358)) (node (lf 87971467575444) (lf 58829979623499) (lf 1080966174479351866) (lf 108862389682208)) (node (lf 1035927981531652258) (lf 2023623) (lf 1117015864433705004) (lf 828755800930730020))) (node (node (lf 11074117765) (lf 99517749035156) (lf 61030076604459) (lf 1080973870188331080)) (node (lf 99516339626117) (lf 141300197695649) (lf 17248952513) (lf 87970325725196)) (node (lf 53330676293661) (lf 130305886871693) (lf 125356406407192) (lf 7010429357724455305228)) (node (lf 12416589961) (lf 1117015867118911640) (lf 136354475704416) (lf 936849889374634032))) (node (node (lf 95118293049477) (lf 101717107974297) (lf 1080995317645164718) (lf 15302557822)) (node (lf 88520954929301) (lf 8338874188302428700867) (lf 3408225) (lf 138001058660388)) (node (lf 8265006124671624741008) (lf 16040714439) (lf 7084369465202851627036) (lf 891809492638236684)) (node (lf 24741897609229) (lf 14967070879) (lf 136354744156214) (lf 24741897609229))) (node (node (lf 1695903) (lf 105015911276699) (lf 9445818464107209818288) (lf 8855473106447699329120)) (node (lf 102815008792731) (lf 8412670170696942895236) (lf 3416479) (lf 138002669437008)) (node (lf 125905692565667) (lf 8855446076609772716176) (lf 136349911859228) (lf 114361558548560)) (node (lf 12819226795) (lf 15504007363) (lf 8265123232001670463546) (lf 12819226795)))) (node (node (node (lf 1204363) (lf 12550856883) (lf 1974503) (lf 1117004871196311624)) (node (lf 7748434236364146507923) (lf 864796144030826654) (lf 2105595) (lf 137999045165082)) (node (lf 10805829787) (lf 120410416439491) (lf 136353133191244) (lf 107764488667204)) (node (lf 1368229) (lf 14966907031) (lf 1117024660526858284) (lf 891809494248849444))) (node (node (lf 13221798021) (lf 105015777091751) (lf 16175177933) (lf 136354744336460)) (node (lf 6641530511650192507012) (lf 1153027620231119008) (lf 3514795) (lf 104463537258516)) (node (lf 106113677910169) (lf 1062963875027697860) (lf 1116998270905221144) (lf 7674539165976971395084)) (node (lf 828759099600830600) (lf 190221820583962) (lf 16644866228) (lf 909834889216999492))) (node (node (lf 7526974222789667537028) (lf 12953526453) (lf 62129856716849) (lf 126458065305702)) (node (lf 101715631349911) (lf 125907840311491) (lf 3424615) (lf 138002266636362)) (node (lf 12013838499) (lf 62127843418185) (lf 1116994972638724124) (lf 909828289194442764)) (node (lf 130303739125901) (lf 193520556818464) (lf 1117024661197946934) (lf 130303739125901))) (node (node (lf 10805715085) (lf 1126004372998078618) (lf 2056419) (lf 136354475262048)) (node (lf 120409073885339) (lf 13893165251) (lf 3473791) (lf 1130525565817438282)) (node (lf 15369347237) (lf 14295916691) (lf 1116992774689177644) (lf 7674566195271317061658)) (node (lf 1450033) (lf 15369789637) (lf 125356808847418) (lf 1450033)))) (node (node (node (lf 1597587) (lf 12550824083) (lf 1974501) (lf 1117015866312753224)) (node (lf 117108525670547) (lf 175926223028256) (lf 69826438225983) (lf 138000521560112)) (node (lf 10671579287) (lf 981897982089117834) (lf 136354072715354) (lf 122058139828318)) (node (lf 12416508041) (lf 2040021) (lf 136352328220736) (lf 104465954029630))) (node (node (lf 1269899) (lf 105015642742935) (lf 15906480301) (lf 125358957035610)) (node (lf 7822230220957885309060) (lf 13624713411) (lf 3473723) (lf 138004682424430)) (node (lf 123705863938193) (lf 1062963875027648652) (lf 136354743910424) (lf 828752500785184780)) (node (lf 102815948431523) (lf 1126021967331803290) (lf 136355549446256) (lf 1071971072872398928))) (node (node (lf 1187979) (lf 16711622837) (lf 16175194349) (lf 136355549708400)) (node (lf 88520954912905) (lf 117111478853765) (lf 3375473) (lf 1130514568553513002)) (node (lf 15235080355) (lf 132505178595533) (lf 864776898818342940) (lf 8781587004781436207116)) (node (lf 1062946280693907596) (lf 15101321425) (lf 1026926280639512634) (lf 1062946280693907596))) (node (node (lf 11879456905) (lf 1564735) (lf 1859763) (lf 16644866174)) (node (lf 18143888236565) (lf 22012362825) (lf 119858310889516) (lf 882782501905924108)) (node (lf 125906229502117) (lf 14698569923) (lf 837764097147093036) (lf 7010555469509138186272)) (node (lf 132504104607919) (lf 24025874535) (lf 1117002671636152384) (lf 132504104607919)))) (node (node (node (lf 10000343173) (lf 101716973625493) (lf 2040049) (lf 1035937873914544200)) (node (lf 117108525703317) (lf 141300197744825) (lf 1720444884026638398) (lf 138002669043792)) (node (lf 14966841503) (lf 42336231399437) (lf 16644137086) (lf 1071961174046523454)) (node (lf 1450149) (lf 1843353) (lf 119860995981402) (lf 891809494651502634))) (node (node (lf 42334217805837) (lf 9076653869361651925142) (lf 69826572574823) (lf 126459139752038)) (node (lf 12282159251) (lf 14161600707) (lf 3547567) (lf 104463939911706)) (node (lf 123708011454609) (lf 16040730831) (lf 136349643423768) (lf 828755799320117260)) (node (lf 837764100167843978) (lf 15101321435) (lf 1026926280371077174) (lf 837764100167843978))) (node (node (lf 1302667) (lf 9150449853405433594008) (lf 16175177937) (lf 1035953273654001760)) (node (lf 6789122479188201341064) (lf 125908377182341) (lf 3506545) (lf 1130514568956166192)) (node (lf 1351717) (lf 8855446076609906966728) (lf 136354743943196) (lf 7010483405318030360596)) (node (lf 11879702695) (lf 1153045214564843680) (lf 1116998273186922554) (lf 11879702695))) (node (node (lf 14027202705) (lf 69823216705591) (lf 16712130743) (lf 136355548889194)) (node (lf 88521223397525) (lf 13490495625) (lf 136351656796214) (lf 12349259912)) (node (lf 12282290339) (lf 1728711) (lf 1117004869317263404) (lf 7674701306558673305632)) (node (lf 12953460881) (lf 16040911015) (lf 1026943873228472384) (lf 12953460881))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 16175128805) (lf 136352327614528)) (node (lf 10403111059) (lf 864796144299327662) (lf 17249018041) (lf 16845717546)) (node (lf 87971467575436) (lf 113813212455107) (lf 136351925231674) (lf 12349390984)) (node (lf 11879637157) (lf 1630359) (lf 136354744074284) (lf 891806195713916964))) (node (node (lf 13221601413) (lf 101167217803412) (lf 199018987479114) (lf 125358554316876)) (node (lf 117108525670533) (lf 141300197630113) (lf 17248821441) (lf 104463000387596)) (node (lf 53330676293657) (lf 130306155323589) (lf 136351522684952) (lf 891794099475218444)) (node (lf 1515697) (lf 1794139) (lf 126459139489894) (lf 108864403341374))) (node (node (lf 112710479093893) (lf 136901614297269) (lf 131957436039342) (lf 126458065141862)) (node (lf 101715094462613) (lf 112713432342723) (lf 3473761) (lf 1130534359360454692)) (node (lf 8265006124671490523280) (lf 16040845519) (lf 1116992773615435804) (lf 855785093665898508)) (node (lf 26941055082509) (lf 1008928926708908190) (lf 125356540411958) (lf 26941055082509))) (node (node (lf 1695919) (lf 105015911211163) (lf 2056439) (lf 1035951068054077536)) (node (lf 120407194837147) (lf 8412670172896167501956) (lf 3359103) (lf 15973417070)) (node (lf 125906229436579) (lf 1745107) (lf 136351522848812) (lf 130854232965230)) (node (lf 12819226791) (lf 15504007331) (lf 981886981804605498) (lf 12819226791)))) (node (node (node (lf 1335435) (lf 12282388643) (lf 2040039) (lf 125358554284104)) (node (lf 99516071190675) (lf 860289795624386718) (lf 2056429) (lf 137999447818272)) (node (lf 10805829783) (lf 927853687049044106) (lf 123159530528864) (lf 13289062536)) (node (lf 12416589991) (lf 1108007568218308758) (lf 136350985601068) (lf 936849888569327652))) (node (node (lf 9731907717) (lf 105015777091735) (lf 16175177901) (lf 136353132920908)) (node (lf 7822122132367603810436) (lf 1153027620231053472) (lf 3178765) (lf 16845684886)) (node (lf 123708011454623) (lf 936861435992506508) (lf 125358553890840) (lf 7010483400919983849484)) (node (lf 1400875) (lf 122610245001371) (lf 15302295678) (lf 936856486981271620))) (node (node (lf 7527046280383705464964) (lf 106115288703129) (lf 202317723713616) (lf 131955623329898)) (node (lf 10805780631) (lf 125908377182403) (lf 3391851) (lf 138003608813662)) (node (lf 15235063971) (lf 62128917192781) (lf 837755301054070812) (lf 936849886958714892)) (node (lf 97318390243469) (lf 1585320401457250336) (lf 136351656689718) (lf 97318390243469))) (node (node (lf 11879456909) (lf 1126004372998013082) (lf 2056403) (lf 136354878750822)) (node (lf 6862900449933387776138) (lf 15503777987) (lf 3539327) (lf 1130534361910591562)) (node (lf 12148056197) (lf 1794259) (lf 819749698637578284) (lf 855785094605422618)) (node (lf 62126769446957) (lf 15906676933) (lf 1080966172667363386) (lf 62126769446957)))) (node (node (node (lf 1597603) (lf 6863008549520194945170) (lf 2040037) (lf 136354744303688)) (node (lf 117110136283283) (lf 175926222913568) (lf 210015244632158) (lf 16845832328)) (node (lf 12819095707) (lf 1679437) (lf 16644866187) (lf 130854232850542)) (node (lf 1515687) (lf 1745049) (lf 136352865091656) (lf 111063023796298))) (node (node (lf 1400971) (lf 135802505322663) (lf 1080994217999302828) (lf 136354073313370)) (node (lf 10268893331) (lf 14161584323) (lf 3473729) (lf 137999850618906)) (node (lf 123708011454621) (lf 14027448523) (lf 1117019161626460184) (lf 7010501415318493364236)) (node (lf 6862972516324592599178) (lf 1126020317460381850) (lf 16644472958) (lf 1071965575716913214))) (node (node (lf 1302673) (lf 136901614280857) (lf 17248952559) (lf 131955623444592)) (node (lf 10805780629) (lf 125908377247941) (lf 3441009) (lf 114360618450986)) (node (lf 12013887651) (lf 132506252353741) (lf 981870489130188828) (lf 7010456383720266088468)) (node (lf 1062944631225090188) (lf 15101321377) (lf 8486367067296275890234) (lf 1062944631225090188))) (node (node (lf 14026940553) (lf 35738356244535) (lf 1728691) (lf 136354877751398)) (node (lf 18143888236557) (lf 13490512069) (lf 136350985707564) (lf 909804099670196236)) (node (lf 125905692565637) (lf 14295916693) (lf 1116998272247398444) (lf 855785095008075808)) (node (lf 12953460909) (lf 24025874535) (lf 1117004870659440704) (lf 12953460909)))) (node (node (node (lf 11074084997) (lf 101167217918116) (lf 1974473) (lf 1080973869248757832)) (node (lf 99516071190661) (lf 106115691323553) (lf 17249018097) (lf 138003608567902)) (node (lf 1318945) (lf 44535388872717) (lf 1026906487148216344) (lf 909834885995774020)) (node (lf 12416491657) (lf 2040009) (lf 15302557876) (lf 936849888971980842))) (node (node (lf 147339658625037) (lf 9076626847213796245654) (lf 69826438324327) (lf 15302557802)) (node (lf 12282224791) (lf 15235342531) (lf 3424585) (lf 1130534358689366042)) (node (lf 7084274890716363292816) (lf 13893198023) (lf 1116987276057215004) (lf 891806194103304204)) (node (lf 837765199679471754) (lf 15101321423) (lf 1116998272918487094) (lf 837765199679471754))) (node (node (lf 1433739) (lf 34638576050203) (lf 132507057660081) (lf 125359358820448)) (node (lf 1269787) (lf 8412670172896167502018) (lf 3539313) (lf 1130534360165761072)) (node (lf 11611185315) (lf 8265082710607389065360) (lf 1117019161894895644) (lf 891800697081954324)) (node (lf 12819243183) (lf 15504023779) (lf 864793391492759610) (lf 12819243183))) (node (node (lf 10134659219) (lf 106115691405495) (lf 2023655) (lf 16644030570)) (node (lf 86322065875085) (lf 1712329) (lf 900822189384204346) (lf 13288784008)) (node (lf 12282355879) (lf 1728663) (lf 125358554054700) (lf 8781505950983259668512)) (node (lf 16174817457) (lf 15503777959) (lf 1117015865775882304) (lf 16174817457))))) (node (node (node (node (lf 1335429) (lf 12148170915) (lf 1892581) (lf 1117024661869035584)) (node (lf 12013723795) (lf 864796144299327646) (lf 2056411) (lf 137998105640972)) (node (lf 86321998758028) (lf 120410416455883) (lf 116561655455816) (lf 13288915080)) (node (lf 12416508069) (lf 2023575) (lf 1117019162968637484) (lf 828759099465662500))) (node (node (lf 11074183301) (lf 105015777091763) (lf 199018987479082) (lf 136353670594636)) (node (lf 117110136348821) (lf 869299194036617376) (lf 1157561459784024256) (lf 1130514566540247052)) (node (lf 106113677910173) (lf 130306155323533) (lf 1116992773347000344) (lf 7010456379322219577356)) (node (lf 1450121) (lf 52232909840411) (lf 15302295658) (lf 936853188446388286))) (node (node (lf 112711552966797) (lf 12953526455) (lf 1080995317645164718) (lf 1080990368634110054)) (node (lf 10268893333) (lf 117111478853827) (lf 3490145) (lf 138000119152682)) (node (lf 11208532131) (lf 1712209) (lf 819740902544556060) (lf 882806691430170636)) (node (lf 97318390292621) (lf 53332689952801) (lf 1117019163639726134) (lf 97318390292621))) (node (node (lf 927837191354318986) (lf 102816351084699) (lf 2023651) (lf 1117024664016519264)) (node (lf 102814874558611) (lf 13490512067) (lf 3383707) (lf 138004682702958)) (node (lf 12148121765) (lf 14698586323) (lf 6863008545114027376684) (lf 7010483408616565243930)) (node (lf 16040452263) (lf 1035953273856082082) (lf 1026943872825819194) (lf 16040452263)))) (node (node (node (lf 1597579) (lf 12282388627) (lf 1892553) (lf 1080980472224153672)) (node (lf 117108257235091) (lf 35738356162593) (lf 2105581) (lf 137999716253732)) (node (lf 12819112095) (lf 981897982156300426) (lf 16644735115) (lf 111063023550538)) (node (lf 11879637129) (lf 1843413) (lf 136351657132086) (lf 1071957877390688292))) (node (node (lf 900803498022609028) (lf 105015642841255) (lf 15906676941) (lf 1117024662674341964)) (node (lf 7822230220957885309074) (lf 1153027619828400288) (lf 3162395) (lf 16845832342)) (node (lf 106113677893785) (lf 1062963875027697804) (lf 1026943870544117784) (lf 891800696545083404)) (node (lf 58827831877675) (lf 1126021967331868874) (lf 136354878357606) (lf 936859785516154954))) (node (node (lf 7527046286980976582794) (lf 136902151184565) (lf 202317723713584) (lf 16644735082)) (node (lf 10268893321) (lf 125907840344261) (lf 3441003) (lf 138004682555502)) (node (lf 11476983971) (lf 62128917192777) (lf 1026926278626246684) (lf 1071957875780075532)) (node (lf 792728653582860428) (lf 1585320401457250336) (lf 8043645209526441345082) (lf 792728653582860428))) (node (node (lf 14026940557) (lf 1126002723126591642) (lf 2056371) (lf 16644866154)) (node (lf 8043492070650799079562) (lf 15503843527) (lf 136349911965724) (lf 1130534363252768862)) (node (lf 15369412773) (lf 1728707) (lf 7084387488397454164012) (lf 936849887898239002)) (node (lf 11879702701) (lf 15369543845) (lf 1117024661466382394) (lf 11879702701)))) (node (node (node (lf 873787397950750852) (lf 101716973740181) (lf 1876169) (lf 1035937872572366920)) (node (lf 86321931657349) (lf 106115691389105) (lf 210015244632126) (lf 138001461084222)) (node (lf 14966579355) (lf 44535388921925) (lf 16644137066) (lf 108864402948158)) (node (lf 1368201) (lf 1843401) (lf 125358017249356) (lf 130854233096302))) (node (node (lf 1663115) (lf 135801968320663) (lf 62129856929895) (lf 125359359688800)) (node (lf 10671562903) (lf 15235326147) (lf 3506497) (lf 93468823470106)) (node (lf 106113677861009) (lf 14027448519) (lf 136349643259928) (lf 891802895568371724)) (node (lf 783720904639398026) (lf 1826911) (lf 1026922981836144694) (lf 8781587032269226901566))) (node (node (lf 1433745) (lf 16711688377) (lf 16175194289) (lf 16644735102)) (node (lf 10268876937) (lf 117111747289221) (lf 3457393) (lf 130853293113386)) (node (lf 15235113123) (lf 123709085556881) (lf 1026943870812553244) (lf 891797398547021844)) (node (lf 1062946280693858444) (lf 123710025113761) (lf 864793390150582330) (lf 1062946280693858444))) (node (node (lf 11879587985) (lf 69823350956091) (lf 1126035161941164210) (lf 1117024664419172454)) (node (lf 15944730714125) (lf 13490512009) (lf 16644472971) (lf 936825697434468364)) (node (lf 125906229436549) (lf 14295802005) (lf 864785694911365164) (lf 108864000491552)) (node (lf 16174686381) (lf 15504007367) (lf 125358554218560) (lf 16174686381)))) (node (node (node (lf 13221568645) (lf 101167217918100) (lf 2040009) (lf 109959619362888)) (node (lf 117108257235077) (lf 141300197744817) (lf 17249018049) (lf 138004682309742)) (node (lf 35736342732825) (lf 114912724082829) (lf 1116978479695626264) (lf 936856483760046148)) (node (lf 1515685) (lf 1646745) (lf 16644735156) (lf 1071957877793341482))) (node (node (lf 95118293082253) (lf 106115288719541) (lf 131957436235982) (lf 131956697890928)) (node (lf 819742003801809042) (lf 14161633475) (lf 3391835) (lf 104464342564896)) (node (lf 8264866511433774596240) (lf 14966972619) (lf 136351522717724) (lf 828759097855049740)) (node (lf 26941055131685) (lf 15101321375) (lf 1008922876978135094) (lf 26941055131685))) (node (node (lf 1695883) (lf 172627486793770) (lf 17248952529) (lf 136354744500320)) (node (lf 50031738724379) (lf 7822338331541218279556) (lf 3449251) (lf 138001461477438)) (node (lf 12148056227) (lf 8855378520966094717072) (lf 136349911695388) (lf 7674566191972782178324)) (node (lf 16040468655) (lf 15369789635) (lf 125358554169402) (lf 16040468655))) (node (node (lf 10403094675) (lf 106115691405487) (lf 16577781943) (lf 136355549003888)) (node (lf 88521223348365) (lf 1646729) (lf 1008908580441292858) (lf 114359276732496)) (node (lf 15503581351) (lf 1827015) (lf 136353670332460) (lf 1071965573703647264)) (node (lf 132504104607889) (lf 127008828350631) (lf 136354744238144) (lf 132504104607889))))) (node (node (node (node (lf 1597573) (lf 12148170899) (lf 16712081639) (lf 136352327778368)) (node (lf 12013756563) (lf 864796144299262110) (lf 2056379) (lf 16845553800)) (node (lf 87971467526284) (lf 120410282221763) (lf 116561923891276) (lf 104465953783870)) (node (lf 11208532105) (lf 16577716423) (lf 136350985437228) (lf 7010555471708161441828))) (node (node (lf 13221666949) (lf 101717107957911) (lf 16175177957) (lf 1117015866581188684)) (node (lf 117110136283269) (lf 1153027620231119024) (lf 3482023) (lf 114358605185036)) (node (lf 123705863954589) (lf 130305886822541) (lf 1026926278357811224) (lf 891797398010150924)) (node (lf 1515657) (lf 190221820584010) (lf 131956697628784) (lf 1071961177267748926))) (node (node (lf 6346382602072256233604) (lf 12416639129) (lf 131407076245678) (lf 136354878619750)) (node (lf 88520954929289) (lf 117111747289283) (lf 3514795) (lf 16845947046)) (node (lf 11476967587) (lf 53331750395977) (lf 7084387479601361141788) (lf 108864000327692)) (node (lf 95119232770189) (lf 193520556818512) (lf 136351656525878) (lf 95119232770189))) (node (node (lf 9731940489) (lf 1126004372998078634) (lf 2023603) (lf 1080987064327864416)) (node (lf 120407060603027) (lf 127007083520195) (lf 3408255) (lf 130854635290686)) (node (lf 11611185285) (lf 14295916739) (lf 7084369473998944649260) (lf 891800697484607514)) (node (lf 16040583343) (lf 15906676963) (lf 136354744188986) (lf 16040583343)))) (node (node (node (lf 1335443) (lf 12550824099) (lf 16712081637) (lf 1026943873765343304)) (node (lf 99516339626131) (lf 175926223028272) (lf 17181917420) (lf 138000118906922)) (node (lf 14966595743) (lf 981896882577490058) (lf 14630600794) (lf 114361558433872)) (node (lf 1450151) (lf 1745097) (lf 136351925567546) (lf 101166479622186))) (node (node (lf 1155211) (lf 100617327796375) (lf 15906676909) (lf 136353133084748)) (node (lf 7822230218758660702340) (lf 13356277955) (lf 3391803) (lf 16845947030)) (node (lf 106113677893777) (lf 1062962225558880396) (lf 1117015863091527704) (lf 7674566187574735667212)) (node (lf 102816082665643) (lf 1126021967331868826) (lf 16644472938) (lf 999913478834339920))) (node (node (lf 7527046286980775231620) (lf 12416622745) (lf 202317723467824) (lf 14228111466)) (node (lf 12416393367) (lf 125908377215173) (lf 3457387) (lf 104465013653546)) (node (lf 12013854883) (lf 123709085573325) (lf 1116998271173656604) (lf 7674755338759085572108)) (node (lf 1062946280693907620) (lf 193520556703776) (lf 8265006138411358617658) (lf 1062946280693907620))) (node (node (lf 10805715081) (lf 9224227823600260169882) (lf 1859795) (lf 136355549839472)) (node (lf 8043618172539877081226) (lf 1035941177416278210) (lf 837764098019508268) (lf 101164466110476)) (node (lf 99517413499013) (lf 1728659) (lf 8043618180232095678508) (lf 7674755346455666966554)) (node (lf 12953460911) (lf 1062975421309026468) (lf 136351925125178) (lf 12953460911)))) (node (node (node (lf 9463472261) (lf 99517816152213) (lf 16712081609) (lf 8855473093253559795784)) (node (lf 99516339658901) (lf 106115691389089) (lf 210015244501054) (lf 138002266390602)) (node (lf 12819095703) (lf 44535388921869) (lf 136355549110384) (lf 936853185225162814)) (node (lf 11879620745) (lf 2040033) (lf 136353133527116) (lf 828759099868315690))) (node (node (lf 1155085) (lf 9076653869361651925158) (lf 69826572574827) (lf 136354475966560)) (node (lf 12282175639) (lf 13624729795) (lf 3522881) (lf 138001058578458)) (node (lf 123708011454617) (lf 14966989007) (lf 1117024659184680984) (lf 8781388846397831544844)) (node (lf 837765199746654346) (lf 69825498701915) (lf 1116994974383554614) (lf 837765199746654346))) (node (node (lf 1695889) (lf 136902151184537) (lf 132507191877809) (lf 136354744451162)) (node (lf 10805780617) (lf 125907840311429) (lf 3482023) (lf 1130534359763107882)) (node (lf 8338730055520019054755) (lf 132506252353681) (lf 1117015863359963164) (lf 7674539170375017906196)) (node (lf 11879702699) (lf 141302345375905) (lf 8855301948771138011194) (lf 11879702699))) (node (node (lf 14027071633) (lf 69823350956087) (lf 2040055) (lf 136354877915238)) (node (lf 18143888187405) (lf 1646789) (lf 116560447496246) (lf 101165002981396)) (node (lf 8412526040113556504708) (lf 117112082825364) (lf 1117002670293975084) (lf 936849888300892192)) (node (lf 132504104607917) (lf 16040911047) (lf 136353670496320) (lf 132504104607917)))) (node (node (node (lf 10000375941) (lf 828761849185206420) (lf 1117024664420122824) (lf 1117024662405906504)) (node (lf 117110136316053) (lf 141300197744801) (lf 17248952545) (lf 81373255860236)) (node (lf 53328528777241) (lf 112713566560397) (lf 1116987275788779544) (lf 936859782294929482)) (node (lf 1351817) (lf 2039961) (lf 136354073051226) (lf 8781505956480817807402))) (node (node (lf 112710479126669) (lf 12416639157) (lf 131957436235950) (lf 16644866260)) (node (lf 1253401) (lf 15235375299) (lf 3473755) (lf 1130514567882424352)) (node (lf 8265006124671624773784) (lf 14966972615) (lf 6863008536317934354460) (lf 7010555458514021908492)) (node (lf 26941055131661) (lf 14967070927) (lf 136353670414390) (lf 26941055131661))) (node (node (lf 1433759) (lf 172627285327898) (lf 141303419117745) (lf 125359358984288)) (node (lf 155037179543579) (lf 8412634141899923931268) (lf 3187075) (lf 13960151120)) (node (lf 15369281699) (lf 8855446076609906933904) (lf 1117024659453116444) (lf 855785094202769428)) (node (lf 11745452199) (lf 15369789603) (lf 136353670447162) (lf 11745452199))) (node (node (lf 12013707411) (lf 106115691405471) (lf 2023607) (lf 2056328)) (node (lf 720662262378037388) (lf 1663051) (lf 12483117114) (lf 101165405634586)) (node (lf 15503646887) (lf 1826967) (lf 1026943871886295084) (lf 7674755349754201849888)) (node (lf 8855301943827497320592) (lf 135805189808295) (lf 125357211500608) (lf 8855301943827497320592))))))
set_option maxRecDepth 524288 in
private def p15077 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x115626e84ba87f312e425b43d5898e13121e2c4d7099d0ece01984e4809f00bc027404b805e012a185c03506150c3e01a830e837700cc0dd41b3806606ca0dac033036906de01981b6876300cc3e041b9806606e2134c48704d10ebe24283ae875b12141d842f9890a0eca17ac485075901260178048808f00bc023404d805e0132137c48704dd09ae243826a84cf121c13340ed806203b2075c03101d5064617f8190851b007417c425b885a123a060c10b018213c2115c4a5091d079621881ce83bb128c3df41c5821e0f4c09e41a187860dac1d94191834a06160c28692831b12ac26f84ac830b03bc11581a10d0d03be0c280ef0d5a069c33f41858d02061434481910d6d061634086c90d0206540c6825b0316071434084e103ba079414681850d250a3634884850916121c34681cf0add07960f282f483bb1a4434b84850912122c34e845707aa11842e7418d8d061a020c5c681031a062a0ecc10b00c9062e0c58692838b17ac24481c505561a04270848703b21a5c36c86bf0da21784146825b002e019c2ed85d50aa6079437584370876175c20485d283b31a040e28489055606542708691092207941fc41c58d020f1434081dd038a1a040c684e1090e1a74347842104b613fa0e2c68103b207141a18454838b1a040e283c5831a1a520e2c681038a07760c68696838b1a040ee818d0389077634084e103ba0634347825b078917ae36386dc8b9f121c347869904b610842f545cd867e100222bc68f05ea115c34d456f837a15ba1fcc4870d3a1a3c345842104b60fe22a9c485090e17342ed86970dd20edc2a985ce8bc31b4436c848b090e1a92248c485090e1a3c348868b05ea096c248455387320e5401641c58d3a0bd434d868b08ae1a3c0e281030aa61a121e2c48907b2121424382f50d361a6434583c50bc1151e03c833500c914fe29f82770a8d077619c81dc8bc7136c25c84b70525124614685cc88af1214243825b0922178a0eec1dd08ad154e0798552861b00d418646d7890a0c4601a831087f30a342ea41e5868607941fc41c583ae0712341c4e10d051a9635281d1037e1b5a3e3c375018a0e822a9c48509220e942a946db85920fba36bc28d04b615b21fcc3f9088d0a5601986d6845708ac14a46cd828e07420e2c02f090e07140db445588aa110a270c033090e1b32257c4e703971384257419b805e01ac0e5819a8d9b05340ef81ba8d97032c1c5445788ae110a14ac487052a0a0a25ec4e109791b260c986dc8d8f069c34a45eb889217aa362c11704751ace089828a81df044407746b183ce076c06346af80d21ac217ac7c70d11054617a815103d2031c0f386c706820fdc22346ab86860f0a0a8c1e9018e079c244848702a20ab4086828b02fe08c422383410d5d0546243828302fe0542287c07d0ff10e2602980590fdd0bd61c481e705ea0184223840908850bd624382f4871307a4063c229018e1aaa17ac287048a0a2a0e3c0610515034600c80d08337008402340c784521b340cd86c5090e00cc0f081b7038e0bd436d811709161224243801700ce067c0d3802d039e031c0f087ea8337045c366838901de08a435986cb033608a436686c9084212141d2850e8dcb04cc15646c9890a1f7436441c7890e00cc0f081b7038e1b6a366c2290d8d0c76199831c838f00bc08b848703c206dc14581c7045606a218ec02f090a0c72077c03101dd0a1601a833300c908a60f18487050a0a2c11482310d591ac601780fd0fdd0a1608b81930d59066e2458487050a1ac4017819b0d9a078c37281cf029a06ea372c6cd0dca121c14a82290505066e34e819b0dc91ac614286db03b6121c3e68287022e1ac23e6c2850fe61b6e245848703a2075401981e10daf051c0dd4285850a1b92361c489090e0a0c14581db05590a1624382850db60a54141822b0d610a163e686d7050a06f4361819b0d391fe608987e689e301ec05e4285890a0a1427847f3852a1b923e6c4870d7700cc3f942858d621aec24387cd050a0a2a3e6c1e30d990c7618e830c8ddb00d43e646bb890a11ac2318119022e044c37686bb074a1bac3fbc7dd07151fd627384cb89c2132a077c487090a03ba3f9c1e1036d03be04180ee8fe3066415647ef803e011a3f6c05505151356274844d094f129c26a47eb855a0a1a3f4c16d0fb51f9e24384850fcb00c4077428584561b92141c28500be0a0a0a8c48703ce111c0308286829f053c0a884748fc702dc11d403f807e0cc23e7c201043912d63e780148953131425484b50521094e04b820304a6087204cc099020107f6243826904d6083c0da41f183fa07c4032445188a2123a3f0c00f00220f92272c1df0369138e21682d306510d86249844b09c61394268435986b2015c1b047df84d209b4019814703c206d23eec03506760adc18847db8492086a136c48704d91f66029805707851f5e02b806102791f5623d82ee81a301bc068802c8fa7080c10d47d180ba00523e7c149029611d23e6c33d06210f2e1db83ca85f301bc06b82f900591f2e06983a0828701ec055413f8286014c09f47c9866e0d7a1ebc3d7091d1f1e34b83a50d351f16251848e87ab043c1ea833707851f0e0ba816300291f060a681b28f7f10c424747bd89ca138a1b4c36706d200523ddc27304b91ee60a681df03011ede1a4834d0c4d) (q (ReplayFast.packedGroup 6 0x20fc2d0484180ee0d7a41fc59f097e16ca325c7210621149e0f985268c87192c21c86428c2f10dc21d86168cc310dc21d86608c8b10dc21d8644907b0054108883b86de11d241cc36f01721afa41bc4a103ee0674153483580be0502324c4350c9120ce13a85e6828f051c1f7461b83e6075230ac6150c350f161e284e909290b5e16b817307dd1d9621c84948d5307dc3b24295852a0752293c16903a9077e08f8526829b05340ef81ba895f12bc24a44c788ee129217dc16b098d095e12b82fa8d471aa4351443f822a10fa24bc277092d1ade12486b68a0f025c28343b183be0ec2418c40908360bba417c0e9075920b602a8057036a004c185482b82660f62414c0e9103d209e1048236904b080c13448238686208608c83c28c33185430c84350c39185621c84370c29175e03385d6903f0d941d7481d822a02c240bc3e300291d962508460876705341d9443f867a1d9211ac49f0e3d08be01a8235045e053c23a82bf002905160a28180887b10f4031843e8fa3008c023429383d60a4a3dec46f06ed1e5639683a08f27114c247413b852e04ea3c7c2a1091d0fc621c83f08f0f10e43b9c27709291dae239876788ce0e2a38fc42b091d1bd638f83190de91cb61b183768e4f128428540f781ee1d9c07a872c81ef03dc07887268d8f0d8c363476587560f0a3acc431008a0cc23a9c42f091d1d0e14786eb87f213aa0c6c42f02e2037e375821a807703d41d2803b031a037a39fc01700ce00b239cc7d105dd1cce1a082ee888f015c02a844681bf03d406f472186da0afc23a46b580fe001410280a8860b0c142ea4511808a10c4196413182620f62286c03d0205142e243848e8a130d8c23f84748a0f09043e7450186d60bd43e0838a897f12fc1d344fd8206040400f804a89f7081c0498220874f0edc1d344f9886201140e8429184ee0a4227bc78f0f2610843ca44ef89de037227ac02f006610bc0b881d289df00bc01981f309db05940e6435382ca088a06ec0dd0a0603740648397083213bc28084fd00ba014420e84fb06be0d3401780330e961e6c0df81c10f4206643c540dd81ba0e5c06e828109ee032402e805b00b200cc27984ed09ea0d4c28b828b0a32110c390851489eb142401c84f5035a145227ac02f00661ce206ec4f90a0e145412b851109e600bc01881ad0d6a037427684f5014a0412283c4f90a1914160e1873889f30e4428580c907360e4417d805d00a20d6c2828507068e1b7a207c34908950bee01a802f081e0bec17b832a881f01740288035005e0034000840f05c20cac197845906bd103e02e8051006a00bc216840f103513de27c839109ed04de09b82ac8e4b1ef424a472184f21ffa35cc40903010956213848e81930954064435388520d4a140c02f00620a02354c1c1037a1cfa351c733037e1e1a1a9c035005e0d4c19642818266040a12bc03500620d9417c40c9849213d2061c0c900b6016440b87430516002402c80bd01860e7c276802f00621c943b580c10ee5030e12b80c309d903263a188170012016405e805b05020e7c276802f00621a8c35c850d09ea03d404f86a88187032406187208e871d4c0048059017a0e7c3a146b5806600c435a44b18856074212fc1ad04be10941e284b08e8713e413c85188e570f6c23a4725805e00c43a14721805e00c439287210eb203d439547258e4a1d9240dc35f0659206601a803106d60be240bc02f006220540608104902b00bc01881028ebf00bc01881048ea7002402c80bd073e140a394c0f701e21ca2392c75301ee1c92390c0f101e61c823a1c76b0e8603d43af47738e8603cc3b9415582a6055423a481388ea055413642f3855e0bca125c24b1023026c111480f80ea043c032480b803600b21c3c36d070e0aec23a413b90160964407810d02760a0c0ce822101f21f34136480f84060a0a405c10d1015203601280ae90170e5c0a0480980aa0502403c0290029201603780d70059200e1f0847d08e9200602b805508851f0619d87c0897f12fc1e2843708451ffe0d684370f3d1ff613d820904cd1fee02281068ff3076c14547f3869a0d823f7c09704391fae0b2821a8fbf127424740b180fa03aa056c0b1000602b23e6c1e105111f0615b82ee8937121424742e38936123a16dc2db000e0b8a16ec023063e0ac416e46eb88e20fba374c20304d91b661b283768da305c411046c984060882363c2d306ed1afe23f838a847311fc11c46b782da088a359c49f091d1ab616983ee8d4b11fc05b82388d3b04cc154469b894207ec156468f8942123a346c0a306ed1a2e1ef83dd00291a261b282f48d0b03a4341c36b075d04c6098812700c91a0605282208cff051c0da45eb83e60a9a131c1e104c61aca2f0c02f00d201922edc0230091175e00b80488bab0efc2e9c36b05e9173e088808301d50ee61b583b905e915be03e810901f203aa2a9c045020513fe15d82b908e90a8e151848e89cb0cd417744e18402086a179c2f305dd117e08b806488b7117c22d848e89bf0a1c144820904d91376214848e89af02ac058807f0435133e15982e080770c6c01d445d88ba116424742998532123a264c01305bd131e047815d0029131608b84f089770abc17044b980ee04f225bc3f905210ace15a82b308e912b603b835a895711fc11b4491890e1f7a22bc4dd0991) (ReplayFast.packedGroup 6 0x184221487b84ea21ea448c02f006a0cba445c7c109ca0ca2442c0b90475199e1ad86668b2700c4017805100b2164a41fc4730471137e018803300b2016c26f883e9103019c0254805900a041a43cc1330d35217e08c828690930bd417c85d5022a0192044c20f0111176616c85d881130da40448014906b015441a483b82121f922e5c5cb0c0d20be1b682c0905b08242f1462588fe18922ddc1750b751a4618083c482a30544348481985a60cc240bc2cb06ce0dda3cbc47b10751e06018803304d914163cb85050f011ff601a87fc90270464134456584ee09d42b24809812e05021d6c1a10759075e0eb81b284bf10ec12f463780a618da088c2030439020e08880830179200e08987e48ffb0ac400a47f183ee07523f1c1e103751b5e34285628bdf1b5c077433f867e0bba2e5c5ef04e6172a3e1c3070651038e44a82f88197038c1d74089812203940448101019622422ddc7c30cc21f8a2d5c5ab0b751f8e047821c8e870abc330472580aa014c14346858b1e06b42d7466788fe20ea331c08f0029198610282070029176616585d886b7082c1ad4227844e11d2059c0b301b202d43f24631870a0dec23a40b3816603621adc20d00290cde19b835a8bb3029431845958b2a221a2ddc5d904f216ea319c347079d18c627d8221040a00522fac0a504450dbe23f836f041a11d22f1c47f0fc516de04b82228b5709dc13a85b68b4f01fc040847480af015c03081408b4704341434595821e04022c9c14101fd14ae0cc821a8a170154029828882f305e411d44db871a010a25ec2490d350ea61df821a874f062411d4355849a0aa21a7c277096e1dca166c355069e0192021c2cd074e010c32e43a7859a010c2d48043059a080c1d380a504421244074865701b6087433883a9049217f21d4c3a9047e17021d4c3b7092e139c25e83a889b318cc42444d188f611d4260c3e1102d105e1638376880f09141e5c4a110bd0efe0ae816b00290e9e02182cd0c7d0b8e214833085bb0db4401404380860b341c8863484a71c9426840af83d61d0a04ac6610cc6199a021c2cd0086136424e8203049a0b7410d821d01f21fc2021c2cd0086025417180af0b5616542d283b70602220424985a3080e169a057c3bf05c6094c1c886230c8202bc31d863d0a560c0420b8123074e182c25e834709820f2a171c3910c6102561668487012a0b8c1c8863c85c70b8c16684d98722166a1dfc3910be90b8e1668253072217d4057c57b0c8214ac31d81eb024610dc22684db07f20a4a04ac42905c5010e074804308ee1a141b583bf05f2136418582030422001c3fe8391073e02ba021c0e908ee2064342836b07820be418384d90412083c0218899012a202408144d9890e204c4354095812a010c08244838bc6113a201c433091d0b76101824d09b10b3644f840301d2222c2c9820309221f4c16e850b085a0fbc24182cc85bb100c10180e90922209413681e10fa621ac4168685112e21e414442cd859a03a416e482d81d2121c13f829709fa015c41681a1105d12ce25384b28c6f01841ad43c787aa0f1a319c33d0619100e209889304061fa4201462586da11d2201c413110a104c2c986370b26104c32a86330c9a100c180862488070edc25f84930c8e100c32844d98922086a1eac3d509b122961a583470c19228e3fe88a1804604123e6c26d0f9a09a2331c4350cc5227e2098892913b1234156489b86760be244cc28903f9225e1b5847f1105225619e830a904f06ac21247fd82020414034804a87671ff41d9827b104d224e2c9859c911711c41ef886a85bb0dac17c82dd020a1f2c08148858a1621fe20884a490f3016443c481b805e00d4028805d103520fe018888e9053083c13345a180ee00fa0afc3df02be0fba2c9c3910b260b6416585a1040602943af822102c6222a2d0c5930b420d9441480e905f20cf444245a18b260b4c41f859305a6100c2d085970b5e16cc2cf85ad076e21fa3f9c4350849164e3f9836510520ddc1da80a507220e3c20885a10b62164c1a685af0b660d8621b83608fe70e44208836306ee02941c788930b6216bc2cf85b30b260edc21b87f291270d8c1bb80a50b4122464438269021a040241fc5af0b3e165c180883e911f09a41358033041d2236018803304d52056028805902822052445c20f11130054072886a841f083c108801490931f7418688490715221e080810500d20502426c84d065d221616982b10615220e243820f07be11d2440c301097d209e23f882690ff0c04249487d887a1ec243dc743092921e602f811903f9142e216850a90ef07ac226487585620c3a439c0bd071521c620c886890df007c035804690db0b54198486b84da09a40f081b490ab10a442a4869882216a2433c47b08e921960148423804a0dda1e2c43b078a108a431c4190b39051e0a381b48d5310ac35447f58512099a249c4230fea124a0a3c3df028d124e21d849290c306d4133485f83f60a9a42ec47d04751cae23d872a884710ec211485b8042012242cc1e9039d215e15f83e490ab127c285433b856e0cec18544b7896e13aa429c169039d2146199835e8a5b048408e852c909f0e442d4484d86220ccc19841df83be1532425c06105111a3616a868c9093018405e4847801e00440dd806306212116089828690870db400a483f8b62))) (q (ReplayFast.packedGroup 6 0x1a2a272c4e506550e1e3f0836e867f0e1c19f48fd82aa073a203c27b080d23ee1b1838a86d7207c19e881c81970dac065481d86ca207247cc48506ca11d247bc0a70126005247ac24503f20a92474c0910029087e0b5821e90cf092408882030fb605740b587a9090e210c43384d111d2024c04588f090cf210c43348f386da134226ac13909a923c610187db049223be0b58491022223ae03e80aa8f57010416f47a9840609243f54749821a1fb409e474584920d4a09bc4a3026d1bd60aa81b88d4300e435046f38e3e010a18dc36309a10c6611681a8862f06740e6431586320c6c18b83150e890c6e3d4831b0e911bc637886f5062a0c6c37943198e961eb418c87aa8e371c6c082480390060aaa471c0a50221231e101883c910f221c16f48a180e200b2085c08302150c9605285448263016402f8061022604344508131064a040a461c8eb0441228603088b50261220e21887de896710c402281d28423084410180a88953022c1d44293852612cc43b43cf89520f3a38dc83b020d1c4621683308cc7028433146f18e361bc2386c17103a91c2621687c48dcb128c37246ef814a220c340403b8dee1bfc37787090e1a00ec388468f88521a3a441c47306ed20f60b286808f7710bc3dd4833808a20ca3aec0a506ee11cc10e450d825e1432398c02711411cbe0c488c68d77018c145469f890e220c41e40f38cb606b42f240f181e203d4079875c81e31a7c078872e8ccf06f4398428780b21ba414346258c4a199a25fc65d0ce219bc33684bf0cad0d5e1ab846087630ec435d82368a97044c130808684e7014c030835e82cf059c139854a909b006446147d1822e02f22a8c19f0445112e03c835e85c3112c1704545847e1f3a25bc4b70ec90ca619687d1065115060228431109914fe0b485d085df0bbc1c5433982aa073213ac33906bd002600480a882cf09cc29f415b82b6059c00a427384e6154413c854084e709d413985448b9f063c0a681cc844b0894141456d86fe173c341456b8ad615b2446c46708da11cc2dc41fd911a07f245bc307116d238625088e2919b10c424d48ad849e2332429c1f71159137e00684de8fe310ac3f8484981f22382376c36b1091137e00084de896b0abc15c8376863f009425a402380460ac418f82de853b0a7424743ab87561bb22d7c33b0d11125e09084968b4b169420985ae8ceb0d0c22143db87b61ab2339c42f03e6214a225c44b0cea10ec33c444b886e10e433942e18cee19f421a867a8463045c11884f081970f04065425384a6112a0a0c02705c101d603a814091db06a438ec1e30301138608982888487090c27044998902123a1eac43909310f2622683d5079113560fc82ac8933135424c4355893a0d5238dc71d062e1c6a01bc037037e1412475c005001e02aa474c0a1011e1302473c027099d210e040884291cb09443f548e38856126a3bfc68b02e217423b7c07d01d91d3e3bf876f01e61d3a470c07d021203b246fc01f0091120e1a4848291bb004c0dc48db849e16da46cc2bf061d1ace21486b291af028436448d58cc2088216ac2d506ed090645480250479087e10082410136087a352c20104821a922f1c2010482178a41fc165117920ce21881d4900f004400380a88d7f16242c0834b0af11ac624682a68d3b20fc35f45ff89461a722f4c4870d620a1a2e8c42f07dd09760d6825c82df05bc05382208b8700541b4841688a71234228c329065e01b402343f7863e21d21aec45308a107761ae81dd06bd0dee13182a4844f0fdc22040cf819e02f41bd8385044d0ffe13481ba87fb0ff41ff84748b7305540dd41d980ea07622dac2b3100d0f4e1e9838a8aeb086c3e78025015515c641985fc8adb170c2ff82730bd115ae2b585b904f217422b5c27704ea16d22b3c38106f211d22b2c5650ace15b413c85748acb15942b582730ae1172e2d585ca81d709b40898266810f021c075489186c6219a3aac0a50ebd1c8e04b875e8bd710b416988908a4f10bc29340c980b6016414580c8892f1d5424b43ad890a017402c803500620eb2277c6e909dd12c60178033096103de07b8722819303242f548d3835a1412170c37505c117ae0178033111a03740f985eb091a0742374c03300621ba2468c7c109ca0cb2467c0130022084a466c1650b6d1ef616987bd0d5922de008837105f222dc17a406b83a601ac02448cb82ca073a464c06f1015231e200841e918b06040d4485984920f2a3ddc2730f760a3c0d588589187169c00a481d85f2207417a48c1836209b2264c0050991220600f804e905301bc09e46678cce0052409c1151025002e009800b000a20a200bc017110117be2f782b101dd097613c825c917f10dc21248bd847e13823adc30705811d5637582908e471c8c3ad80f30ea9086610c82ac9177079c22148b9801e02a20d9c155036522d6029806106b9000e00188b4916f045407548b580220b7a443c0130022084c159410b910e042c08048b3854e22c624681ce915f1cfc0d448ad8856073a04fc09f044500a601481769157198400a808b0439225605287ce875f11bc1d782f9057e225211ec23d0f9d22a611e84e08ffb00a43fe472788561c9a453c10901d50a7e14f848e913f10bc3de83ee9057128c41542d788620b5a356c42d0d5922660628082912f081c10e489380be) (q (ReplayFast.packedGroup 6 0x21c069824906c60e4c0fc81ef09de066420f87d30446086c36880a708ce11c4330882f061e0c242b68065078223ea0f0c08701a609240f084ef05d60f8c0f78199031e089c111821b121e026c1d043e387c62244103820511dd0786124870a810f034c04381e10483090435b841e84830904200c16d083d0906124821b0352081438e87cb05490786277808704920784111821d02d609020f0c4ef03c2009410b815d05a3210c268808b0741078623d8249043606a4239817d07f61f2c15283a1018a0e2c08c8608810f034c124839303c2044435b82d1010e107a168c7d7038e0a92043c22302d613bc0ae8189043a081c23884670222088c1c9890f0e5a1ff404382d1054a227c22142d18cc2081c3e8861083c30e4c069824903c2081410b81a905a20ebe38e861703010b4606981e10492029c27782418cc208f6175870a83c3024c05384ef0fd20c6c20f40d38832034a0d0c1c70fae0d52069c1fb01a505163e5821d08e6119c365413588f613042004113921a1d0a069c249028a034c4548201016e116a069c4a104920ab40a28393054e043411e828b038e079c2568461084e0b6c1248145047a128415682a7026a071c256810d05160784168804d0226034c12081a10075090619d870a847b128415680d3022105162508249054e0ab4086889f0fae04f42f084ad00a20e840a2823d0482080413d850906ea15bc049868b075e23643788628828b128412482ad113e0a9c0868145051500ee01d86de828b092425082ad0742227c10181110fa60094488871f028a1244424837d0e09116e23f83a687a3030444b80bc863b12143ee846308d60f4418e838b0106040a0f8c45b03e220aa1bec37d0b5d0c3e26c8011061d07c61de83bb03e11d563cb88f300291846233890f05d6208c47d445991921162304c8a90fa60a2a098c119026116ee3aa80a50b750d2e30f860906961842476c90d006a0ac42ee462b8612019218ac3150c5523a637480dc8c2f227c15246158c2e18522eec6610bb912e624e840b0fc10936126849d05591166068822287af11641eb84b891ab086c10287e090e710bc43947ed8fda0a92465c331061922d60088007015522be26b8222913f015444f47ed838e09cc3f6835e913f017c09e488d885a0b2406f444b83b622d41454335866a112a439c22301361f4c16b870d039e012402a85b88c33079c48446178c32185a3f0c8ed054d020605584d7040e02043f0819908ea219e0a882a690831d2415343c7869a0f1a40bc80b005a029c11144d5894613523fac43704a51ef61ba85bb858e16ea210c7b10f5a10843cd47b985a60d62334c47105810f8e23883e107c6177647b821c8af717740d6857a8c4314e4334811f0ac1185e30b86208afb06b42be47a9868e18b23bfc44b10820ab20e3c063038d0f1e1e3844e8287086c10e802502851aee35d835e8da30fb447c821a8c3b1f5c420418d831a0dd43684171831a05c40a6c14d0445185630a861c81c71a2c1ad8508813b0d9407182b105f102362f587bd0d5a023404e868a85af0b5c27a8171031a086c04d877e8db700cc01781d285af05c4218822105ae11c436d42d782e213d411088d508e20b5a207c437081d1b4627a817102de1b4440b82d90cc11dfe16486608b7716ec10e40e386ca038c40f46f385061b722a6c75d0eaa0b2c2a645f98f7a1ab42ecc0a301221a2a296c40502d210bc20a852c8b9f07d4215852c87ff1ee40d4426f87fe09ba2aac42f02d2174444f815f07ba028c474416382da058a296c1cf03aa1ee4457451b8d5a17ac48187bc82df13ec2aa85d108e205ba0efc51b0a5a077c2fc45bb88e621ca254c20309510b163aa82c4882f1ba44334367890e1bca1abc49f06ad058e2e7875502c50d061b38416844f0d041134575840215d201bc1e9006d155627a877e8a9b16ec485451b8a9a146c0918554829b009c26b40698f5207cc124835302ca10340a684d704920d4c05387a903e6223403445cf8eaa1762148c11d05210dae07587f486d31b2437480a7090e080c1b4414d803e00642e781a880d307cc3a2824902ca17d4053836b0b9e05340248069113a232a487c47b08e2243c330491383aa24040e944b3896620cc480c1ed037522360b281e5029a0daa276c473042a24021b5c7eb02ca06a439f802d09da015444640b1903a0c2c03080b106d5244637482030222024c18d428780b60a1a487c2eb080111f6100847d047e05fc11d80b905ba0efa486c16b004e088a480c41710e523be47b83bf0445239e10184cf11ce05ac3644873840a23dc16a86608eb723bc3e94175849e19840ba41578356055a377c4a509350dc6449867510e50b9e1f082e705860dc43ad41759156003c1d44163814a1bbc1bb817502c5214e1f0882e8953093c2548110849705ac12542d18856240442942c584920b12089c54b022602c410e42c5814a1d7410e82d1058a198233fc90b02d6057433f490b8436088c05086608cff198c330821c89c3080c3e9867f09c2124233fc2030fa619fc13348c3840a230a1b4c4fb0635058e0b1836891b705b446d48f98596081447b42f5840605bc18d408786c60bd417c88f90782021a484c8930515241e1df86c88b4f169c055490582da22f2386c42f0e19240e1ee83df11ed09d640082749203216c0e848ff85b2) (ReplayFast.packedGroup 6 0xe34140867f09aa00441b68065017a0eec174882b07160b34142846505b620ba010c249004211b410d84890332219a010c4ef004200ec45680210076092433f816503e6004c2fa80868043008420980210d6e00ec12480210a9a025c1d04021804200ec0218419049200ec026802109420ab4096804b074212843ae84dd1146102406d86710cda160c335825f0bcd012e124803b09420ab409680a50741008601d804300760924010821d01420294047821b009a23a4025849d08ee093415384cf024a04bc07e86bb0fbe0bec040c721065610ca025c41f11e619fa010c04d11d200ec1248203010204b404b85b701b20a9408380b506fe0084080828b0cc202cc02a85d3060e012a040c0810406013401d82490742127412682a7024a04bc1e886bb0c1618d431e834d0ec1021e25c83a081030814101820708ce0134474803b049202943ae88ed0b76044c451808311f60ed408a87e50baa0924474803b0eba044c1c886130bea11c4233872f00760e44124875d0b7622ec152811b0cba020426184a70cde18a4338840f0cd9020631983cd0f6e18b2026c19903f6092401d821b11d217d42db87d312160e8410281d703d2102c0f7804d05d2111430580810afe03cc32d80950f39020631e834d089e134c22a82f0809b092401d821b08ce17d42db87d304460e84205847303d2013408d80c107160ed404086150c1e0f2430640818c7a0f1c2de85e50cb2197c13c83d4809b0d54262838b0232021a01dc249009a128c01d886700760924236852a807700ec454847f049208040268081074e04dc100838d0285020601d804d04920e341cc847f040222a40a18183047500ee124804d029a04dc25182ad02560f4406e80d3028a05b40b2815d02d600ec10e884301be02041c688f08103013412484a3054e071c0268249026e128c1c680ab010200443ea870a80770924026814d028a05ac25182ad02720374359885b026e04ac1e880d3054e11cc23382170a9619841e982af06760f5c0e2803a829b07ec06ec0dd02ca037402684a3049223a40a68137055a04ac1e88175043a11cc233820707a60e5c0b683bf05d6107a0bac04d029a23a406e8025049204dc25182ad02560f441cb816d02ba210c20f80df88f6037a0a6c19901bb0134124814503e603720a2c4ef0436119c239822309460ab446a80c101bf05f41e940dd8492013406e829b071a07bc3e984a301be1c2422583d9077a182206fc04d072e18fa06ec1ef0492088c3e9821b040a075c02684d509de081c233847309460aa4060812b07a6019417687c105d21ccc0c088ef09ee01341cb864c809b0924349804c818b121424580ef0bde232a034c0ef0d2e06440a8404d849201a41cf847707220134454820101bd01360348419049201a423b849d07220e7c02680c501ba095c466830511e215b428083c1010e227c4078840810f021c12640dd80d2104c1248069093a0e4423b839f009a220c06e814d11ce0664420824c81bb0924034804d07220e7c47884ef08ee12741cf81a10efe051444f8749054e07e40cc880f03b204f4111821b071203720a2c4ef08ee09341aa81ef03f206643fc845f0446086c1c4811901bb11cc3fb832a818b102c034c04d0d1e03140348905083d0316062806980d21a3c02640d38dd212c406e406980d205d4120804d01a6051412482eb0336088c10e8207077d066e0a28175049205f60be8025042e05741fa875482fb0fec0d44175828a01a40268249066a06cc0ba8223043a066c103811306560adc1df4175809a01a40a28335036605d40be41b3800200bc01a86e901ba0cac27a84ba82fb1f040f781f310de05f40b6816b09760cac139854682fb1f04124821b0366044c2724175849214ac0a282eb00d2198412583a0828b01340348175094210a424d8249097a216408687cb02220e840a281c7078505d603484ef02fa01341d0824b02ea10040d9c249111a107a0bec40900d20134124817d02ba05ac0d9821d08e2198420b8165080a11ec0cc872f03c209d430c88010d620ca20f0c417116e101417f84be8367085c168417d882e11ec1248223043611cc10387cb0742026c23081e103520a940be81b283c307bc0c786750269034e37481e101b901a6034804d0d1e0d8c1c9824909de1ef41c087950126089c069831f042e13fa113c2eb07c50786218881a80d30134347806902531004069c51b083d01a61c9804d049213bc3de87950126029c3478363082e134410b806901a6063c0be847b025218743f64129825208c447d81b382320a2a094c2a50d621abc19840d388f613bc1b18393035204d40f78370809b092402688a9040211fc069839f0722037e0a183a681a701340698905018a107a02cc05100b204f2062c9051152144c23e40878ff20d52026c0870492013424e8391073e06640b2824d054e23c43a44087849201340698391073e230c20984b903e610cc3ef404d81a6021c0f481ef03f20784062804d033213bc124822304360814089841f01be12341d0809b11560ba40328129055209c432a82e1092a13a4253844d0ca10136043819906c6078406287c1010e07cc0fc804d03de13bc069835904921f4c10d84670226089c0d9831505c210843c6879d0e9a070435f40c588b6021c0cc82490742088c06286fa88c303141c5445b83c2)))) (q (q (ReplayFast.packedGroup 6 0x19fa025c04d0506012c06680ef012e10a43c94097813e013414180cd01de00ac02584a5091e096c21e85cb01ee16ec19383230ca203fc3f780970b6e081c3af871b0cfe0b9c309819f0cba0d3438b40ff8056012c2dd804d102a19fc16183a081ef00ac07b87ef012e11cc238875f058219fa07bc02b009a2054429867e819b012c06684190056012c06680f70fde11b41ae40f78056012c01a867f05621d7406680d788360e82066c02b009a00d433f8307002210f4400889301ae102c02682830b961294066848e81af1f94190810310121c6a066c46d0d2a067c10d404b8096106404f804b8056012c07b85b680970134025802b102a19fc06687eb02ca11cc23885f505820bdc1d040cd809a0a0c02580ef06ba10f4206804d094a0a0c02580ef00560e840b1840280970134015804b0fde119c04b88ad11b600d433f82bd050615ac38a801701ae033407f843f071503de0cf870a8097012c20d840d0879012e01580350cfe0ac43ae83a10096027e205843c8117194c324864e8057022c374802b0952080c3e98487033e1c2c1c084fe811700ac045809f01ee059416b842f00d61fac102846708da11cc4808872813f00ac1cf809e80d701ac0e7409f8056022c0b2809f0c7d04662eb83fe811700ac1cc808a81ef05ac40840dd8d9e15ec31d408b81160e7c01540c585c219dc30087730b89022e045816d01ed02ae27981ad0a05022e015839d018a022c04dc4110c7d022e062802b0446035410d820508ce11cc04d808b009a0a0c2e580f70ca2046406e8405111a02ac39c846082330d643d281138f6e0d2a07bc0c50c7d034e355872e818b0e4c0154051827e014205ac11f023a17ea028c1df0d7900ae0158051082a034a055c0ab07861f6403181128157017c029811280d314bc090852880a30e3c015c051016a00ac034819f115d0146028820302221f4c0b587eb00d202ac03e849080a303141cb805081e7172c17087a6818b013414180818b961c1a034c38d00a301a402886e9016a030c37c406980d2059406287eb08da11cc1018467010e05c4026808081970e0c38540c580d20d4c3f5820511ee11b40b284730406119c0438133031a04da034c069018a080c3ad40c580d20314111821d033e081c1d08413009a012c37c80bd04e6012c05e889302560a0c09f856b03be03cc31e40c580d2031400c819f09ad0316034804d0742104c040c283023101a60408069009a0444049820309c2017c07687d302d601540238817090e0dd422e82e306fa1c2a034c0c502ba05ac2ee80690682013c026819f0df2020c07b4069818a05740b585dd033e085c38582b7057601a42b340c5809a0a0c040822304360dd41028419018a02d439f807300aa0b8c065840903021e42062c21b0832088c1ba820508da029c026845d018a21bc02381a900aa1ae2062c28305c6032c3834081809a020424382030fa60444270815d02da05ac04988f700aa017c031804701da0d7c1ba80c50e420c1c21984c709350316195843307221bba040c145033e05140ae816b02da013437c85dd00220a0c05e839102360e140308273071212943e38217018a02042474145843611b423984670dea11c411180a7009a0a0c0a280b50e7e01cc0388801029a1ab4202841305c2032c3da879f0d461afa065c13f0aca16ac065414d9002037c0ca890e828b088c1ba821b08e6119c10284fb11de11c409b86ad080a104c21e82e10ec615b41c18139861e0b0209bc23d01bd04ce0b284090b9d021e05a873f00e2015404341318f9a018440982ee8257017c02981fe81db03b43e6411b8bba0d040278011017a020c029881701ef0e0c09f80f6823315ac38340f7850603dc0b38714822707fc46240f38ee21dec224877881bf0e4420f40dd916e0eb400a404d809a0e74010404d809a0e5401040db871e18fa059c4c5038e20841c5404d809a05b401080b301a7107431f40cb8ac21884350862e81670e3c0104065819618ac376404d80420bf4010841b0042092410d841d11521054102804d035210341d782c50c7d013612488a903de008410d84ef009a242c0fc8467083a1054238847305ca0bdc160806506060c24187406585fe019406584be809b008420e824900421054111804d014e18fa026c22300420e3c26b402181660134010824909aa02d40d28136816b202c0168019044502ce2368489004209243ed821d032e034410c404d8492013204ac42707dd021e2dc81cc809b0084026819f11510136043804d004202540cf85b6812b13bc33f800700421164016805500a607e41528609051605940214087897a00840688550809b013401084ef0fd205b435b846708e2081442680d501a200642d3802d059607e444e83ee809b021c01084ef02ca1fac3a2846708e2006404a804c810f00840cf808681431edc3d4865c810f0084111821b0032119c2388087012b0e7c1c885a6810f23a4026c21b0042088c00c80d10fa606540d2841f121e0a940f3828b00a60354016404b88320e82010c021049222a401dc1890e05008601d8249004204cc37285ff0732012c36183bd10560c740c2404b8076008412485ff0dca128c14087c503e204c401d824900421b942ff81db07320a0433f84d5009600441b680650fd202f41dd82e90ecd012e01d824900421b942ff81db0732) (q (ReplayFast.packedGroup 6 0x9c24382350406093c41e83a0809319b4314866b0ce21a4432b4033809605943648027085607d40ea801f0066027c42a8049088e0d5a04fc04b02ca1b24013842b03ea075400f804d00560944127809f0092142c050409f809604c40b286c90dd2031447b82c7009a00ac12880270856121c22e87c3013d0316013802b049e094406b409f8cba170433885fd0ab2195c1db84968097009c208804b00860e3404f409b849e0e82025c04d0056093c013819d01360e3442a86c9040622d4461804b011e0c2c1dc409b80560944026824f004e00cc20d8411034e080c24380c50742026c3e0833f0d110316026802b049e009c208819d034e1b24101808f001e004c07680611062026a047c86b011e1dba057c529016a153a04dc13f03be1c02047c05f036a03aa019c409004f00ac128804d006605b401386790c0a172433e808f0bda1014170877309ce13ac0e583f904ba1eec2c4408f822e00cc0b686c9040600ac128804d004e181433e85c9049e14dc33c843d05c21dcc27384cb011e209c079408f8ee613ac1fc84e7099609dc33c8589084a0d3c0d5828f023a09b40de81bf0abe03ec39b4027809a00ac12880270b960a0c08b843d05c21b9a013c033082a00cc01381630056094432a802b04a2009c08b82e1006605b436481630406023c07981a303561c3407d826904e2125427384cb0c8e1fcc326408f809a00ac128803302da1ba407f802702c6235c364808f0d16045c04d82e1015e046c0b688d70dd21b24047868b0406125427484a709ce132c0b68251032621dc090858705921fcc0ab8662815f1714062858504ee02ba04dc2e10ba20fbc216864702360482013c0ff0056093c12880270a72158408e867b022e0b8433b82930b1603cc0d58425099a115c1f940278066105407f803302da1b24101804d0056093c128811705c2033401380db05960b4c27d809b0262037406286eb025504c60d880f2825714cc2e282910ab5036e475826904da09c40d586470eca139c27584cb07f21fcc2e3853505221572066c02b04a2045c17080ff006605b412780cd02de146c06d80dd824209dc06e854282431d9412984e9094e21dc2bb83490af1036e299858501b6156a066c02b04a203fc066811b84ee16fa066c03302da1b24015824f116a230c0268251022e03fc10180cd0346046c2e8870d08de119400f88eb0261046e170886b11d6007c323876504a613a425388770aee0d141a487110af103fe026802b04a200cc07f84150be103fe026802b04a2180c08b86010c0e10dc019816d040603fc1388267035622fc266845707e1045e202803281ff094c1a485f30a3617da079c1650d92080c026836b04da01540f681e5039a03ec46f40dd81ba149406d856881bb09dc3c384b709d2047425388770a3d036e08e8292819b020c3e6811704d100ce019802b04a2036a050c13f03be1af42fe85c104ee19c2025c0630096218204fc02b04a218fa019c02b0066021e1288086806700ac1288033083d01a6034851c806700ac0d3803281371ba447b8906806700ac128804d049e067404d83a106d212941418033013e1efa019c03309da08841b18283042a024c05380330b961a54268409b8056094412783a106b200ac0ce8251009a026c0668681118e089430985cb01421c5a066c09b0056067427d8251009a093c02884870dd20bd204dc02b033a0134128824f01361a0423684a50805026e04d861280a30a0c2e5805080b715b41c2864a8067016c02e8032813718a42ac866f0b0617f4298811d03d6120a01ac851065d00ae01a8397005605b4043402b805600d404d849f043611b412a85f5083218fa04dc035072a03343e9809b006a05b41cb841e819b00d41cb809b087a013414180f28067110c019409f8b961a5204dc035072e1014043c38d0c7d00d601a802b04061fac021404b80c6212a01ac02b009a00d404d403380660a0c28a84f30a06146428b85cb0ffd005e00b8804806b00ac01a804d0096021c208841908120a0c06682af0f6619c4335843b0cd9021e02684190b9500d601a802b0026027c46e804d050603fc04385bb05920372043c02b010e105420e80cc81ef19342be85de810f00ac3ae80ff006a004c04f88dd010e013414180f708260372045c08b0c8a190a07fc04d0b96104c2b5409f82ca12ca043c2eb009a012c20585cb0506001c008800d0e2a065409a4035813e0b94015804b013e0abc175804d05060ae407b841301fe15ac01a80ef115a05943f58467010e104c3ae87190c72190421c863c81ff00ac04f803505d6013407b841308660a0c0778498813f01340258283013e107420680f2813f013414180ff01de012c015809f01ee104c08d82db014a12041a98402823703fc09087eb023504862398668823700ac025809f01ee1d74209804d002606e408d40f7883e058c46d83a0813f102c1f0809f080a0b6c07b81890be903fe07f841d00560af409087eb02ca22b42368467010e1c2a090c0ff0826004c0dc802b05621d74026811b850615ac06e40ff85620afc015804b01fe105406640ff809a172c141809f05c21eca07bc0070022003409a40cd8eba18fa04fc75d080a11ec39785b70741012e015804d0096026e33f80978e462052025c02b00960abc3ae80970832026a04bc04b05d610f201ac035056e) (ReplayFast.packedGroup 6 0x18c0ee8510801700740188363090e039400584310d1a01143fd85c305460502005c0e5090e00741c68031071e0d8c0158041019a005421780dd0362002c14e81ce805700740f980e5006200ac0ad81d480570e441c6801d010e03a4217802a803b0d8c1bb8391071a0e4c0178031071e04b4084801d090e04c404482df019a219403a810703aa015c256842b0126050a044c38d07260d8c2188045011201d40a0401d805e0e441c9812d071a0a0c2e586dd0262007421880450ff601d441a829509f104c61c8838d10fe1d4a00ec02f05060e441c9812d06c60ddc1c782df003a1c1a084c391072604b41c6836306ee020c1578145020e20d4084828902620e4c1c8836306ee04b416588e30b51051639f86f88287042c3b041418d9a075209bc83b100504d600a820f118104ce20f80e389421c7a00dc48700361a4a066c7ab06ed028623f80cd0a1100be017804d8722036a024c4ff029e0ff41f2402f80920e3401783910ea6091443f402f809210bc1c8836302d200bc16c838d08221d4c1bb801f0c361292017c02f009214241ee842f02d21b6c071838d017208e405083910ea6063c0b483df1162104402684a4805f11c4017853f026900be099820d005e11b402d81358402213a099c20b04120e44100813302d208042d441339226026e21785a8808f1cfc023802c80d3026c03440d581aa009c1ba80ac81ab091c008839d0282035434980c48017002c02141318b961e8a06cc3650db2008c17c405d80ba130406c412d804e096208ec027023902d620880f6813f043404f401b803602d2095c379113504a63c088888243161c21a8588823f1cfc0688102823b148420985228237169421d85b282330f741f740f58e8e1bfc07a86f6822f098c0e84113835e09f4135407d803e01f407d80a881ff0e8c18840c786b612aa024c42f08d6118c234846d090a10142088169087a03fc02480ef07ee062c0ea404988da118c2438049018e17a4141822903461b12088c3b706c1043e01385ac81ff0fbc245847481ef101421e40f3804e1692078c005117103b600a835b02f102de01380b680971014339852703e605a4025811881d7097413c84ae81bb05cc0b0801481b7009c2d44075820e01d408240d986861732055c0ab0a2900ae01584be81af0db4417838b067a0f0a065c0f10ed203c43948756818b0fa41b74075821201d205dc15b0399028623f80a0816f0e5c058c38d0b3902be0e08798814f23fc035402982ee00a42114035806a0d62050c20d1109027e05d810f0d3902662c0851f023e14ea04bc0a30e620dda044c68d0111024e08986650f52187a047c02502ed002e0d8800a807f00fc0164073833a186a01fc073007d022e2648028806700cc4894065801a0192043c4a106cd00ce00f803280e311a41f7406b88de17641bb405b85b20b2c071405185420a5c0778752809b09ec3f1404b8ce607cc296812d06f60262024c1f3018d011e03881d4806701ac46f8055037500ae3148657060219b2013c027047e0804015817f08f608dc026828700560804026847b047e05fc11b885d017617a416e80b9075100ae01583970066011c10188e50085011e015825108ee00cc0268397012e19fc013820104860e6c0038507016a0624065823a806700ac1cf8087006600ac23b8251009500ce1c8802b804e241404780330dd2009c45e816b02ba080c2438625047e1f3c23f8905107e00ac1c383e510ae16d4229848f0852011c0c4882c808f014445a4033806602c4013403380660c940134033804e08fc01980470822021c0508027047e11fc02540478066009c04f80a7117a0624013847f005610a4100823f107e013411b823b0e4a0a1c05d804701261ef42f4835100b60cba019c027107e080411f843d05c211fc1d880d900560e3c094402b806600ac1008049117a02bc23c8905064a0e6c1cb8419011502d60c380b70059022e0c4823704e218f431a8623114a022c1298640815f00cc0158049120a023e192863e809300cc02482030fa604443f5816d02d6124404788eb073e18fa047c049090e00cc015847f04061f4c0b586e902ba18940b68857011e02d4344408f8066012408882030fd61f4c0ae808e8097062406d4049809200cc01580c508f202bc02580db0312090a062c033005602bc058c9050c7d02be019802b08fe012424282010162027a024c033005603140578049006600ac06280d708fe080406d82430aea050c0c38183070e054411c40db805608040a1823a81b303dc36a40d787220126019802b009a241402485710ce102c605887211039033626482b307c903164828026816b0dfc1d340938f9e024c053889508fe080402680b5058e0b8c45e8047031202de3928236816b08041d440af917a02860ae804d0d4a178c05b817b0306061c2d1815101b20e1c23f8201009a087c35280b7050e217c3128843002a0aec1c5409f8a8a009a043c8bd004d01461c7841e8097013435285e302f6217c4228682806708fc013c027082200ac043802b04a2013401985cb009600ac128804d049e19742fe86290a62048c1e7863f068e0e3c309404b804e106c015804d00a2093c40a802b033a012c276868080a300ac128804d0066093c028409b816a02bc0918556809700ac128809a8067009c2088027083600ac128804b0066))) (q (q (ReplayFast.packedGroup 6 0xe4c02e804d004e02a4208801d0bd610b42fc838d02b2067400d822a803b0e4c0268027015200bc1b1801d0062137c014401d809a10441c6802f00ba009c23f836306b2024c36b801d0dea1b4a02ec41500990026122800880b3024c1ac874a805311c4014405780a6049c07084fc80a318b431381110c5d01261ac809300921eb2025c74b0f42070c3c540498f5e0e943b6403d859e1ee2018c47f007900762b1848700620072023c3a30619006e231801a8013009c004401d8b6603cc2c780eb0b1a163c00e840501b5007601885b30b6210f4371801d048a164201bc00d0d4d004e01b80130e7606f43a04013802602ba01bc7830e6a06fc3c4402d86260bfc180802d103a00da022c393023900c62d980310b61008e0498022808310b41648118807b121c10484748073207c0164037813a1b62018c4370b4900b6013859f0722009c2cc402980d60f741ef82d90251008e1ac87b0803b07ac43d400f8a0a003c333873c803711b400d86c0802b10b440c4013837e070c3c1400f8a0a00dc0e08784801b165c29e80390ac5002e12283b2801302fc0048015079609fc34d84a10832106c1d0836706c61f5c414800b002620c4385400b8d360f2c13f84a106ce20a4204841103f6101c39380290fc1002605f84190822106c204800d0d360024007800b10f20e841e5869303f6128407184dd0e5a022c18c80a08017003c05f8419001a1a6c431801500b20d8c00483770822106c20480090d260e1c453889f005e06dc1b1847f0fae07ec179809f027a178403b800b08520b541a0832d053e031c11780ec8017022c07a800a802b0e34431400f883202c405f800f0d361d241e5400f817e1064006869b00121a4c204841b082207ec25088790f2a137407184c901161f82004c00908220f2c086869303f60a7c215800f0352078c145400f8d26023c0a581490ace1c2a004c00f079500060008008801f1a4c2088015053e10ac047800f02960524284880c802b07ec0d4822d0466106c2088015015a21e41d040158d260dcc23a80490e15003634d819f083602fc39f87f100de00b400281b9083207ec2b186850a09002e2ae853b11a61522001c38f005e0d8c1c9800b012e0e44006838d06ee04140158045002a11ec001812d02161654349838b02620abc0664003801600340828045005e0074025801d001600340808125071e005423d8105007a01141c9836306ee0e341c8802f019a000c06c84b5017a23ec35583370d52024c3b0401d871e008400a847b00160034082803d008a04041b18377012e0e4c017813b0542101401180ef091e221c0e4826a802b002c0068105007a01141c7839306c60ddc0808391005e027443a8015003a04ec150805101de1c7c20f401d802a002c0068105008a00bc025800d06c60e3c00580150726025c1bb802b07221a4c099401586c600341bb800b020a01141c78393012e00ac1c68391005e04b408585950d2604c406684b50ed608742d4400d814a00341c88868801b0dd41c6800b071e003421885530b420102006c015071a02441c883630016025c1c78093001a223c09a82710a2a14643fa8516801b0e441c7801506ea0e4c0058363012e0074048802f001a00c4023800d08f613041758138806304ac018812d0e1500c6286811300c900561c6838f002a02941c8802f006209c414180e300ae10c404985b10b4a1fd42d9403186ea0e3c0058363012e00540528091072200bc01880e300ae12340f982ab01fa0324023802f06c611ec18d8213119e055405d4057802a002c1b18097014a0244017805d00c607cc02b40638192130202ec38f002a038c1ba8391005e03240234057805e0d8c23d88910426052447e4041808a00d43ac4031871e0e4c0058363012e00741c8802f025a020200ec0d1005a019c08140158722002c1c9838f005e0d8c243838d06ea005409685cb0de50056242846908c6121c08f8015016603bc18785530a82049406080d6802b0e0c343400b8722002c05280fb0122028c0188393071e00bc1b1801d002a11ec260804111421a4c448805d042605240aa809b03a50106017800b01f603e400e80310146024400a84c10082015c03184870b961b72031c0310016028c04884c108f6029407d802f06c6224402e821302920ce202ec03101460244260847b0726020c07480e1041e0bac1c6837501ad015e287828304c22242020c2a5113a045a00ac01500620e3c02080478aaa107a020c375001500761c9802f025a002c07d81f3062e0e4c017812d001603ec0f980f904c60aac2468072802b002c052887080170e3400e800b0022005447084a103ee021c09b401586c60ddc00582b5055e0b2c1a0800700220e3c00e8021071a0e4c0178083002a010423d88fb022a1f9c448888704c203a413283c300ba07cc0c988b280830e3c005836306ee0b2c06f402b851a00b40338106802b0d8c1bb800b056a0abc1658341000e00441c7801d00420e441c6802f083e0e4c041847b11f604543f3888701d2034a005c38f06c60ddc1c8838d072600bc005801505be10440b48359085e020c02380930df9005600e838f00420d8c1bb839105b216a2005c01d03e600743fd83630d1a0114218800b006200bc27c88330282098c00a80e7106e00ac42380ee80570e3c0228431028213e409781bb108e) (ReplayFast.packedGroup 5 0xf6c3568041021e11c4232888b01e623ec1da800709c60bfc00e4007800a0e441c782d3071a10b4445800f021e057c3e4806d065e149c1d5886b000d003e096813f00d21dd2000c38d07220004002800b071e0d640498393001b04b409f80690eed000602280b7071e0e441b183590126003c37080010e56004a000c391071e003c1ba8021001602fc0788001100e00141b1846708e201fc109869f0ba2007c0068058801f0e441c7809306b202fc010800b06ea1014008800f016a0b8423882110ba2007c006875080230e3c05f839101260d64010800b01e20044440842f006500462938036801f0e441ba838f017e1014008809306b2008400580f1016a0b84007807d0ea2149c006400f90d609a421782988017002c052800e80270b8443e400f8722000c0028405000e043a005c00309b5002600280090016003c001839309e2015c021400f800a00241c9807b01061314278882500be03c405482d904de11c42e881fc801701ec1c780050bd610b4046838d0d5a13c43458411003e09cc436400986ea0014060807b071e0e441c6839311320dfc278803900a6018400484710d5a02542e884fd008e012435a821504250026008863107ce0014061807b002218c4345801f072613c41ef889906fe00e403083dd01fe23dc053838f071a0304197863708220e44079838f012614f43a7802d00a1001e079858d0ac616cc2c7811b01d5001602684130726013400282d3059e0474003847f005e02dc12280090766003c01e80930f361b8405580c500b500160268005023a001c0048405048a002c013836306ee02a405c80f705c21d8a008c48b00e1003e1d881530371002e0038245071e0134208838d000a03dc20282e1004610b401f8712800b013420a8005000e00bc0054005805e0044079838d009a0b6400280070372004c012801f002a10b443683db065e00d4122810f05fe07e403b88f5001e09c41e2858a802b0e3400c800706b2024c122870e8027006c026401188220132003c04d004e00bc008838d072600a4012801f014601740038345002a00c2003c069027e104416c8007005610b443683db11a20cbc01a810f0666015403c814708821df4009812080570d6401b4029809a004400dc2d90e59004602680110d8e0e3402e801b0822024c1ac83930b260d8c1bb80290d321bf405c805a80530d8c015837680370134017802700ba00441c686c7009e00a2008c02f00360244008804f071a013402e8027005100c62088092805310441ac8093006d004600d809101aa013402e802f085a114420282ff009a10b40798011004e043c4458839076a007624985b28037)) (q (ReplayFast.packedGroup 3 0xe4406d8391071e00041c686c70822024c1ac800506c60ddc1c983ed023a001c006812d00061c3c39f828d034a012c3bb8581024615ca003c39100020e4c1b1837705b20e3c1c686c70822024c1ac8005000e000c451801701061bf2003c00106c60ddc1f58391071e0e34363841101260d6400381a70d321e3c1c7800107260e44002800706c60ddc1c686c708220d6404983e9034e1a6401086fd010618c404280cf00a6176c065853c800f0e44000839306c60ddc1f6838f071a1b1c208809306b21c3c39f828d034a1ddc293804b01310006000819f033a00ea000c411001600241c783910002146c21682d3011a) (ReplayFast.packedGroup 0 0x6000401384130b35000e013859d0003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15077 : (runProg 6 (evenMask 217) (s15077,get4 s15077 0) p15077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h46 h54 h58 h61 h64 h84 h94 h107 h108 h110 h116 h117 h127
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u5 := (R u7 (R u3 Z307 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s15077 := ⟨⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z1265 121),Z2665,(R Z5645 u60 60)⟩,⟨(R u65 Z422 65),Z1600,(R u116 (R u108 Z3114 108) 116),(R u58 (R Z5902 u19 19) 58)⟩,⟨(R (R Z701 u94 94) u110 110),Z1879,Z4412,(R (R Z6786 u4 4) u35 35)⟩,⟨(R Z969 u67 67),(R u108 (R u107 Z2223 107) 108),(R Z5296 u60 60),(R Z7502 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1339 u94 94) u122 122),Z2735,(R Z5706 u127 127)⟩,⟨Z483,Z1651,(R u126 Z3305 126),(R u58 Z6041 58)⟩,⟨Z774,Z1960,(R (R Z4793 u26 26) u50 50),Z6892⟩,⟨(R u84 Z1013 84),(R u108 Z2294 108),(R (R Z5401 u26 26) u60 60),(R Z7692 u28 28)⟩⟩,⟨⟨Z290,Z1423,(R Z2874 u117 117),(R (R (R Z5778 u42 42) u50 50) u127 127)⟩,⟨Z573,Z1706,Z3759,(R Z6364 u28 28)⟩,⟨Z809,(R u71 Z2022 71),Z4953,(R Z6985 u35 35)⟩,⟨Z1082,(R u107 Z2440 107),(R (R Z5497 u50 50) u60 60),Z1082⟩⟩,⟨⟨(R u71 Z331 71),Z1485,Z2928,Z5844⟩,⟨Z628,Z1762,Z3875,(R Z6552 u28 28)⟩,⟨Z897,Z2082,(R (R Z5056 u60 60) u127 127),(R (R Z7252 u11 11) u28 28)⟩,⟨(R u71 Z1169 71),(R u121 Z2547 121),Z5559,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u121 Z1274 121),(R u116 (R u84 Z2699 84) 116),(R Z5661 u60 60)⟩,⟨Z436,(R Z1604 u127 127),(R u126 Z3195 126),(R Z5968 u4 4)⟩,⟨(R u71 Z733 71),Z1908,(R Z4548 u60 60),(R (R Z6840 u4 4) u28 28)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R u107 Z2233 107),(R Z5310 u60 60),(R Z7515 u35 35)⟩⟩,⟨⟨(R u65 Z71 65),Z1372,(R u126 Z2812 126),(R (R Z5741 u50 50) u60 60)⟩,⟨Z487,(R Z1655 u94 94),Z3337,(R u58 Z6133 58)⟩,⟨Z790,(R Z1971 u110 110),(R Z4836 u60 60),Z6927⟩,⟨(R u84 Z1017 84),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z5406 u26 26) u50 50) u60 60),(R Z7742 u28 28)⟩⟩,⟨⟨Z295,(R u84 Z1431 84),Z2888,(R (R Z5782 u42 42) u127 127)⟩,⟨Z578,Z1744,Z3787,(R Z6428 u19 19)⟩,⟨(R u65 Z845 65),Z2042,(R Z4977 u60 60),(R Z6995 u28 28)⟩,⟨Z1112,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5506 u60 60),Z1112⟩⟩,⟨⟨(R u71 Z362 71),(R Z1496 u94 94),(R u121 Z2958 121),(R (R Z5852 u60 60) u127 127)⟩,⟨Z635,(R u107 Z1802 107),Z3884,Z6664⟩,⟨(R u84 Z903 84),(R u121 Z2119 121),(R Z5220 u60 60),Z7302⟩,⟨Z1182,(R u116 Z2589 116),(R (R Z5576 u50 50) u127 127),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 Z1280 121),(R u116 (R u84 Z2705 84) 116),(R Z5691 u60 60)⟩,⟨Z473,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3231,(R Z5988 u4 4)⟩,⟨(R u71 Z742 71),(R Z1923 u117 117),(R Z4644 u60 60),(R (R Z6845 u4 4) u28 28)⟩,⟨(R u84 Z1004 84),(R u108 (R u107 Z2271 107) 108),(R (R Z5350 u26 26) u60 60),(R (R Z7588 u19 19) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1384,(R u126 Z2818 126),(R (R Z5762 u42 42) u50 50)⟩,⟨Z492,(R u65 Z1692 65),Z3594,(R Z6232 u11 11)⟩,⟨Z799,(R Z1976 u110 110),(R (R Z4892 u50 50) u60 60),(R Z6949 u28 28)⟩,⟨Z1054,(R Z2345 u110 110),(R (R Z5415 u26 26) u60 60),(R Z7762 u28 28)⟩⟩,⟨⟨(R u71 Z318 71),(R u84 Z1435 84),(R u116 Z2905 116),(R (R Z5786 u42 42) u60 60)⟩,⟨Z583,Z1753,Z3826,Z6472⟩,⟨(R u65 Z853 65),Z2059,(R Z4990 u127 127),Z7030⟩,⟨(R Z1126 u94 94),(R u108 Z2485 108),(R Z5515 u50 50),(R Z1126 u94 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1553,(R u121 Z2962 121),(R (R (R Z5862 u50 50) u60 60) u127 127)⟩,⟨Z653,(R (R (R (R Z1843 u4 4) u35 35) u44 44) u52 52),(R u3 Z4221 3),(R Z6723 u4 4)⟩,⟨Z908,(R u121 Z2126 121),(R Z5234 u127 127),Z7435⟩,⟨Z1217,(R (R (R (R Z2634 u35 35) u49 49) u52 52) u59 59),(R Z5596 u60 60),Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1328,(R u116 (R u84 Z2710 84) 116),(R Z5701 u127 127)⟩,⟨Z479,Z1639,(R (R Z3235 u61 61) u64 64),(R Z6012 u4 4)⟩,⟨(R u71 Z751 71),Z1931,(R (R Z4732 u60 60) u127 127),(R Z6855 u4 4)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R u108 (R u107 Z2275 107) 108),(R (R Z5374 u26 26) u42 42),(R Z7636 u35 35)⟩⟩,⟨⟨Z267,Z1390,Z2830,(R (R Z5774 u42 42) u50 50)⟩,⟨(R u107 Z535 107),(R u65 Z1700 65),Z3620,(R u58 Z6257 58)⟩,⟨Z804,(R u71 Z2013 71),(R (R Z4903 u60 60) u127 127),(R Z6972 u28 28)⟩,⟨(R Z1074 u117 117),(R u107 Z2428 107),(R Z5437 u50 50),(R Z1074 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),Z1443,(R u116 Z2916 116),(R Z5838 u50 50)⟩,⟨Z593,Z1758,Z3831,Z6512⟩,⟨Z864,Z2077,(R (R Z5045 u50 50) u60 60),Z7073⟩,⟨(R u71 Z1161 71),(R Z2504 u110 110),(R Z5519 u60 60),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1566,(R u121 Z3048 121),(R (R Z5869 u60 60) u117 117)⟩,⟨Z679,(R u108 Z1859 108),(R Z4364 u60 60),(R (R (R Z6754 u4 4) u11 11) u28 28)⟩,⟨(R u84 Z945 84),(R u108 (R u107 Z2217 107) 108),(R Z5266 u60 60),Z7456⟩,⟨(R u84 Z1225 84),(R u116 Z2646 116),(R Z5632 u50 50),(R u84 Z1225 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),(R u116 Z2693 116),(R (R Z5648 u60 60) u117 117)⟩,⟨(R u65 Z424 65),(R Z1601 u127 127),(R u116 Z3115 116),(R u58 Z5906 58)⟩,⟨(R (R Z702 u94 94) u110 110),Z1898,(R Z4416 u60 60),(R (R (R Z6808 u4 4) u19 19) u28 28)⟩,⟨(R u84 Z997 84),(R u108 (R u107 Z2224 107) 108),(R (R Z5301 u50 50) u60 60),(R Z7505 u35 35)⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1340 u94 94) u122 122),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R Z5711 u42 42) u50 50)⟩,⟨Z484,Z1652,(R u126 Z3306 126),(R u58 Z6065 58)⟩,⟨Z777,Z1962,(R (R Z4797 u26 26) u60 60),(R Z6894 u35 35)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z2295,(R (R Z5403 u26 26) u50 50),(R (R Z7734 u28 28) u35 35)⟩⟩,⟨⟨Z291,Z1424,(R (R Z2875 u117 117) u127 127),(R (R Z5779 u42 42) u117 117)⟩,⟨Z575,Z1739,Z3761,Z6400⟩,⟨Z810,(R u71 Z2023 71),(R Z4964 u60 60),(R Z6992 u28 28)⟩,⟨Z1088,(R Z2451 u127 127),(R (R Z5498 u50 50) u127 127),Z1088⟩⟩,⟨⟨(R u71 Z332 71),Z1487,(R u121 Z2954 121),(R Z5846 u127 127)⟩,⟨Z629,Z1764,Z3880,(R u58 (R Z6565 u28 28) 58)⟩,⟨Z899,(R u121 (R u107 Z2112 107) 121),(R (R Z5206 u26 26) u60 60),(R (R Z7256 u11 11) u28 28)⟩,⟨(R u71 Z1172 71),(R u121 Z2548 121),(R Z5565 u127 127),(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u121 Z1276 121),(R u116 (R u84 Z2701 84) 116),(R (R Z5666 u42 42) u50 50)⟩,⟨Z469,(R Z1605 u127 127),(R u126 Z3197 126),(R Z5972 u4 4)⟩,⟨(R u71 Z736 71),(R Z1920 u117 117),(R Z4564 u42 42),(R (R (R Z6841 u4 4) u28 28) u35 35)⟩,⟨(R u84 Z1001 84),(R u107 Z2241 107),(R (R Z5312 u60 60) u127 127),(R Z7526 u28 28)⟩⟩,⟨⟨(R u84 Z179 84),Z1373,(R u126 Z2813 126),(R (R Z5748 u60 60) u117 117)⟩,⟨Z488,(R Z1656 u94 94),Z3372,(R (R Z6184 u11 11) u19 19)⟩,⟨Z794,(R Z1972 u110 110),(R (R Z4862 u42 42) u50 50),Z6937⟩,⟨Z1023,Z2336,(R (R (R Z5407 u26 26) u50 50) u127 127),(R Z7743 u28 28)⟩⟩,⟨⟨Z296,Z1432,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5783 u42 42) u117 117)⟩,⟨(R u108 Z579 108),Z1746,Z3803,(R Z6440 u19 19)⟩,⟨(R u65 Z847 65),Z2044,(R Z4978 u127 127),(R Z6996 u28 28)⟩,⟨Z1114,(R (R Z2478 u46 46) u64 64),(R (R Z5508 u60 60) u127 127),Z1114⟩⟩,⟨⟨(R u71 Z363 71),(R Z1497 u94 94),(R u121 Z2959 121),(R (R Z5855 u50 50) u60 60)⟩,⟨Z646,(R u107 Z1805 107),Z3886,Z6672⟩,⟨(R u84 Z904 84),(R u121 (R u107 Z2121 107) 121),(R Z5221 u127 127),(R Z7353 u28 28)⟩,⟨Z1197,(R u116 Z2598 116),(R Z5581 u117 117),Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1282,(R u116 (R u84 Z2707 84) 116),(R (R Z5696 u50 50) u60 60)⟩,⟨Z476,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5992 u4 4) u28 28)⟩,⟨(R u71 Z745 71),Z1924,(R (R Z4688 u50 50) u60 60),(R (R Z6847 u4 4) u28 28)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R u108 (R u107 Z2272 107) 108),(R (R Z5361 u26 26) u60 60),(R (R Z7591 u19 19) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1385,(R Z2821 u117 117),(R (R Z5766 u42 42) u60 60)⟩,⟨(R u107 Z523 107),(R u65 Z1694 65),Z3617,(R Z6244 u19 19)⟩,⟨Z800,(R u71 Z2007 71),(R Z4896 u60 60),Z6950⟩,⟨Z1070,(R Z2346 u110 110),(R (R (R Z5417 u26 26) u60 60) u127 127),(R Z7781 u35 35)⟩⟩,⟨⟨(R u71 Z320 71),Z1436,(R u116 Z2909 116),(R (R Z5787 u42 42) u127 127)⟩,⟨(R u108 Z585 108),Z1755,Z3828,(R u58 Z6473 58)⟩,⟨(R u65 Z854 65),Z2070,(R Z5035 u127 127),Z7059⟩,⟨(R Z1127 u94 94),(R u108 Z2487 108),Z5516,(R Z1127 u94 94)⟩⟩,⟨⟨(R u71 Z367 71),Z1554,(R u121 Z2963 121),(R (R Z5864 u60 60) u117 117)⟩,⟨Z654,(R u116 Z1847 116),(R Z4248 u60 60),(R Z6725 u4 4)⟩,⟨Z909,(R u108 Z2166 108),(R Z5245 u60 60),(R Z7444 u28 28)⟩,⟨(R u84 Z1219 84),(R (R (R (R Z2635 u19 19) u49 49) u52 52) u59 59),(R Z5606 u60 60),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1336 u94 94) u122 122),(R u116 (R u84 Z2711 84) 116),(R Z5702 u117 117)⟩,⟨Z480,Z1640,(R u126 Z3301 126),(R Z6020 u4 4)⟩,⟨Z758,Z1937,(R Z4745 u50 50),(R Z6857 u4 4)⟩,⟨(R u84 Z1010 84),(R u108 (R u107 Z2276 107) 108),(R (R (R Z5376 u26 26) u42 42) u50 50),(R Z7647 u28 28)⟩⟩,⟨⟨(R (R (R Z269 u2 2) u5 5) u8 8),Z1391,Z2836,(R (R (R Z5775 u42 42) u50 50) u117 117)⟩,⟨(R u107 Z538 107),(R u65 Z1701 65),Z3654,Z6292⟩,⟨Z805,(R u71 Z2016 71),(R Z4935 u60 60),(R Z6975 u35 35)⟩,⟨(R Z1075 u117 117),(R u107 Z2432 107),(R Z5441 u60 60),(R Z1075 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),Z1461,Z2920,(R (R Z5839 u50 50) u117 117)⟩,⟨Z599,Z1759,Z3832,Z6532⟩,⟨(R u84 Z891 84),Z2078,(R Z5049 u60 60),(R Z7075 u35 35)⟩,⟨(R u71 Z1163 71),(R u121 Z2535 121),(R Z5520 u127 127),(R u71 Z1163 71)⟩⟩,⟨⟨(R u65 Z415 65),Z1580,(R u121 (R u107 Z3058 107) 121),(R (R (R Z5871 u60 60) u117 117) u127 127)⟩,⟨Z683,(R u116 (R u108 Z1861 108) 116),Z4376,(R (R (R Z6757 u4 4) u11 11) u35 35)⟩,⟨(R u84 Z948 84),(R u108 (R u107 Z2219 107) 108),(R (R Z5271 u42 42) u50 50),Z7460⟩,⟨(R u84 Z1226 84),(R u116 Z2649 116),(R Z5636 u60 60),(R u84 Z1226 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1270 121),(R u116 (R u84 Z2696 84) 116),(R Z5650 u60 60)⟩,⟨(R u65 Z427 65),(R Z1602 u127 127),(R u126 (R u121 Z3156 121) 126),(R Z5956 u4 4)⟩,⟨(R (R Z703 u94 94) u110 110),Z1899,(R Z4476 u42 42),(R (R (R Z6811 u4 4) u19 19) u35 35)⟩,⟨(R u84 Z998 84),(R u108 (R u107 Z2225 107) 108),(R Z5305 u60 60),(R Z7512 u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1368,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z5715 u42 42) u60 60)⟩,⟨Z485,(R Z1653 u94 94),(R Z3315 u127 127),Z6080⟩,⟨Z787,Z1966,(R Z4811 u60 60),Z6923⟩,⟨(R u116 (R u84 Z1015 84) 116),Z2310,(R (R (R Z5404 u26 26) u50 50) u117 117),(R Z7736 u28 28)⟩⟩,⟨⟨Z293,(R u84 Z1425 84),(R Z2876 u127 127),(R Z5780 u42 42)⟩,⟨(R u108 Z576 108),Z1740,Z3762,(R Z6404 u19 19)⟩,⟨(R u65 Z840 65),Z2030,(R Z4965 u127 127),(R Z6993 u28 28)⟩,⟨Z1105,Z2463,(R Z5501 u60 60),Z1105⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z1490,(R u121 Z2955 121),(R Z5850 u60 60)⟩,⟨Z631,(R u107 Z1793 107),Z3881,(R Z6568 u28 28)⟩,⟨(R u84 Z901 84),(R u121 Z2115 121),Z5208,Z7298⟩,⟨(R u71 Z1174 71),(R Z2556 u117 117),(R Z5566 u50 50),(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u121 Z1277 121),(R u116 (R u84 Z2702 84) 116),(R Z5669 u42 42)⟩,⟨Z470,Z1614,(R u126 Z3201 126),(R Z5976 u4 4)⟩,⟨(R u71 Z739 71),(R Z1921 u117 117),(R (R Z4584 u42 42) u60 60),(R (R Z6842 u4 4) u28 28)⟩,⟨(R u84 Z1002 84),(R u108 (R u107 Z2269 107) 108),(R (R Z5325 u26 26) u60 60),(R Z7530 u28 28)⟩⟩,⟨⟨(R Z189 u67 67),Z1378,(R u126 Z2815 126),(R Z5750 u60 60)⟩,⟨Z489,(R Z1658 u94 94),Z3441,(R (R Z6196 u11 11) u28 28)⟩,⟨Z796,(R Z1974 u110 110),(R Z4883 u50 50),(R Z6939 u35 35)⟩,⟨Z1032,(R Z2342 u110 110),(R (R Z5410 u26 26) u60 60),(R Z7754 u28 28)⟩⟩,⟨⟨Z297,Z1433,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z5784 u42 42) u60 60) u117 117)⟩,⟨(R u108 Z581 108),Z1750,Z3805,(R Z6448 u19 19)⟩,⟨(R u65 Z849 65),Z2047,(R Z4985 u50 50),(R Z7000 u28 28)⟩,⟨(R Z1123 u94 94),(R (R Z2479 u44 44) u64 64),Z5513,(R Z1123 u94 94)⟩⟩,⟨⟨(R u71 Z364 71),(R Z1498 u94 94),(R u121 Z2960 121),(R (R (R Z5858 u50 50) u60 60) u117 117)⟩,⟨Z647,(R u107 Z1808 107),(R Z4116 u60 60),Z6708⟩,⟨(R u84 Z905 84),(R u121 (R u107 Z2123 107) 121),Z5222,(R Z7357 u28 28)⟩,⟨(R u84 Z1209 84),(R u116 Z2602 116),(R Z5584 u60 60),(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z1317,(R u116 (R u84 Z2708 84) 116),(R Z5698 u117 117)⟩,⟨Z477,Z1637,(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z5996 u4 4)⟩,⟨(R u71 Z746 71),Z1925,(R (R Z4716 u60 60) u117 117),(R (R Z6849 u4 4) u35 35)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R u108 (R u107 Z2273 107) 108),(R (R Z5367 u26 26) u50 50),(R (R Z7596 u19 19) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1387,Z2826,(R (R Z5768 u42 42) u50 50)⟩,⟨(R u107 Z526 107),(R u65 Z1695 65),Z3618,(R u58 Z6245 58)⟩,⟨Z801,(R u71 Z2010 71),(R (R Z4899 u60 60) u117 117),(R Z6952 u35 35)⟩,⟨(R Z1072 u117 117),Z2401,(R Z5425 u50 50),Z7790⟩⟩,⟨⟨(R u71 Z321 71),(R u84 Z1438 84),(R u116 Z2911 116),(R (R (R Z5788 u42 42) u60 60) u127 127)⟩,⟨(R u108 Z587 108),Z1756,Z3829,(R u58 Z6489 58)⟩,⟨(R u65 Z856 65),Z2071,(R Z5036 u50 50),(R Z7061 u35 35)⟩,⟨(R Z1128 u94 94),Z2489,(R Z5517 u117 117),(R Z1128 u94 94)⟩⟩,⟨⟨(R u71 Z368 71),Z1557,(R (R u121 Z2964 121) u122 122),(R Z5866 u60 60)⟩,⟨Z657,(R u116 Z1854 116),(R (R Z4308 u26 26) u60 60),(R Z6726 u4 4)⟩,⟨Z910,(R u108 Z2177 108),(R Z5246 u127 127),(R (R Z7446 u28 28) u35 35)⟩,⟨(R u84 Z1221 84),(R u116 Z2642 116),(R (R Z5611 u42 42) u50 50),(R u84 Z1221 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1337 u94 94) u122 122),(R u116 (R u84 Z2712 84) 116),(R (R Z5704 u117 117) u127 127)⟩,⟨Z481,Z1641,(R u126 Z3303 126),(R Z6028 u4 4)⟩,⟨Z770,Z1954,(R Z4749 u60 60),(R Z6858 u4 4)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R u108 (R u107 Z2277 107) 108),(R (R (R Z5380 u26 26) u42 42) u60 60),(R Z7651 u28 28)⟩⟩,⟨⟨Z287,Z1421,(R (R Z2872 u117 117) u127 127),(R (R Z5776 u42 42) u50 50)⟩,⟨(R Z540 u67 67),(R u65 Z1703 65),Z3735,(R u58 Z6313 58)⟩,⟨Z806,(R u71 Z2018 71),(R (R Z4950 u26 26) u60 60),(R Z6982 u28 28)⟩,⟨Z1077,(R u107 Z2434 107),(R Z5466 u42 42),Z1077⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z1469 u25 25) u30 30) u61 61),(R u116 Z2921 116),(R (R Z5841 u50 50) u60 60)⟩,⟨Z609,Z1760,Z3861,(R Z6536 u28 28)⟩,⟨(R u84 Z892 84),Z2079,(R (R Z5052 u60 60) u117 117),Z7077⟩,⟨(R u71 Z1165 71),(R u121 Z2541 121),(R (R Z5545 u42 42) u50 50),(R u71 Z1165 71)⟩⟩,⟨⟨(R u65 Z418 65),Z1581,(R u121 Z3059 121),(R (R Z5872 u60 60) u127 127)⟩,⟨Z689,(R u116 (R u108 Z1864 108) 116),Z4396,(R (R Z6759 u4 4) u11 11)⟩,⟨(R u84 Z950 84),(R u108 (R u107 Z2220 107) 108),(R (R Z5275 u42 42) u60 60),(R Z7473 u35 35)⟩,⟨Z1228,Z2655,(R (R Z5641 u50 50) u60 60),Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z1271 121),(R u116 Z2697 116),(R (R Z5652 u60 60) u127 127)⟩,⟨(R u65 Z430 65),(R Z1603 u127 127),(R u126 (R u121 Z3157 121) 126),(R (R Z5964 u4 4) u11 11)⟩,⟨(R (R Z704 u94 94) u110 110),Z1902,(R Z4516 u42 42),(R (R Z6839 u4 4) u28 28)⟩,⟨(R u84 Z999 84),(R u107 Z2232 107),(R (R Z5308 u60 60) u117 117),Z7513⟩⟩,⟨⟨(R u65 Z70 65),Z1370,(R u126 Z2809 126),(R Z5736 u60 60)⟩,⟨Z486,(R Z1654 u94 94),Z3335,(R u58 Z6081 58)⟩,⟨Z788,Z1969,(R Z4832 u50 50),(R Z6925 u35 35)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R Z5405 u26 26) u50 50),(R Z7740 u28 28)⟩⟩,⟨⟨Z294,(R u84 Z1428 84),(R (R Z2877 u117 117) u127 127),(R (R Z5781 u42 42) u60 60)⟩,⟨Z577,Z1743,Z3763,(R (R Z6424 u19 19) u35 35)⟩,⟨(R u65 Z843 65),Z2041,Z4966,(R (R Z6994 u28 28) u35 35)⟩,⟨Z1108,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z5504 u60 60) u117 117),Z1108⟩⟩,⟨⟨(R u71 Z361 71),(R Z1495 u94 94),(R u121 Z2957 121),(R Z5851 u127 127)⟩,⟨Z632,Z1794,Z3882,(R u58 Z6597 58)⟩,⟨(R u84 Z902 84),(R u121 Z2117 121),Z5209,(R Z7300 u35 35)⟩,⟨(R u71 Z1175 71),(R u116 Z2587 116),(R (R Z5575 u50 50) u60 60),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u121 Z1279 121),(R u116 Z2703 116),(R Z5687 u50 50)⟩,⟨Z472,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z5984 u4 4)⟩,⟨(R u71 Z740 71),(R Z1922 u117 117),(R (R u3 Z4633 3) u117 117),(R (R Z6843 u4 4) u28 28)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R u108 (R u107 Z2270 107) 108),(R (R Z5338 u26 26) u60 60),(R (R Z7568 u19 19) u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1381,(R u126 Z2816 126),(R (R Z5752 u60 60) u127 127)⟩,⟨Z490,(R u65 Z1689 65),Z3591,(R (R Z6208 u11 11) u35 35)⟩,⟨Z798,(R Z1975 u110 110),(R Z4887 u60 60),Z6941⟩,⟨Z1051,(R Z2344 u110 110),(R (R (R Z5413 u26 26) u60 60) u117 117),(R Z7760 u28 28)⟩⟩,⟨⟨Z298,(R u84 Z1434 84),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z5785 u42 42) u117 117) u127 127)⟩,⟨(R u108 Z582 108),Z1752,Z3806,(R u58 Z6457 58)⟩,⟨(R u65 Z851 65),Z2058,(R Z4989 u60 60),Z7022⟩,⟨(R Z1124 u94 94),(R (R (R Z2480 u44 44) u46 46) u64 64),Z5514,(R Z1124 u94 94)⟩⟩,⟨⟨(R u71 Z365 71),Z1499,(R u121 Z2961 121),(R (R Z5860 u50 50) u60 60)⟩,⟨Z651,(R Z1814 u67 67),Z4200,(R (R Z6721 u4 4) u28 28)⟩,⟨Z907,(R u121 (R u107 Z2125 107) 121),Z5227,Z7383⟩,⟨(R u84 Z1213 84),(R Z2611 u122 122),(R (R Z5586 u60 60) u127 127),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1322,(R u116 Z2709 116),Z5699⟩,⟨Z478,Z1638,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z6008 u4 4)⟩,⟨(R u71 Z748 71),Z1928,(R Z4724 u60 60),(R Z6851 u4 4)⟩,⟨(R u84 Z1008 84),(R u108 (R u107 Z2274 107) 108),(R (R Z5371 u26 26) u60 60),(R Z7633 u28 28)⟩⟩,⟨⟨Z247,Z1389,Z2827,(R (R Z5772 u42 42) u60 60)⟩,⟨(R u107 Z529 107),(R u65 Z1698 65),Z3619,(R Z6256 u28 28)⟩,⟨Z803,(R u71 Z2012 71),(R Z4901 u60 60),Z6958⟩,⟨(R Z1073 u117 117),Z2404,(R Z5429 u60 60),(R Z1073 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),Z1439,Z2914,(R (R Z5826 u50 50) u60 60)⟩,⟨(R u108 Z590 108),Z1757,Z3830,Z6492⟩,⟨Z859,Z2076,(R Z5040 u60 60),Z7063⟩,⟨(R u71 Z1158 71),Z2500,Z5518,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1560,(R u121 (R u107 Z3047 107) 121),(R (R Z5868 u60 60) u127 127)⟩,⟨Z663,(R u116 (R u108 Z1858 108) 116),(R Z4332 u42 42),(R (R Z6738 u4 4) u28 28)⟩,⟨Z915,(R (R Z2187 u110 110) u122 122),(R Z5256 u60 60),(R Z7448 u28 28)⟩,⟨Z1223,(R u116 Z2645 116),(R (R Z5615 u42 42) u60 60),Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z1338 u122 122),(R u116 Z2713 116),(R Z5705 u60 60)⟩,⟨Z482,Z1642,(R u126 Z3304 126),(R u58 Z6029 58)⟩,⟨Z771,Z1957,(R Z4782 u60 60),(R Z6869 u4 4)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R u108 (R u107 Z2278 107) 108),(R (R Z5395 u26 26) u60 60),Z7659⟩⟩,⟨⟨Z288,(R u84 Z1422 84),(R (R Z2873 u117 117) u127 127),(R (R (R Z5777 u42 42) u50 50) u60 60)⟩,⟨Z546,(R u65 Z1704 65),Z3738,Z6328⟩,⟨Z807,(R u71 Z2021 71),Z4952,Z6983⟩,⟨Z1079,(R u107 Z2438 107),(R (R Z5471 u42 42) u60 60),Z1079⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1472 u25 25) u30 30) u61 61),Z2924,(R (R Z5842 u50 50) u127 127)⟩,⟨(R (R (R Z621 u5 5) u9 9) u15 15),Z1761,Z3866,(R u58 (R Z6549 u28 28) 58)⟩,⟨(R u84 Z894 84),Z2081,(R Z5054 u60 60),(R Z7128 u28 28)⟩,⟨(R u71 Z1167 71),(R u121 Z2542 121),(R (R Z5549 u42 42) u60 60),(R u71 Z1167 71)⟩⟩,⟨⟨(R u65 Z421 65),Z1582,(R u121 (R u107 Z3060 107) 121),(R u58 (R Z5874 u4 4) 58)⟩,⟨(R Z699 u94 94),Z1871,(R (R u3 Z4405 3) u117 117),(R (R Z6769 u4 4) u28 28)⟩,⟨(R u84 Z952 84),(R u108 (R u107 Z2222 107) 108),(R Z5292 u50 50),Z7474⟩,⟨Z1232,Z2659,(R (R Z5642 u50 50) u127 127),Z1232⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15077 ok15077)
